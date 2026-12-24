(function () {
  'use strict';

  // ---------------------------------------------------------------------
  // small helpers
  // ---------------------------------------------------------------------
  const $ = (id) => document.getElementById(id);
  const clamp = (v, lo, hi) => Math.max(lo, Math.min(hi, v));
  const hex = (v, fallback) => {
    if (!v) return fallback;
    return v.startsWith('#') ? v : '#' + v;
  };
  // MindMeister stores colours as bare RRGGBB, the colour inputs speak #rrggbb
  const bare = (v) => (v || '').replace('#', '').toUpperCase();
  const nowIso = () => new Date().toISOString();

  function decodeTitle(title) {
    return (title || '').replace(/\r\n?/g, '\n').trim();
  }

  // Жирный кусок внутри узла MindMeister пишет маркдауном — **так**. Держимся
  // того же формата, чтобы карты оставались совместимыми в обе стороны.
  const BOLD_RE = /\*\*(\S(?:[\s\S]*?\S)?)\*\*/g;

  function titleSegments(title) {
    const s = decodeTitle(title);
    const out = [];
    let last = 0;
    s.replace(BOLD_RE, (m, inner, at) => {
      if (at > last) out.push({ text: s.slice(last, at), bold: false });
      out.push({ text: inner, bold: true });
      last = at + m.length;
      return m;
    });
    if (last < s.length) out.push({ text: s.slice(last), bold: false });
    return out;
  }

  const hasInlineBold = (title) => titleSegments(title).some((g) => g.bold);
  const plainTitle = (title) => titleSegments(title).map((g) => g.text).join('');

  // ---------------------------------------------------------------------
  // tiny IndexedDB key/value store (persist the picked directory handle)
  // ---------------------------------------------------------------------
  const DB_NAME = 'mind-viewer';
  const STORE = 'kv';
  function idbOpen() {
    return new Promise((resolve, reject) => {
      const req = indexedDB.open(DB_NAME, 1);
      req.onupgradeneeded = () => req.result.createObjectStore(STORE);
      req.onsuccess = () => resolve(req.result);
      req.onerror = () => reject(req.error);
    });
  }
  async function idbSet(key, val) {
    const db = await idbOpen();
    return new Promise((resolve, reject) => {
      const tx = db.transaction(STORE, 'readwrite');
      tx.objectStore(STORE).put(val, key);
      tx.oncomplete = () => resolve();
      tx.onerror = () => reject(tx.error);
    });
  }
  async function idbGet(key) {
    const db = await idbOpen();
    return new Promise((resolve, reject) => {
      const tx = db.transaction(STORE, 'readonly');
      const req = tx.objectStore(STORE).get(key);
      req.onsuccess = () => resolve(req.result);
      req.onerror = () => reject(req.error);
    });
  }

  // ---------------------------------------------------------------------
  // DOM refs
  // ---------------------------------------------------------------------
  const sidebar = $('sidebar');
  const sidebarTree = $('mapTree');
  const searchInput = $('searchInput');
  const folderApiWarning = $('folderApiWarning');
  const emptyState = $('emptyState');
  const topbar = $('topbar');
  const mapTitleEl = $('mapTitle');
  const appEl = $('app');
  const zenHint = $('zenHint');
  const viewport = $('viewport');
  const canvasLayer = $('canvasLayer');
  const svg = $('connectorsSvg');
  const nodesLayer = $('nodesLayer');
  const zoomLevelEl = $('zoomLevel');
  const dropOverlay = $('dropOverlay');
  const lightbox = $('lightbox');
  const lightboxImg = $('lightboxImg');
  const saveStatusEl = $('saveStatus');
  const inspector = $('inspector');
  const dropMark = $('dropMark');

  // ---------------------------------------------------------------------
  // state
  // ---------------------------------------------------------------------
  let fileTree = null;           // {type:'folder'|'file', name, children|handle|file}
  let rootDirHandle = null;      // the folder the user picked (needed to write files)
  let currentMap = null;         // parsed map.json data of the open map
  let currentFileNode = null;    // sidebar entry the open map came from
  let currentZip = null;         // the archive it was read from — keeps images on save
  let currentImages = null;      // id -> object URL
  let currentImageSizes = {};    // id -> {w, h} of the decoded picture
  let collapsed = new Set();     // node ids collapsed by the user
  let layoutById = new Map();    // id -> {cx, cy, w, h, dir} computed by the layout pass
  let nodeEls = new Map();       // id -> the node element currently on screen
  let mapBounds = null;          // {minX, maxX, minY, maxY} of the laid out map
  let scale = 1, panX = 0, panY = 0;
  let activeFileEl = null;
  let viewToken = 0;             // guards a deferred reset against later view commands

  // editing state
  let selectedId = null;
  let editingId = null;
  let editSnapshot = null;       // map state captured when inline editing started
  let editingIsNew = false;      // the node was created for this edit and dies if left blank
  let undoStack = [], redoStack = [];
  let dirty = false;
  let saveTimer = null, saving = false, saveQueued = false;
  const backedUp = new Set();    // files already copied into _backup this session
  let dragNode = null, dropTargetEl = null;
  let dropPlan = null;           // куда встанет узел: {parent, index, anchor, after, into, el}
  // the style panel is a mode the user turns on, not something selection opens
  let inspectorOpen = false;
  let themeId = 'classic';       // внешний вид приложения; в файл карты не пишется
  let linkPaths = new Map();     // id узла -> d линии, ведущей к нему от родителя

  // layout metrics (in map units — the canvas layer is scaled as a whole)
  const H_GAP = 64;              // horizontal space between a node and its children
  const V_GAP = 14;              // vertical space between sibling subtrees
  const ROOT_GAP = 78;           // horizontal space between the root and its children
  const MIN_SCALE = 0.05, MAX_SCALE = 3;
  const UNDO_LIMIT = 60;
  const BACKUP_DIR = '_backup';

  // ===========================================================================================
  // Folder scanning
  // ===========================================================================================
  async function scanDirectoryHandle(dirHandle, name, path) {
    const node = { type: 'folder', name, handle: dirHandle, path: path || [], children: [] };
    for await (const [childName, handle] of dirHandle.entries()) {
      if (handle.kind === 'directory') {
        // our own backup copies are not part of the user's map library
        if (childName === BACKUP_DIR) continue;
        const sub = await scanDirectoryHandle(handle, childName, node.path.concat(childName));
        if (sub.children.length) node.children.push(sub);
      } else if (childName.toLowerCase().endsWith('.mind')) {
        node.children.push({ type: 'file', name: childName, handle, dirHandle, path: node.path });
      }
    }
    sortTree(node);
    return node;
  }

  function sortTree(node) {
    node.children.sort((a, b) => {
      if (a.type !== b.type) return a.type === 'folder' ? -1 : 1;
      return a.name.localeCompare(b.name, 'ru');
    });
  }

  // returns null for entries that hold no .mind files at all
  async function scanDroppedEntry(entry) {
    if (entry.isDirectory) {
      const node = { type: 'folder', name: entry.name, children: [] };
      const reader = entry.createReader();
      // readEntries hands back at most 100 entries per call
      for (;;) {
        const batch = await new Promise((res, rej) => reader.readEntries(res, rej));
        if (!batch.length) break;
        for (const child of batch) {
          const scanned = await scanDroppedEntry(child);
          if (scanned) node.children.push(scanned);
        }
      }
      if (!node.children.length) return null;
      sortTree(node);
      return node;
    }
    if (!entry.name.toLowerCase().endsWith('.mind')) return null;
    const file = await new Promise((res, rej) => entry.file(res, rej));
    return { type: 'file', name: entry.name, file };
  }

  function flattenMindFiles(node, list) {
    if (node.type === 'file' && node.name.toLowerCase().endsWith('.mind')) {
      list.push(node);
    } else if (node.children) {
      node.children.forEach((c) => flattenMindFiles(c, list));
    }
    return list;
  }

  // ===========================================================================================
  // Sidebar rendering
  // ===========================================================================================
  const folderIconSvg = '<svg width="16" height="16" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M3 7.5A2.5 2.5 0 0 1 5.5 5h3.4l2.2 2.3h7.4A2.5 2.5 0 0 1 21 9.8v7.7a2.5 2.5 0 0 1-2.5 2.5h-13A2.5 2.5 0 0 1 3 17.5v-10Z"/></svg>';
  // значок карты — корень и две ветки
  const fileIconSvg = '<svg width="16" height="16" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><rect x="3" y="9.5" width="7" height="5" rx="1.5"/><rect x="15" y="4" width="6" height="4" rx="1.5"/><rect x="15" y="16" width="6" height="4" rx="1.5"/><path d="M10 12h1.5a1.5 1.5 0 0 0 1.5-1.5V7.5A1.5 1.5 0 0 1 14.5 6h.5M13 12v4.5a1.5 1.5 0 0 0 1.5 1.5h.5"/></svg>';
  const chevSvg = '<svg class="chev" width="14" height="14" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="m6 9 6 6 6-6"/></svg>';

  function renderSidebar() {
    sidebarTree.innerHTML = '';
    if (!fileTree || !fileTree.children || fileTree.children.length === 0) {
      sidebarTree.innerHTML = '<div class="tree-empty">Файлы .mind не найдены</div>';
      return;
    }
    sidebarTree.appendChild(renderTreeNode(fileTree, ''));
  }

  function renderTreeNode(node, pathPrefix) {
    if (node.type === 'folder') {
      const wrap = document.createElement('div');
      wrap.className = 'tree-folder';
      const label = document.createElement('div');
      label.className = 'tree-folder-label';
      label.innerHTML = chevSvg + folderIconSvg + '<span class="fname"></span><span class="badge"></span>';
      label.querySelector('.fname').textContent = node.name;
      label.querySelector('.badge').textContent = flattenMindFiles(node, []).length;
      const childrenBox = document.createElement('div');
      childrenBox.className = 'tree-folder-children';
      node.children.forEach((c) => childrenBox.appendChild(renderTreeNode(c, pathPrefix + node.name + '/')));
      label.addEventListener('click', () => wrap.classList.toggle('collapsed'));
      wrap.appendChild(label);
      wrap.appendChild(childrenBox);
      return wrap;
    }
    const item = document.createElement('div');
    item.className = 'tree-file';
    item.innerHTML = fileIconSvg + '<span class="fname"></span>';
    item.querySelector('.fname').textContent = node.name.replace(/\.mind$/i, '');
    item.title = node.name;
    item.addEventListener('click', () => openFile(node, pathPrefix.replace(/\/$/, ''), item));
    node._el = item;
    return item;
  }

  function setActiveFile(el) {
    if (activeFileEl) activeFileEl.classList.remove('active');
    activeFileEl = el;
    if (activeFileEl) activeFileEl.classList.add('active');
  }

  searchInput.addEventListener('input', () => {
    const q = searchInput.value.trim().toLowerCase();
    if (!q) {
      sidebarTree.querySelectorAll('.tree-folder, .tree-file').forEach((n) => (n.style.display = ''));
      return;
    }
    sidebarTree.querySelectorAll('.tree-file').forEach((n) => {
      n.style.display = n.textContent.toLowerCase().includes(q) ? '' : 'none';
    });
    // deepest folders first, so a parent sees the final state of its children
    const folders = Array.from(sidebarTree.querySelectorAll('.tree-folder')).reverse();
    folders.forEach((folderEl) => {
      const nameEl = folderEl.querySelector(':scope > .tree-folder-label .fname');
      const nameMatch = nameEl && nameEl.textContent.toLowerCase().includes(q);
      const box = folderEl.querySelector(':scope > .tree-folder-children');
      const anyVisible = Array.from(box.children).some((c) => c.style.display !== 'none');
      if (nameMatch) {
        // a matching folder shows everything inside it
        folderEl.querySelectorAll('.tree-folder, .tree-file').forEach((n) => (n.style.display = ''));
      }
      folderEl.style.display = nameMatch || anyVisible ? '' : 'none';
      if (nameMatch || anyVisible) folderEl.classList.remove('collapsed');
    });
  });

  // ===========================================================================================
  // Loading a .mind file
  // ===========================================================================================
  async function openFile(fileNode, crumb, el) {
    if (dirty) await saveNow();
    setActiveFile(el || null);
    try {
      const file = fileNode.handle ? await fileNode.handle.getFile() : fileNode.file;
      currentFileNode = fileNode;
      await loadMapFromBlob(file, fileNode.name.replace(/\.mind$/i, ''), crumb);
    } catch (err) {
      console.error(err);
      alert('Не удалось открыть файл: ' + err.message);
    }
  }

  function naturalSize(url) {
    return new Promise((resolve) => {
      const im = new Image();
      im.onload = () => resolve({ w: im.naturalWidth, h: im.naturalHeight });
      im.onerror = () => resolve(null);
      im.src = url;
    });
  }

  async function loadMapFromBlob(blob, title, crumb) {
    const zip = await JSZip.loadAsync(blob);
    const mapEntry = zip.file('map.json');
    if (!mapEntry) throw new Error('map.json не найден внутри .mind архива');
    const data = JSON.parse(await mapEntry.async('string'));

    // release previous object URLs
    if (currentImages) Object.values(currentImages).forEach((u) => URL.revokeObjectURL(u));
    currentImages = {};
    currentImageSizes = {};

    const imageMeta = {};
    (data.images || []).forEach((im) => (imageMeta[String(im.id)] = im));

    const imagePaths = Object.keys(zip.files).filter((p) => /^images\/\d+\.bin$/.test(p));
    for (const path of imagePaths) {
      const id = path.match(/(\d+)\.bin$/)[1];
      const buf = await zip.file(path).async('arraybuffer');
      const meta = imageMeta[id];
      const blobImg = new Blob([buf], { type: (meta && meta.contentType) || 'image/png' });
      currentImages[id] = URL.createObjectURL(blobImg);
      // the layout measures nodes, so the picture must have a known aspect
      // ratio before the first render — otherwise image nodes grow afterwards
      // and start overlapping their neighbours
      currentImageSizes[id] = await naturalSize(currentImages[id]);
    }

    currentZip = zip;
    currentMap = data;
    collapsed = new Set();
    undoStack = []; redoStack = [];
    selectedId = null; editingId = null;
    dirty = false;
    if (currentFileNode && currentFileNode.handle) setStatus('Все изменения сохранены', 'saved');
    else setStatus('Только чтение — папка не открыта', 'readonly');
    renderMapUI(title, crumb);
  }

  // ===========================================================================================
  // Map model
  // ===========================================================================================
  // deep copy without the internal fields the renderer hangs on the tree
  function cleanClone(v) {
    if (Array.isArray(v)) return v.map(cleanClone);
    if (v && typeof v === 'object') {
      const out = {};
      Object.keys(v).forEach((k) => { if (k[0] !== '_') out[k] = cleanClone(v[k]); });
      return out;
    }
    return v;
  }

  function findNode(id, root) {
    let found = null;
    (function walk(n) {
      if (found || !n) return;
      if (n.id === id) { found = n; return; }
      (n.children || []).forEach(walk);
    })(root || (currentMap && currentMap.root));
    return found;
  }

  function nextNodeId() {
    let max = 0;
    (function walk(n) {
      const v = Number(n.id);
      if (Number.isFinite(v)) max = Math.max(max, v);
      (n.children || []).forEach(walk);
    })(currentMap.root);
    return max + 1;
  }

  function makeNode(title) {
    const ts = nowIso();
    return {
      id: nextNodeId(), title: title || '', rank: null, pos: [null, null], icon: null,
      style: null, created_at: ts, updated_at: ts, note: null, link: null, links: [],
      task: { from: null, until: null, resource: null, effort: null, notify: 1 },
      external_task: null, attachments: [], image: null, children: [],
      boundary: null, video: null, property: null,
    };
  }

  function touch(node) { node.updated_at = nowIso(); }

  // keep the sibling order stored in the file in step with the array order
  function reindexRanks(parent) {
    (parent.children || []).forEach((c, i) => { c.rank = i + 1; });
  }

  function isDescendant(candidate, ancestor) {
    let n = candidate;
    while (n) {
      if (n === ancestor) return true;
      n = n._parent;
    }
    return false;
  }

  // MindMeister balances new top-level branches between the two sides
  function sideForNewRootChild() {
    let left = 0, right = 0;
    (currentMap.root.children || []).forEach((c) => (sideOf(c) < 0 ? left++ : right++));
    return left < right ? -1 : 1;
  }

  // ===========================================================================================
  // Undo / redo
  // ===========================================================================================
  function snapshot() {
    return JSON.stringify(cleanClone(currentMap));
  }

  function pushUndo(snap) {
    undoStack.push(snap != null ? snap : snapshot());
    if (undoStack.length > UNDO_LIMIT) undoStack.shift();
    redoStack = [];
    updateHistoryButtons();
  }

  function restore(snap) {
    currentMap = JSON.parse(snap);
    if (selectedId != null && !findNode(selectedId)) selectedId = null;
    collapsed = new Set(Array.from(collapsed).filter((id) => findNode(id)));
    drawAll();
    markDirty();
  }

  function undo() {
    if (!undoStack.length) return;
    cancelEditing();
    redoStack.push(snapshot());
    restore(undoStack.pop());
    updateHistoryButtons();
  }

  function redo() {
    if (!redoStack.length) return;
    cancelEditing();
    undoStack.push(snapshot());
    restore(redoStack.pop());
    updateHistoryButtons();
  }

  function updateHistoryButtons() {
    $('undoBtn').disabled = !undoStack.length;
    $('redoBtn').disabled = !redoStack.length;
  }

  // ===========================================================================================
  // Mutations
  // ===========================================================================================
  function addChild(parent, opts) {
    pushUndo();
    const node = makeNode('');
    node._parent = parent;
    if (!parent.children) parent.children = [];
    if (parent === currentMap.root) {
      const dir = sideForNewRootChild();
      node.pos = [dir * 260, 0];
    }
    parent.children.push(node);
    reindexRanks(parent);
    touch(parent);
    collapsed.delete(parent.id);
    drawAll();
    setSelected(node.id);
    if (!opts || opts.edit !== false) startEditing(node.id, null, true);
    markDirty();
    return node;
  }

  function addSibling(node, opts) {
    const parent = node._parent;
    if (!parent) return addChild(node, opts);   // the root has no siblings
    pushUndo();
    const fresh = makeNode('');
    fresh._parent = parent;
    fresh.pos = parent === currentMap.root ? [sideOf(node) * 260, 0] : [null, null];
    const at = parent.children.indexOf(node);
    parent.children.splice(at + 1, 0, fresh);
    reindexRanks(parent);
    touch(parent);
    drawAll();
    setSelected(fresh.id);
    if (!opts || opts.edit !== false) startEditing(fresh.id, null, true);
    markDirty();
    return fresh;
  }

  function deleteNode(node) {
    const parent = node._parent;
    if (!parent) { alert('Корневой узел удалить нельзя'); return; }
    pushUndo();
    const at = parent.children.indexOf(node);
    parent.children.splice(at, 1);
    reindexRanks(parent);
    touch(parent);
    const nextSel = parent.children[at] || parent.children[at - 1] || parent;
    drawAll();
    setSelected(nextSel.id);
    markDirty();
  }

  // Переносит узел к новому родителю на конкретное место среди его детей.
  // index считается по списку ДО изъятия узла из старого места; null означает
  // «в конец» — так узел просто становится ребёнком новой ветки.
  function moveNodeTo(node, newParent, index) {
    const old = node._parent;
    if (!old || node === newParent) return;
    if (isDescendant(newParent, node)) return;   // cannot become a child of itself
    if (!newParent.children) newParent.children = [];
    const from = old.children.indexOf(node);
    let at = index == null ? newParent.children.length : index;
    if (old === newParent) {
      if (at === from || at === from + 1) return;   // то же самое место — ничего не делаем
      if (at > from) at--;                          // после изъятия всё правее съезжает влево
    }
    at = clamp(at, 0, newParent.children.length);
    pushUndo();
    old.children.splice(from, 1);
    reindexRanks(old);
    newParent.children.splice(at, 0, node);
    if (newParent === currentMap.root) {
      // сторону берём у соседа, рядом с которым встали, иначе балансируем как при создании
      const nb = index == null ? null : (newParent.children[at - 1] || newParent.children[at + 1]);
      node.pos = [(nb ? sideOf(nb) : sideForNewRootChild()) * 260, 0];
    } else {
      node.pos = [null, null];
    }
    reindexRanks(newParent);
    touch(node); touch(old); touch(newParent);
    collapsed.delete(newParent.id);
    drawAll();
    setSelected(node.id);
    markDirty();
  }

  function moveNode(node, newParent) {
    moveNodeTo(node, newParent, null);
  }

  function reorderNode(node, delta) {
    const parent = node._parent;
    if (!parent) return;
    const at = parent.children.indexOf(node);
    const to = at + delta;
    if (to < 0 || to >= parent.children.length) return;
    pushUndo();
    parent.children.splice(at, 1);
    parent.children.splice(to, 0, node);
    reindexRanks(parent);
    drawAll();
    setSelected(node.id);
    markDirty();
  }

  function patchStyle(node, patch) {
    node.style = Object.assign({}, node.style || {}, patch);
    // an empty style object reads better as "inherit from the theme"
    if (Object.keys(node.style).every((k) => node.style[k] == null)) node.style = null;
  }

  function setNodeStyle(node, patch) {
    pushUndo();
    patchStyle(node, patch);
    touch(node);
    drawAll();
    markDirty();
  }

  // ⌘B на выделенном узле: весь текст становится жирным или весь обычным.
  // Жирные куски внутри при этом снимаются — иначе «обычный» узел остался бы
  // пёстрым, а «жирный» нечем было бы вернуть.
  function toggleNodeBold(node) {
    const makeBold = !styleForNode(node, !node._parent).bold;
    pushUndo();
    if (hasInlineBold(node.title)) node.title = plainTitle(node.title);
    patchStyle(node, { bold: makeBold });
    touch(node);
    drawAll();
    markDirty();
  }

  function resetNodeStyle(node) {
    pushUndo();
    node.style = null;
    touch(node);
    drawAll();
    markDirty();
  }

  // ===========================================================================================
  // Map rendering
  // ===========================================================================================
  // crumb остаётся в сигнатуре ради тестовых хуков: путь к папке в шапке больше
  // не показываем, там только название карты
  function renderMapUI(title, crumb) {
    emptyState.style.display = 'none';
    topbar.hidden = false;
    mapTitleEl.textContent = title;
    renderStylePalette();          // the swatches come from the open map's theme
    updateHistoryButtons();
    drawAll();
    resetView();
  }

  // MindMeister stores font sizes as a percentage of the theme base size.
  function computeFontSize(pct, isRoot) {
    const base = isRoot ? 15 : 13;
    if (!pct) return base;
    return clamp(Math.round((base * pct) / 100), 11, 34);
  }

  function styleForNode(node, isRoot) {
    const theme = currentMap.theme || {};
    const st = node.style || {};
    const themeStyle = isRoot ? theme.root_style : theme.nodes_style;
    const themeTextColor = (themeStyle && themeStyle.color) || '3D474D';
    const lineColor = hex(st.line_color, hex(theme.line && theme.line.color, '334155'));
    const bg = hex(st.backgroundColor, isRoot ? hex(themeStyle && themeStyle.backgroundColor, null) : null);
    let color = hex(st.color, hex(themeTextColor, '3D474D'));
    // themes give the root white text for its coloured pill; on a bare white
    // node that would be invisible — как и любой почти белый цвет, который
    // подобрали в тёмной теме
    if (!bg && contrast(rgbOf(color) || [0, 0, 0], [255, 255, 255]) < 1.5) color = '#3d474d';
    return {
      color,
      background: bg || '#ffffff',
      // a filled node gets no competing border
      borderColor: hex(st.borderColor, bg || '#dfe3ea'),
      bold: st.bold != null ? !!st.bold : (isRoot || !!(themeStyle && themeStyle.bold)),
      italic: !!st.italic,
      fontSize: computeFontSize(st.fontSize || (themeStyle && themeStyle.fontSize), isRoot),
      pill: st.boxStyle === 'pill',
      lineColor,
      lineWidth: clamp(Number(st.line_width) || 1.8, 1, 6),
    };
  }

  // --- цвета узлов в светлой и тёмной темах ------------------------------------------------
  // Вид узлов задаёт CSS; скрипту остаётся то, что зависит от файла: цвета,
  // выставленные узлу вручную. surface — примерный цвет стекла вместе с фоном
  // под ним (худший для чтения случай), по нему подбираем контраст текста.
  const LOOKS = {
    light: { surface: [226, 219, 252], root: [34, 26, 56], tintShare: 0.46, tintBase: [255, 255, 255], ink: [26, 20, 48] },
    dark: { surface: [88, 70, 160], root: [108, 62, 235], tintShare: 0.3, tintBase: [52, 40, 96], ink: [241, 236, 255] },
  };
  const rgbOf = (v) => {
    const m = /^#?([0-9a-f]{6})$/i.exec(v || '');
    return m ? [0, 2, 4].map((i) => parseInt(m[1].slice(i, i + 2), 16)) : null;
  };
  const mixRgb = (a, b, t) => a.map((v, i) => Math.round(v + (b[i] - v) * t));
  const chroma = (c) => (Math.max(...c) - Math.min(...c)) / 255;
  const luminance = (c) => {
    const [r, g, b] = c.map((v) => {
      const x = v / 255;
      return x <= 0.04045 ? x / 12.92 : Math.pow((x + 0.055) / 1.055, 2.4);
    });
    return 0.2126 * r + 0.7152 * g + 0.0722 * b;
  };
  const contrast = (a, b) => {
    const x = luminance(a), y = luminance(b);
    return (Math.max(x, y) + 0.05) / (Math.min(x, y) + 0.05);
  };
  // сдвигает цвет к белому или чёрному, пока он не станет читаемым на фоне
  function readable(color, surface, min) {
    const white = [255, 255, 255], black = [0, 0, 0];
    const to = contrast(white, surface) >= contrast(black, surface) ? white : black;
    let out = color;
    for (let t = 0.1; contrast(out, surface) < min && t <= 1.001; t += 0.1) out = mixRgb(color, to, t);
    return out;
  }

  // Цвета узла поверх темы: {tint, text, line}, где null — «как решила тема».
  function themedColors(node, isRoot) {
    const look = LOOKS[themeId];
    const st = node.style || {};
    const css = (c) => (c ? `rgb(${c.join(' ')})` : null);

    // белая заливка у MindMeister означает «без заливки»
    let tint = rgbOf(st.backgroundColor);
    if (tint && luminance(tint) > 0.93) tint = null;
    // чёрный и тёмно-синий на тёмном фоне не видны — осветляем
    if (tint && themeId === 'dark') {
      for (let i = 0; i < 6 && luminance(tint) < 0.14; i++) tint = mixRgb(tint, [255, 255, 255], 0.18);
    }
    const surface = tint ? mixRgb(look.tintBase, tint, look.tintShare) : (isRoot ? look.root : look.surface);

    // серый текст — это «обычный», его цвет берём у темы; цветной сохраняем,
    // но следим, чтобы он читался
    const own = rgbOf(st.color);
    let text = own && chroma(own) > 0.14 ? readable(own, surface, 4.5) : null;
    if (!text && tint) text = readable(look.ink, surface, 4.5);

    const line = rgbOf(st.line_color);
    return {
      tint: tint ? tint.join(' ') : null,
      text: css(text),
      line: css(line && readable(line, look.surface, 2)),
    };
  }

  // links every node back to its parent, which the layout and the connectors
  // need, and makes sure every node has an id to key the layout maps by
  function buildIndex(root) {
    let auto = 0;
    (function walk(node, parent) {
      node._parent = parent;
      node._depth = parent ? parent._depth + 1 : 0;
      if (node.id == null) node.id = 'n' + (++auto);
      (node.children || []).forEach((c) => walk(c, node));
    })(root, null);
  }

  function collectVisible(root) {
    const out = [];
    (function walk(node) {
      out.push(node);
      if (collapsed.has(node.id)) return;
      (node.children || []).forEach(walk);
    })(root);
    return out;
  }

  function childrenOf(node) {
    if (collapsed.has(node.id)) return [];
    return node.children || [];
  }

  function descendantCount(node) {
    let n = 0;
    (node.children || []).forEach((c) => { n += 1 + descendantCount(c); });
    return n;
  }

  // Which side of the root a branch lives on. MindMeister stores a signed x
  // offset per node; a negative one means the branch was drawn to the left.
  function sideOf(node) {
    const p = node.pos || [];
    return typeof p[0] === 'number' && p[0] < 0 ? -1 : 1;
  }

  function buildNodeEl(node, isRoot) {
    const st = styleForNode(node, isRoot);
    const el = document.createElement('div');
    el.className = 'node' + (isRoot ? ' root-node' : '');
    el.dataset.id = String(node.id);
    if (LOOKS[themeId]) {
      // остальное красит CSS темы по глубине узла
      const own = themedColors(node, isRoot);
      el.classList.add('depth-' + Math.min(node._depth, 3));
      if (own.tint) {
        el.classList.add('tinted');
        el.style.setProperty('--tint', own.tint);
      }
      if (own.text) el.style.color = own.text;
      // жирность на экране должна совпадать с styleForNode: по ней правка узла
      // решает, что записать в файл. У корня свои 600 из CSS — это тоже «жирный».
      const boldSet = node.style && node.style.bold != null;
      if (boldSet || (st.bold && !isRoot)) el.style.fontWeight = st.bold ? '700' : '400';
    } else {
      el.style.color = st.color;
      el.style.background = st.background;
      el.style.borderColor = st.borderColor;
      el.style.fontWeight = st.bold ? '700' : '400';
    }
    el.style.fontStyle = st.italic ? 'italic' : 'normal';
    el.style.fontSize = st.fontSize + 'px';
    el._fontSize = st.fontSize;
    el._pill = st.pill;

    const image = node.image || null;
    const localSrc = image && image.image_file_id != null ? currentImages[image.image_file_id] : null;
    const iconSrc = !localSrc && image && image.url ? image.url : null;

    const body = document.createElement('div');
    body.className = 'node-body' + (localSrc ? ' with-thumb' : '');

    if (localSrc) {
      const img = document.createElement('img');
      img.className = 'node-thumb';
      img.src = localSrc;
      img.alt = '';
      const dim = currentImageSizes[image.image_file_id];
      if (dim && dim.w && dim.h) img.style.aspectRatio = dim.w + ' / ' + dim.h;
      img.addEventListener('click', (e) => { e.stopPropagation(); openLightbox(localSrc); });
      body.appendChild(img);
    } else if (iconSrc) {
      const icon = document.createElement('img');
      icon.className = 'node-icon';
      icon.src = iconSrc;
      icon.alt = '';
      // the icon lives on MindMeister's CDN — just drop it when offline
      icon.addEventListener('error', () => icon.remove());
      body.appendChild(icon);
    }

    // the text span always exists so inline editing has somewhere to live
    const txt = document.createElement('span');
    txt.className = 'node-text' + (!localSrc && !iconSrc ? ' placeholder' : '');
    titleSegments(node.title).forEach((g) => {
      if (!g.bold) { txt.appendChild(document.createTextNode(g.text)); return; }
      const b = document.createElement('b');
      b.textContent = g.text;
      txt.appendChild(b);
    });
    body.appendChild(txt);

    if (node.link && node.link.url) {
      const a = document.createElement('a');
      a.className = 'node-link';
      a.href = node.link.url;
      a.target = '_blank';
      a.rel = 'noopener noreferrer';
      a.innerHTML = '<svg width="14" height="14" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M14 4h6v6M20 4l-9 9M18 14v4a2 2 0 0 1-2 2H6a2 2 0 0 1-2-2V8a2 2 0 0 1 2-2h4"/></svg>';
      a.title = node.link.url;
      a.addEventListener('click', (e) => e.stopPropagation());
      body.appendChild(a);
    }
    const noteText = node.note ? (typeof node.note === 'string' ? node.note : node.note.text || '') : '';
    if (noteText) {
      const mark = document.createElement('span');
      mark.className = 'node-note';
      mark.innerHTML = '<svg width="14" height="14" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M14.5 20H6a2 2 0 0 1-2-2V6a2 2 0 0 1 2-2h12a2 2 0 0 1 2 2v8.5L14.5 20Z"/><path d="M14 20v-4.5a1 1 0 0 1 1-1h5M8 9h8M8 13h4"/></svg>';
      body.appendChild(mark);
      el.title = noteText;
    }

    el.appendChild(body);

    const kidCount = (node.children || []).length;
    if (kidCount) {
      el.classList.add('has-toggle');
      const isClosed = collapsed.has(node.id);
      if (isClosed) el.classList.add('collapsed-parent');
      const toggle = document.createElement('button');
      toggle.type = 'button';
      toggle.className = 'toggle';
      toggle.textContent = isClosed ? String(descendantCount(node)) : '−';
      toggle.title = isClosed ? 'Развернуть' : 'Свернуть';
      toggle.addEventListener('click', (e) => {
        e.stopPropagation();
        if (collapsed.has(node.id)) collapsed.delete(node.id);
        else collapsed.add(node.id);
        drawAll(node.id);
      });
      el.appendChild(toggle);
    }

    const plus = document.createElement('button');
    plus.type = 'button';
    plus.className = 'add-child';
    plus.innerHTML = '<svg width="14" height="14" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.6" stroke-linecap="round"><path d="M12 6v12M6 12h12"/></svg>';
    plus.title = 'Добавить подтему (Tab)';
    plus.addEventListener('click', (e) => { e.stopPropagation(); addChild(node); });
    el.appendChild(plus);

    el.addEventListener('click', (e) => {
      e.stopPropagation();
      if (editingId !== node.id) setSelected(node.id);
    });
    el.addEventListener('dblclick', (e) => {
      e.stopPropagation();
      // узел уже правят — двойной клик выделяет слово, как в любом редакторе;
      // startEditing выделил бы весь текст заново
      if (editingId === node.id) return;
      startEditing(node.id);
    });
    attachNodeDrag(el, node);
    return el;
  }

  // Tidy tree layout: every subtree gets its own vertical band, so nodes can
  // never overlap and siblings keep a constant gap regardless of their height.
  function drawAll(anchorId) {
    if (!currentMap) return;

    const anchorBefore = anchorId != null ? layoutById.get(anchorId) : null;
    const anchorScreen = anchorBefore
      ? { x: anchorBefore.cx * scale + panX, y: anchorBefore.cy * scale + panY }
      : null;

    buildIndex(currentMap.root);
    const visible = collectVisible(currentMap.root);

    svg.innerHTML = '';
    nodesLayer.innerHTML = '';
    nodeEls = new Map();

    visible.forEach((node) => {
      const el = buildNodeEl(node, !node._parent);
      el.style.visibility = 'hidden';
      nodesLayer.appendChild(el);
      nodeEls.set(node.id, el);
    });

    relayout();

    if (selectedId != null) {
      const el = nodeEls.get(selectedId);
      if (el) el.classList.add('selected');
      else selectedId = null;
    }
    updateInspector();

    // keep the toggled node under the cursor instead of jumping the whole map
    if (anchorScreen) {
      const after = layoutById.get(anchorId);
      if (after) {
        panX = anchorScreen.x - after.cx * scale;
        panY = anchorScreen.y - after.cy * scale;
        applyTransform();
      }
    }
  }

  // Measures whatever is on screen and places it. Split out of drawAll so that
  // inline editing can reflow the map on every keystroke without throwing away
  // the element that currently holds the caret.
  function relayout() {
    if (!currentMap || !nodeEls.size) return;
    const visible = collectVisible(currentMap.root);

    const boxes = new Map();
    visible.forEach((node) => {
      const el = nodeEls.get(node.id);
      if (el) boxes.set(node.id, { node, el, w: el.offsetWidth, h: el.offsetHeight });
    });
    if (!boxes.size) return;
    layoutById = new Map();

    // 1. height of each subtree band
    const bandH = new Map();
    (function measure(node) {
      const b = boxes.get(node.id);
      if (!b) return 0;
      let h = b.h;
      const kids = childrenOf(node);
      if (kids.length) {
        let sum = -V_GAP;
        kids.forEach((k) => { sum += measure(k) + V_GAP; });
        h = Math.max(h, sum);
      }
      bandH.set(node.id, h);
      return h;
    })(currentMap.root);

    // 2. assign positions inside those bands
    function place(node, dir, edgeX, bandTop) {
      const b = boxes.get(node.id);
      if (!b) return;
      const cy = bandTop + bandH.get(node.id) / 2;
      const cx = edgeX + dir * (b.w / 2);
      layoutById.set(node.id, { cx, cy, w: b.w, h: b.h, dir });

      const kids = childrenOf(node);
      if (!kids.length) return;
      let kidsH = -V_GAP;
      kids.forEach((k) => { kidsH += bandH.get(k.id) + V_GAP; });
      const childEdge = edgeX + dir * (b.w + H_GAP);
      let y = cy - kidsH / 2;
      kids.forEach((k) => {
        place(k, dir, childEdge, y);
        y += bandH.get(k.id) + V_GAP;
      });
    }

    const root = currentMap.root;
    const rootBox = boxes.get(root.id);
    layoutById.set(root.id, { cx: 0, cy: 0, w: rootBox.w, h: rootBox.h, dir: 1 });
    const right = [], left = [];
    childrenOf(root).forEach((k) => (sideOf(k) < 0 ? left : right).push(k));
    [[right, 1], [left, -1]].forEach(([list, dir]) => {
      if (!list.length) return;
      let total = -V_GAP;
      list.forEach((k) => { total += bandH.get(k.id) + V_GAP; });
      const edgeX = dir * (rootBox.w / 2 + ROOT_GAP);
      let y = -total / 2;
      list.forEach((k) => {
        place(k, dir, edgeX, y);
        y += bandH.get(k.id) + V_GAP;
      });
    });

    // 3. paint
    let minX = Infinity, maxX = -Infinity, minY = Infinity, maxY = -Infinity;
    boxes.forEach((b) => {
      const L = layoutById.get(b.node.id);
      if (!L) return;
      b.el.style.left = L.cx + 'px';
      b.el.style.top = L.cy + 'px';
      b.el.classList.toggle('to-left', L.dir < 0);
      // a pill only reads well while the label stays on one line
      b.el.classList.toggle('pill', !!b.el._pill && b.h <= b.el._fontSize * 1.5 + 20);
      b.el.style.visibility = '';
      minX = Math.min(minX, L.cx - L.w / 2); maxX = Math.max(maxX, L.cx + L.w / 2);
      minY = Math.min(minY, L.cy - L.h / 2); maxY = Math.max(maxY, L.cy + L.h / 2);
    });
    mapBounds = { minX, maxX, minY, maxY };

    const frag = document.createDocumentFragment();
    const themed = !!LOOKS[themeId];
    let dots = '';
    linkPaths = new Map();
    visible.forEach((node) => {
      if (!node._parent) return;
      const p = layoutById.get(node._parent.id);
      const c = layoutById.get(node.id);
      if (!p || !c) return;
      const dir = c.dir;
      const x1 = p.cx + dir * (p.w / 2), y1 = p.cy;
      const x2 = c.cx - dir * (c.w / 2), y2 = c.cy;
      const bend = Math.abs(x2 - x1) * 0.5;
      const d = `M ${x1} ${y1} C ${x1 + dir * bend} ${y1}, ${x2 - dir * bend} ${y2}, ${x2} ${y2}`;
      const path = svgPath(d);
      if (themed) {
        linkPaths.set(node.id, { d, dots: dotAt(x1, y1) + dotAt(x2, y2) });
        dots += linkPaths.get(node.id).dots;
        path.setAttribute('class', 'link');
        const own = themedColors(node, false);
        if (own.line) path.style.stroke = own.line;
        if (node.style && node.style.line_width) path.style.strokeWidth = styleForNode(node, false).lineWidth;
      } else {
        const st = styleForNode(node, false);
        path.setAttribute('stroke', st.lineColor);
        path.setAttribute('stroke-width', st.lineWidth);
      }
      frag.appendChild(path);
    });
    // все точки — одним путём: на картах в сотни узлов это заметно дешевле кругов
    if (dots) frag.appendChild(svgPath(dots, 'link-dots'));
    svg.innerHTML = '';
    svg.appendChild(frag);
    paintTrail();
  }

  function svgPath(d, cls) {
    const path = document.createElementNS('http://www.w3.org/2000/svg', 'path');
    path.setAttribute('d', d);
    path.setAttribute('fill', 'none');
    path.setAttribute('stroke-linecap', 'round');
    if (cls) path.setAttribute('class', cls);
    return path;
  }

  // отрезок нулевой длины со скруглёнными концами рисуется кружком
  function dotAt(x, y) { return `M ${x} ${y} h 0.01 `; }

  // светящийся путь от корня к выбранному узлу — только в светлой и тёмной темах
  function paintTrail() {
    svg.querySelectorAll('.trail').forEach((g) => g.remove());
    if (!LOOKS[themeId] || selectedId == null) return;
    let d = '', dots = '';
    for (let n = findNode(selectedId); n && n._parent; n = n._parent) {
      const link = linkPaths.get(n.id);
      if (!link) return;
      d += link.d + ' ';
      dots += link.dots;
    }
    if (!d) return;
    const g = document.createElementNS('http://www.w3.org/2000/svg', 'g');
    g.setAttribute('class', 'trail');
    g.append(svgPath(d, 'trail-halo wide'), svgPath(d, 'trail-halo'), svgPath(d, 'trail-core'), svgPath(dots, 'trail-dots'));
    svg.appendChild(g);
  }

  function openLightbox(src) {
    lightboxImg.src = src;
    lightbox.hidden = false;
  }
  $('lightboxClose').addEventListener('click', () => (lightbox.hidden = true));
  lightbox.addEventListener('click', (e) => { if (e.target === lightbox) lightbox.hidden = true; });

  // ===========================================================================================
  // Selection
  // ===========================================================================================
  function setSelected(id) {
    if (editingId != null && editingId !== id) commitEditing();
    if (selectedId != null) {
      const prev = nodeEls.get(selectedId);
      if (prev) prev.classList.remove('selected');
    }
    selectedId = id;
    if (id != null) {
      const el = nodeEls.get(id);
      if (el) el.classList.add('selected');
    }
    paintTrail();
    updateInspector();
  }

  function selectedNode() {
    return selectedId != null ? findNode(selectedId) : null;
  }

  // scrolls the map so a node sits inside the viewport
  function revealNode(id) {
    const L = layoutById.get(id);
    if (!L) return;
    const vp = viewportSize();
    const sx = L.cx * scale + panX, sy = L.cy * scale + panY;
    const m = 80;
    let dx = 0, dy = 0;
    if (sx < m) dx = m - sx; else if (sx > vp.width - m) dx = vp.width - m - sx;
    if (sy < m) dy = m - sy; else if (sy > vp.height - m) dy = vp.height - m - sy;
    if (dx || dy) { viewToken++; panX += dx; panY += dy; applyTransform(); }
  }

  // ===========================================================================================
  // Inline editing
  // ===========================================================================================
  function startEditing(id, initialText, isNew) {
    const node = findNode(id);
    const el = nodeEls.get(id);
    if (!node || !el) return;
    if (editingId != null && editingId !== id) commitEditing();

    setSelected(id);
    editingId = id;
    editingIsNew = !!isNew;
    editSnapshot = snapshot();

    const txt = el.querySelector('.node-text');
    el.classList.add('editing');
    txt.classList.add('editing');
    // не plaintext-only: внутри узла можно сделать жирным кусок текста (⌘B),
    // а чужое оформление при вставке отсекает onEditPaste
    txt.contentEditable = 'true';
    if (initialText != null) txt.textContent = initialText;

    txt.focus();
    const range = document.createRange();
    range.selectNodeContents(txt);
    if (initialText != null) range.collapse(false);
    const sel = window.getSelection();
    sel.removeAllRanges();
    sel.addRange(range);

    txt.addEventListener('input', onEditInput);
    txt.addEventListener('blur', onEditBlur);
    txt.addEventListener('paste', onEditPaste);
    relayout();
    revealNode(id);
  }

  function onEditInput() { relayout(); }

  // вставляем только текст: иначе в узел приедут чужие шрифты, цвета и разметка
  function onEditPaste(e) {
    e.preventDefault();
    const text = (e.clipboardData && e.clipboardData.getData('text/plain')) || '';
    document.execCommand('insertText', false, text);
  }

  const isBoldKey = (e) => (e.metaKey || e.ctrlKey) && !e.altKey &&
    // по коду клавиши, а не по букве: в русской раскладке там «и»
    (e.code === 'KeyB' || (e.key || '').toLowerCase() === 'b');

  // Разбирает правленый текст на куски с флагом «жирный». Жирность берём из
  // вычисленного стиля, а не из тегов: с унаследованно жирного текста
  // execCommand снимает её спаном font-weight:normal, а не удалением <b>.
  function readEditedSegments(txt) {
    const segs = [];
    const push = (text, bold) => {
      if (!text) return;
      const prev = segs[segs.length - 1];
      if (prev && prev.bold === bold) prev.text += text;
      else segs.push({ text, bold });
    };
    const weightOf = (el) => (el.isConnected
      ? parseInt(getComputedStyle(el).fontWeight, 10) || 400
      : (el.closest('b, strong') ? 700 : 400));
    (function walk(parent) {
      Array.from(parent.childNodes).forEach((n, i) => {
        if (n.nodeType === 3) push(n.data.replace(/\u00a0/g, ' '), weightOf(parent) >= 600);
        else if (n.nodeName === 'BR') push('\n', false);
        else if (n.nodeType === 1) {
          // новую строку Chrome иногда оборачивает в <div>
          if (/^(DIV|P)$/.test(n.nodeName) && i > 0) push('\n', false);
          walk(n);
        }
      });
    })(txt);
    // хвостовые переводы строки — артефакт contenteditable, а не текст
    while (segs.length && /^\s*$/.test(segs[segs.length - 1].text) && /\n/.test(segs[segs.length - 1].text)) segs.pop();
    if (segs.length) segs[segs.length - 1].text = segs[segs.length - 1].text.replace(/\n+$/, '');
    return segs;
  }

  // Куски → заголовок и жирность узла. Весь текст жирный — это жирный узел,
  // без звёздочек; ни одного жирного — обычный; иначе звёздочки вокруг кусков.
  // bold: null — текста нет, жирность узла не трогаем.
  function composeTitle(segs) {
    const words = segs.filter((g) => /\S/.test(g.text));
    const plain = segs.map((g) => g.text).join('');
    if (!words.length) return { title: plain, bold: null };
    if (words.every((g) => g.bold)) return { title: plain, bold: true };
    if (!words.some((g) => g.bold)) return { title: plain, bold: false };
    const title = segs.map((g) => {
      if (!g.bold || !/\S/.test(g.text)) return g.text;
      // пробелы по краям выносим за звёздочки, иначе маркдаун их не признает
      const m = g.text.match(/^(\s*)([\s\S]*?\S)(\s*)$/);
      return m[1] + '**' + m[2] + '**' + m[3];
    }).join('');
    return { title, bold: false };
  }

  // Handled on window rather than on the editable span: the key event has to be
  // caught whether it is delivered to the caret or bubbles up from the document.
  function handleEditKey(e) {
    if (e.key === 'Escape') { e.preventDefault(); cancelEditing(); return true; }
    // жирным становится выделенный кусок; без выделения — то, что наберётся дальше
    if (isBoldKey(e)) { e.preventDefault(); document.execCommand('bold'); return true; }
    if (e.key === 'Enter' && !e.shiftKey) {
      e.preventDefault();
      const node = findNode(editingId);
      commitEditing(true);
      if (node) addSibling(node);
      return true;
    }
    if (e.key === 'Tab') {
      e.preventDefault();
      const node = findNode(editingId);
      commitEditing(true);
      if (node) addChild(node);
      return true;
    }
    return false;
  }

  function onEditBlur() { commitEditing(); }

  // Blur alone is not enough: a click on the sidebar or the inspector has to
  // commit the edit too, and the browser skips blur while the page is not focused.
  document.addEventListener('pointerdown', (e) => {
    if (editingId == null) return;
    const editingEl = nodeEls.get(editingId);
    const t = e.target;
    if (editingEl && t instanceof Element && t.closest('.node') === editingEl) return;
    commitEditing();
  }, true);

  function detachEditor(el) {
    const txt = el && el.querySelector('.node-text');
    if (!txt) return null;
    txt.removeEventListener('input', onEditInput);
    txt.removeEventListener('blur', onEditBlur);
    txt.removeEventListener('paste', onEditPaste);
    txt.contentEditable = 'false';
    txt.classList.remove('editing');
    el.classList.remove('editing');
    return txt;
  }

  // A node created for an edit that was left blank is thrown away again, the way
  // MindMeister does — except in the Tab/Enter chain, which keeps typing going.
  function dropIfBlank(id) {
    const node = findNode(id);
    if (!node || !node._parent) return false;
    if (decodeTitle(node.title) || (node.children || []).length || node.image) return false;
    const parent = node._parent;
    parent.children.splice(parent.children.indexOf(node), 1);
    reindexRanks(parent);
    if (undoStack.length) undoStack.pop();     // drop the entry that created it
    updateHistoryButtons();
    drawAll();
    setSelected(parent.id);
    return true;
  }

  function commitEditing(keepBlank) {
    if (editingId == null) return;
    const id = editingId;
    const wasNew = editingIsNew;
    editingId = null;
    editingIsNew = false;
    const el = nodeEls.get(id);
    const txt = detachEditor(el);
    const node = findNode(id);
    if (!node || !txt) { editSnapshot = null; return; }
    const res = composeTitle(readEditedSegments(txt));
    const boldChanged = res.bold != null && res.bold !== styleForNode(node, !node._parent).bold;
    if (decodeTitle(res.title) !== decodeTitle(node.title) || boldChanged) {
      if (editSnapshot) pushUndo(editSnapshot);
      node.title = res.title;
      if (boldChanged) patchStyle(node, { bold: res.bold });
      touch(node);
      markDirty();
      drawAll();
      setSelected(id);
    }
    editSnapshot = null;
    if (wasNew && !keepBlank) dropIfBlank(id);
  }

  function cancelEditing() {
    if (editingId == null) return;
    const id = editingId;
    const wasNew = editingIsNew;
    editingId = null;
    editingIsNew = false;
    const el = nodeEls.get(id);
    detachEditor(el);
    editSnapshot = null;
    drawAll();
    setSelected(id);
    if (wasNew) dropIfBlank(id);
  }

  // ===========================================================================================
  // Drag a node: onto another one to re-parent it, between two to reorder
  // ===========================================================================================
  const DROP_EDGE = 0.32;        // доля высоты узла сверху и снизу — зона «встать соседом»

  function attachNodeDrag(el, node) {
    el.addEventListener('pointerdown', (e) => {
      if (e.button !== 0) return;
      if (editingId === node.id) return;                       // let the caret work
      if (e.target.closest('.toggle, .add-child, .node-link, .node-thumb')) return;
      if (!node._parent) return;                               // the root stays put
      const start = { x: e.clientX, y: e.clientY };
      const pid = e.pointerId;
      let active = false, ghost = null, source = null;

      const move = (ev) => {
        if (ev.pointerId !== pid) return;      // чужой палец в этот жест не вмешивается
        if (!active) {
          if (Math.abs(ev.clientX - start.x) + Math.abs(ev.clientY - start.y) < 5) return;
          if (dragNode) return;                // один узел за раз
          active = true;
          dragNode = node;
          // правка соседнего узла коммитится в capture-фазе и пересобирает DOM,
          // так что элемент берём заново, а не из замыкания
          source = nodeEls.get(node.id) || el;
          ghost = makeGhost(source, ev.clientX, ev.clientY);
          source.classList.add('drag-source');
        }
        moveGhost(ghost, ev.clientX, ev.clientY);
        markDropTarget(ev.clientX, ev.clientY, node);
      };
      const finish = (plan) => {
        window.removeEventListener('pointermove', move);
        window.removeEventListener('pointerup', up);
        window.removeEventListener('pointercancel', cancel);
        if (!active) return;
        source.classList.remove('drag-source');
        if (ghost && ghost.el.parentNode) ghost.el.parentNode.removeChild(ghost.el);
        clearDropTarget();
        dragNode = null;
        if (plan) moveNodeTo(node, plan.parent, plan.into ? null : plan.index);
      };
      const up = (ev) => { if (!ev || ev.pointerId === pid) finish(dropPlan); };
      const cancel = (ev) => { if (!ev || ev.pointerId === pid) finish(null); };
      window.addEventListener('pointermove', move);
      window.addEventListener('pointerup', up);
      window.addEventListener('pointercancel', cancel);
    });
  }

  // Копия узла, летящая за курсором. Держим её в том же месте под курсором, за
  // которое взялись, и в масштабе карты — иначе она прыгает и меняет размер.
  function makeGhost(el, clientX, clientY) {
    const r = el.getBoundingClientRect();
    const ghost = el.cloneNode(true);
    ghost.classList.add('drag-ghost');
    ghost.classList.remove('selected', 'editing', 'drag-source');
    ghost.style.width = el.offsetWidth + 'px';
    ghost.style.left = '0px';
    ghost.style.top = '0px';
    document.body.appendChild(ghost);
    const g = {
      el: ghost,
      dx: clientX - (r.left + r.width / 2),
      dy: clientY - (r.top + r.height / 2),
    };
    moveGhost(g, clientX, clientY);
    return g;
  }

  function moveGhost(g, clientX, clientY) {
    if (!g) return;
    g.el.style.transform =
      `translate(${clientX - g.dx}px, ${clientY - g.dy}px) translate(-50%, -50%) scale(${scale})`;
  }

  function idFromEl(el) {
    const raw = el.dataset.id;
    for (const id of nodeEls.keys()) if (String(id) === raw) return id;
    return null;
  }

  // Верх и низ узла означают «встать его соседом», середина — «стать его
  // ребёнком». У корня соседей нет, поэтому в него можно только вложить.
  function planDrop(clientX, clientY, dragged) {
    const hit = document.elementFromPoint(clientX, clientY);
    const nodeEl = hit && hit.closest ? hit.closest('.node') : null;
    if (!nodeEl) return null;
    const target = findNode(idFromEl(nodeEl));
    if (!target || target === dragged || isDescendant(target, dragged)) return null;

    const r = nodeEl.getBoundingClientRect();
    const zone = r.height ? (clientY - r.top) / r.height : 0.5;
    const parent = target._parent;
    if (parent && (zone < DROP_EDGE || zone > 1 - DROP_EDGE)) {
      const after = zone > 0.5;
      return {
        parent,
        index: parent.children.indexOf(target) + (after ? 1 : 0),
        anchor: target, after, el: nodeEl,
      };
    }
    if (target === dragged._parent) return null;    // уже его ребёнок — вкладывать некуда
    return { parent: target, index: null, into: true, el: nodeEl };
  }

  function markDropTarget(clientX, clientY, dragged) {
    const plan = planDrop(clientX, clientY, dragged);
    const el = plan && plan.into ? plan.el : null;
    if (el !== dropTargetEl) {
      if (dropTargetEl) dropTargetEl.classList.remove('drop-target');
      dropTargetEl = el;
      if (dropTargetEl) dropTargetEl.classList.add('drop-target');
    }
    dropPlan = plan;
    showDropMark(plan && !plan.into ? plan : null);
  }

  function showDropMark(plan) {
    const L = plan ? layoutById.get(plan.anchor.id) : null;
    if (!L) { dropMark.hidden = true; return; }
    const y = L.cy + (plan.after ? 1 : -1) * (L.h / 2 + V_GAP / 2);
    // шире узла, чтобы концы полосы торчали из-под летящей копии
    const over = 18 / scale;
    dropMark.style.left = (L.cx - L.w / 2 - over) + 'px';
    dropMark.style.top = y + 'px';
    dropMark.style.width = (L.w + over * 2) + 'px';
    dropMark.style.height = (3 / scale) + 'px';   // полоса лежит внутри масштабируемого слоя
    dropMark.hidden = false;
  }

  function clearDropTarget() {
    if (dropTargetEl) dropTargetEl.classList.remove('drop-target');
    dropTargetEl = null;
    dropPlan = null;
    showDropMark(null);
  }

  // ===========================================================================================
  // Inspector
  // ===========================================================================================
  function renderStylePalette() {
    const box = $('stylePalette');
    box.innerHTML = '';
    const reset = document.createElement('button');
    reset.className = 'style-swatch reset';
    reset.innerHTML = '<svg width="16" height="16" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><circle cx="12" cy="12" r="8"/><path d="m6.5 17.5 11-11"/></svg>';
    reset.title = 'Сбросить оформление';
    reset.addEventListener('click', () => {
      const n = selectedNode();
      if (n) resetNodeStyle(n);
    });
    box.appendChild(reset);

    // most exported maps carry no palette of their own — offer the stock one
    const themeStyles = (currentMap && currentMap.theme && currentMap.theme.styles) || [];
    const styles = themeStyles.length ? themeStyles : DEFAULT_THEME.styles;
    styles.forEach((s) => {
      const sw = document.createElement('button');
      sw.className = 'style-swatch';
      sw.style.background = hex(s.backgroundColor, '#ffffff');
      sw.style.color = hex(s.color, '#3d474d');
      sw.textContent = 'A';
      sw.title = 'Применить стиль темы';
      sw.addEventListener('click', () => {
        const n = selectedNode();
        if (!n) return;
        setNodeStyle(n, {
          color: bare(hex(s.color, '3D474D')),
          backgroundColor: s.backgroundColor ? bare(s.backgroundColor) : null,
          borderColor: s.borderColor ? bare(s.borderColor) : null,
        });
      });
      box.appendChild(sw);
    });
  }

  function setInspectorOpen(open) {
    inspectorOpen = !!open;
    $('styleBtn').classList.toggle('on', inspectorOpen);
    try { localStorage.setItem('mv.inspector', inspectorOpen ? '1' : '0'); } catch (e) { /* private mode */ }
    updateInspector();
  }

  function updateInspector() {
    inspector.hidden = !inspectorOpen || !currentMap;
    if (inspector.hidden) return;
    const node = selectedNode();
    $('inspEmpty').hidden = !!node;
    inspector.querySelector('.insp-body').hidden = !node;
    if (!node) return;
    const isRoot = !node._parent;
    const eff = styleForNode(node, isRoot);
    const st = node.style || {};

    $('boldBtn').classList.toggle('on', !!eff.bold);
    $('italicBtn').classList.toggle('on', !!eff.italic);
    $('fontSizeSel').value = String(st.fontSize || (isRoot ? 150 : 100));
    $('shapeSel').value = eff.pill ? 'pill' : 'box';
    $('textColor').value = eff.color.length === 7 ? eff.color : '#3d474d';
    $('bgColor').value = eff.background.length === 7 ? eff.background : '#ffffff';
    $('linkInput').value = (node.link && node.link.url) || '';
    $('noteInput').value = node.note ? (typeof node.note === 'string' ? node.note : node.note.text || '') : '';
    $('deleteNodeBtn').disabled = isRoot;
  }

  function withSelected(fn) {
    const n = selectedNode();
    if (n) fn(n);
  }

  $('inspClose').addEventListener('click', () => setInspectorOpen(false));
  $('styleBtn').addEventListener('click', () => setInspectorOpen(!inspectorOpen));
  $('boldBtn').addEventListener('click', () => withSelected(toggleNodeBold));
  $('italicBtn').addEventListener('click', () => withSelected((n) => {
    setNodeStyle(n, { italic: !styleForNode(n, !n._parent).italic });
  }));
  $('fontSizeSel').addEventListener('change', (e) => withSelected((n) => {
    setNodeStyle(n, { fontSize: Number(e.target.value) });
  }));
  $('shapeSel').addEventListener('change', (e) => withSelected((n) => {
    setNodeStyle(n, { boxStyle: e.target.value === 'pill' ? 'pill' : null });
  }));
  $('textColor').addEventListener('change', (e) => withSelected((n) => {
    setNodeStyle(n, { color: bare(e.target.value) });
  }));
  $('bgColor').addEventListener('change', (e) => withSelected((n) => {
    const v = bare(e.target.value);
    setNodeStyle(n, { backgroundColor: v, borderColor: v });
  }));
  $('linkInput').addEventListener('change', (e) => withSelected((n) => {
    const url = e.target.value.trim();
    pushUndo();
    n.link = url ? Object.assign({}, n.link || {}, { url }) : null;
    touch(n);
    drawAll();
    markDirty();
  }));
  $('noteInput').addEventListener('change', (e) => withSelected((n) => {
    const text = e.target.value;
    pushUndo();
    if (!text.trim()) n.note = null;
    else if (n.note && typeof n.note === 'object') n.note = Object.assign({}, n.note, { text });
    else n.note = text;
    touch(n);
    drawAll();
    markDirty();
  }));
  $('deleteNodeBtn').addEventListener('click', () => withSelected(deleteNode));

  // ===========================================================================================
  // Saving
  // ===========================================================================================
  // Значки состояния сохранения. Текст уходит в title: подпись в шапке спорила
  // с названием карты, а знать, что именно случилось, всё равно надо.
  const STATUS_ICONS = {
    saved: '<path d="M7 18.5a4.5 4.5 0 0 1-.6-8.96A6 6 0 0 1 17.9 9.1 4.75 4.75 0 0 1 17.25 18.5H7Z"/><path d="m9.5 13.6 1.8 1.8 3.4-3.6"/>',
    saving: '<path d="M12 3.5a8.5 8.5 0 1 1-8.5 8.5"/>',
    dirty: '<path d="M7 18.5a4.5 4.5 0 0 1-.6-8.96A6 6 0 0 1 17.9 9.1 4.75 4.75 0 0 1 17.25 18.5H7Z"/><circle cx="12" cy="13.5" r="1.6" fill="currentColor" stroke="none"/>',
    error: '<circle cx="12" cy="12" r="9"/><path d="M12 7.5v5"/><circle cx="12" cy="16.3" r="1.1" fill="currentColor" stroke="none"/>',
    readonly: '<path d="M2.5 12S6 5.5 12 5.5 21.5 12 21.5 12 18 18.5 12 18.5 2.5 12 2.5 12Z"/><circle cx="12" cy="12" r="3"/>',
  };

  function setStatus(text, kind) {
    const key = STATUS_ICONS[kind] ? kind : 'saved';
    saveStatusEl.className = 'save-status ' + key;
    saveStatusEl.title = text || '';
    saveStatusEl.setAttribute('aria-label', text || '');
    saveStatusEl.innerHTML =
      '<svg width="20" height="20" viewBox="0 0 24 24" fill="none" stroke="currentColor" ' +
      'stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">' + STATUS_ICONS[key] + '</svg>';
  }

  function markDirty() {
    dirty = true;
    setStatus('Есть несохранённые изменения', 'dirty');
    scheduleSave();
  }

  function scheduleSave() {
    clearTimeout(saveTimer);
    saveTimer = setTimeout(() => { saveNow(); }, 1200);
  }

  function serializeMap() {
    const out = cleanClone(currentMap);
    return JSON.stringify(out);
  }

  async function buildMindBlob() {
    const zip = currentZip || new JSZip();
    zip.file('map.json', serializeMap());
    return zip.generateAsync({ type: 'blob', compression: 'DEFLATE' });
  }

  async function ensureWritePermission(handle) {
    if (!handle || !handle.queryPermission) return true;
    if ((await handle.queryPermission({ mode: 'readwrite' })) === 'granted') return true;
    try {
      return (await handle.requestPermission({ mode: 'readwrite' })) === 'granted';
    } catch (err) {
      return false;   // requestPermission needs a user gesture; the status bar offers a retry
    }
  }

  // Keep the untouched MindMeister export around before writing over it.
  async function backupOriginal() {
    const f = currentFileNode;
    if (!f || !f.handle || !rootDirHandle) return;
    const key = (f.path || []).concat(f.name).join('/');
    if (backedUp.has(key)) return;
    try {
      let dir = await rootDirHandle.getDirectoryHandle(BACKUP_DIR, { create: true });
      for (const seg of f.path || []) dir = await dir.getDirectoryHandle(seg, { create: true });
      try {
        await dir.getFileHandle(f.name);
        backedUp.add(key);
        return;                                  // an earlier session already saved a copy
      } catch (err) { /* no backup yet — make one */ }
      const original = await f.handle.getFile();
      const fh = await dir.getFileHandle(f.name, { create: true });
      const w = await fh.createWritable();
      await w.write(await original.arrayBuffer());
      await w.close();
      backedUp.add(key);
    } catch (err) {
      console.warn('Не удалось сделать резервную копию', err);
    }
  }

  async function saveNow() {
    if (!currentMap || !dirty) return;
    const handle = currentFileNode && currentFileNode.handle;
    if (!handle) {
      setStatus('Нет доступа к файлу — нажмите, чтобы скачать .mind', 'error');
      return;
    }
    if (saving) { saveQueued = true; return; }
    saving = true;
    setStatus('Сохранение…', 'saving');
    try {
      if (!(await ensureWritePermission(handle))) {
        setStatus('Нужно разрешение на запись — нажмите здесь', 'error');
        return;
      }
      await backupOriginal();
      const blob = await buildMindBlob();
      const w = await handle.createWritable();
      await w.write(blob);
      await w.close();
      dirty = false;
      const t = new Date();
      setStatus('Сохранено в ' + String(t.getHours()).padStart(2, '0') + ':' + String(t.getMinutes()).padStart(2, '0'), 'saved');
    } catch (err) {
      console.error(err);
      setStatus('Ошибка сохранения: ' + err.message, 'error');
    } finally {
      saving = false;
      if (saveQueued) { saveQueued = false; scheduleSave(); }
    }
  }

  async function downloadCurrentMap() {
    if (!currentMap) return;
    const blob = await buildMindBlob();
    const url = URL.createObjectURL(blob);
    const a = document.createElement('a');
    a.href = url;
    a.download = (mapTitleEl.textContent || 'map') + '.mind';
    document.body.appendChild(a);
    a.click();
    a.remove();
    setTimeout(() => URL.revokeObjectURL(url), 5000);
  }

  // the status line doubles as the retry button when a save could not go through
  saveStatusEl.addEventListener('click', () => {
    if (!saveStatusEl.classList.contains('error')) return;
    if (currentFileNode && currentFileNode.handle) saveNow();
    else downloadCurrentMap();
  });

  window.addEventListener('beforeunload', (e) => {
    if (!dirty) return;
    e.preventDefault();
    e.returnValue = '';
  });

  // ===========================================================================================
  // Creating a map
  // ===========================================================================================
  const DEFAULT_THEME = {
    name: 'default',
    root_style: { fontSize: 150, boxStyle: 2, color: 'FFFFFF', backgroundColor: '4DC4FF', borderColor: '4DC4FF', bold: false, italic: false, borderWidth: 2 },
    root_children_style: { fontSize: 120, boxStyle: 2, color: '3D474D', backgroundColor: 'FFFFFF', borderColor: 'FFFFFF', bold: true, italic: false, borderWidth: 2 },
    nodes_style: { fontSize: 100, boxStyle: 2, color: '444E53', backgroundColor: null, borderColor: null, bold: false, italic: false, borderWidth: 2 },
    background: { image: null, color: 'F0F5F8', repeat: true },
    line: { color: 'CED5D9', style: 2 },
    styles: [
      { fontSize: 150, boxStyle: 2, color: 'FFFFFF', backgroundColor: '4DC4FF', borderColor: '4DC4FF', bold: false, italic: false, borderWidth: 2 },
      { fontSize: 120, boxStyle: 2, color: '3D474D', backgroundColor: 'FFFFFF', borderColor: 'FFFFFF', bold: true, italic: false, borderWidth: 2 },
      { fontSize: 100, boxStyle: 2, color: '444E53', backgroundColor: null, borderColor: null, bold: false, italic: false, borderWidth: 2 },
      { fontSize: 100, boxStyle: 2, color: '3D474D', backgroundColor: 'FFE9A6', borderColor: 'FFE9A6', bold: false, italic: false, borderWidth: 2 },
      { fontSize: 100, boxStyle: 2, color: 'FCF5DE', backgroundColor: 'EB5F52', borderColor: 'EB5F52', bold: false, italic: false, borderWidth: 2 },
      { fontSize: 100, boxStyle: 2, color: 'FFFFFF', backgroundColor: 'CED5D9', borderColor: 'CED5D9', bold: false, italic: false, borderWidth: 2 },
    ],
    colors: ['F0F5F8', 'CED5D9', '4DC4FF', 'FFFFFF', '3D474D', '444E53', 'FFE9A6', 'EB5F52', 'FCF5DE'],
  };

  function blankMap(title) {
    const ts = nowIso();
    const root = {
      id: 1, title, rank: null, pos: [null, null], icon: null, style: null,
      created_at: ts, updated_at: ts, note: null, link: null, links: [],
      task: { from: null, until: null, resource: null, effort: null, notify: 1 },
      external_task: null, attachments: [], image: null, children: [],
      boundary: null, video: null, property: null,
    };
    return {
      map_version: '3.0', links_exported: true, ranks_exported: false, root,
      attachments: [], connections: [], images: [],
      theme: JSON.parse(JSON.stringify(DEFAULT_THEME)),
      slides: [], layout: 4, custom_colors: [],
    };
  }

  const INVALID_FS_CHARS = /[\\/:*?"<>|]/g;

  async function createNewMap() {
    const title = (prompt('Название новой карты', 'Новая карта') || '').trim();
    if (!title) return;
    const fileName = title.replace(INVALID_FS_CHARS, '_').slice(0, 120) + '.mind';

    // a new map goes next to the map you are looking at, otherwise into the root
    const dirHandle = (currentFileNode && currentFileNode.dirHandle) || rootDirHandle;
    const dirPath = (currentFileNode && currentFileNode.path) || [];

    if (dirty) await saveNow();

    if (currentImages) Object.values(currentImages).forEach((u) => URL.revokeObjectURL(u));
    currentImages = {};
    currentImageSizes = {};
    currentZip = null;
    currentMap = blankMap(title);
    collapsed = new Set();
    undoStack = []; redoStack = [];
    selectedId = null; editingId = null;

    if (!dirHandle) {
      // no folder access (drag & drop session) — the map lives in memory only
      currentFileNode = { type: 'file', name: fileName, path: [] };
      setActiveFile(null);
      dirty = true;
      setStatus('Нет доступа к папке — нажмите, чтобы скачать .mind', 'error');
      renderMapUI(title, 'Без папки');
      setSelected(currentMap.root.id);
      return;
    }

    if (!(await ensureWritePermission(rootDirHandle))) {
      alert('Нужно разрешение на запись в папку, чтобы создавать карты.');
      return;
    }
    try {
      const handle = await dirHandle.getFileHandle(fileName, { create: true });
      currentFileNode = { type: 'file', name: fileName, handle, dirHandle, path: dirPath };
      backedUp.add(dirPath.concat(fileName).join('/'));   // a brand new file has no original
      const blob = await buildMindBlob();
      const w = await handle.createWritable();
      await w.write(blob);
      await w.close();
      dirty = false;
      setStatus('Сохранено', 'saved');
    } catch (err) {
      console.error(err);
      alert('Не удалось создать файл: ' + err.message);
      return;
    }

    renderMapUI(title, dirPath.join(' / ') || 'Мои карты');
    setSelected(currentMap.root.id);
    if (rootDirHandle) {
      await loadDirectory(rootDirHandle);          // show the new file in the sidebar
      highlightOpenFile();
    }
  }

  function highlightOpenFile() {
    if (!currentFileNode) return;
    const list = flattenMindFiles(fileTree, []);
    const match = list.find((f) => f.name === currentFileNode.name);
    if (match && match._el) {
      // keep editing through the handle from the fresh scan
      currentFileNode = match;
      setActiveFile(match._el);
    }
  }

  // ===========================================================================================
  // Pan & zoom
  // ===========================================================================================
  // Клетка холста, как в Miro: едет вместе с картой, а на мелком масштабе
  // редеет вдвое, чтобы не превращаться в серую рябь.
  const GRID_STEP = 24;

  function applyTransform() {
    canvasLayer.style.transform = `translate(${panX}px, ${panY}px) scale(${scale})`;
    zoomLevelEl.textContent = Math.round(scale * 100) + '%';
    let cell = GRID_STEP * scale;
    while (cell < 12) cell *= 2;
    viewport.style.backgroundSize = `${cell}px ${cell}px`;
    viewport.style.backgroundPosition = `${panX}px ${panY}px`;
  }

  function zoomAt(clientX, clientY, factor) {
    viewToken++;
    const newScale = clamp(scale * factor, MIN_SCALE, MAX_SCALE);
    const worldX = (clientX - panX) / scale;
    const worldY = (clientY - panY) / scale;
    panX = clientX - worldX * newScale;
    panY = clientY - worldY * newScale;
    scale = newScale;
    applyTransform();
  }

  // the rect can still be empty before the first paint — fall back to the window.
  // Шапка и инспектор теперь плавают поверх холста и места у него не отнимают.
  function viewportSize() {
    const r = viewport.getBoundingClientRect();
    return {
      width: Math.max(320, r.width || window.innerWidth - sidebar.offsetWidth),
      height: Math.max(240, r.height || window.innerHeight),
    };
  }

  // …and if it is not laid out yet, wait for a frame that has real geometry
  function whenViewportReady(fn, tries) {
    const r = viewport.getBoundingClientRect();
    if ((r.width > 0 && r.height > 0) || (tries || 0) >= 10) { fn(); return; }
    // a timer, not rAF: frames never arrive while the tab is hidden
    setTimeout(() => whenViewportReady(fn, (tries || 0) + 1), 32);
  }

  function fitScale() {
    const { minX, maxX, minY, maxY } = mapBounds;
    const pad = 48;
    const bboxW = Math.max(1, maxX - minX) + pad * 2;
    const bboxH = Math.max(1, maxY - minY) + pad * 2;
    const vp = viewportSize();
    return clamp(Math.min(vp.width / bboxW, vp.height / bboxH), MIN_SCALE, 1);
  }

  // Big maps are unreadable when squeezed into the viewport, so open them at a
  // legible zoom parked on the root instead.
  function resetView() {
    if (!currentMap || !mapBounds) return;
    const token = ++viewToken;
    whenViewportReady(() => { if (token === viewToken) applyResetView(); });
  }

  function applyResetView() {
    if (!currentMap || !mapBounds) return;
    if (fitScale() >= 0.4) { fitToScreen(); return; }
    const root = layoutById.get(currentMap.root.id);
    const vp = viewportSize();
    scale = 0.85;
    const mapW = (mapBounds.maxX - mapBounds.minX) * scale;
    const hasLeftBranch = mapBounds.minX < root.cx - root.w / 2 - 1;
    if (mapW + 96 <= vp.width) {
      panX = vp.width / 2 - ((mapBounds.minX + mapBounds.maxX) / 2) * scale;
    } else if (hasLeftBranch) {
      panX = vp.width / 2 - root.cx * scale;
    } else {
      panX = 48 - (root.cx - root.w / 2) * scale;
    }
    panY = vp.height / 2 - root.cy * scale;
    applyTransform();
  }

  function fitToScreen() {
    if (!currentMap || !mapBounds) return;
    viewToken++;
    const { minX, maxX, minY, maxY } = mapBounds;
    const vp = viewportSize();
    const s = fitScale();
    scale = s;
    const cx = (minX + maxX) / 2;
    const cy = (minY + maxY) / 2;
    panX = vp.width / 2 - cx * s;
    panY = vp.height / 2 - cy * s;
    applyTransform();
  }

  // deltaMode: 0 — пиксели (трекпад и почти все мыши), 1 — строки, 2 — экраны
  function wheelPixels(delta, mode) {
    if (mode === 1) return delta * 16;
    if (mode === 2) return delta * viewportSize().height;
    return delta;
  }

  // Трекпад присылает и прокрутку двумя пальцами, и щипок одним и тем же
  // событием wheel — щипок отличается выставленным ctrlKey (браузер добавляет
  // его сам). Поэтому: два пальца двигают холст, щипок масштабирует. Ctrl/Cmd
  // с колесом тоже масштабирует — для обычной мыши.
  viewport.addEventListener('wheel', (e) => {
    e.preventDefault();
    if (e.ctrlKey || e.metaKey) {
      const rect = viewport.getBoundingClientRect();
      // Щипок присылает много мелких дельт, а щелчок колеса — одну крупную
      // (около 100). Обрезаем её, иначе один щелчок с Ctrl прыгает втрое.
      const d = clamp(wheelPixels(e.deltaY, e.deltaMode), -20, 20);
      const factor = Math.exp(-d * 0.01);   // экспонента даёт плавный и обратимый шаг
      zoomAt(e.clientX - rect.left, e.clientY - rect.top, factor);
      return;
    }
    viewToken++;
    panX -= wheelPixels(e.deltaX, e.deltaMode);
    panY -= wheelPixels(e.deltaY, e.deltaMode);
    applyTransform();
  }, { passive: false });

  let dragging = false, dragStart = null;
  viewport.addEventListener('pointerdown', (e) => {
    if (e.target.closest('.node')) return;
    if (editingId != null) commitEditing();
    setSelected(null);
    viewToken++;
    dragging = true;
    dragStart = { x: e.clientX, y: e.clientY, panX, panY };
    viewport.classList.add('grabbing');
    // capture is a nicety; a pointer id the browser does not know must not
    // take the whole handler down with it
    try { viewport.setPointerCapture(e.pointerId); } catch (err) { /* keep panning */ }
  });
  viewport.addEventListener('pointermove', (e) => {
    if (!dragging) return;
    panX = dragStart.panX + (e.clientX - dragStart.x);
    panY = dragStart.panY + (e.clientY - dragStart.y);
    applyTransform();
  });
  ['pointerup', 'pointercancel'].forEach((ev) =>
    viewport.addEventListener(ev, () => { dragging = false; viewport.classList.remove('grabbing'); })
  );

  $('zoomInBtn').addEventListener('click', () => {
    const vp = viewportSize();
    zoomAt(vp.width / 2, vp.height / 2, 1.2);
  });
  $('zoomOutBtn').addEventListener('click', () => {
    const vp = viewportSize();
    zoomAt(vp.width / 2, vp.height / 2, 1 / 1.2);
  });
  $('fitBtn').addEventListener('click', fitToScreen);
  $('undoBtn').addEventListener('click', undo);
  $('redoBtn').addEventListener('click', redo);

  $('expandAllBtn').addEventListener('click', () => {
    if (!currentMap) return;
    collapsed.clear();
    drawAll();
    resetView();
  });
  $('collapseAllBtn').addEventListener('click', () => {
    if (!currentMap) return;
    collapsed = new Set();
    (function walk(node) {
      if (node._parent && (node.children || []).length) collapsed.add(node.id);
      (node.children || []).forEach(walk);
    })(currentMap.root);
    drawAll();
    fitToScreen();
  });

  // ===========================================================================================
  // Keyboard
  // ===========================================================================================
  function siblingStep(node, delta) {
    const parent = node._parent;
    if (!parent) return null;
    const list = parent.children || [];
    return list[list.indexOf(node) + delta] || null;
  }

  function navigate(key) {
    const node = selectedNode();
    if (!node) return;
    let target = null;
    if (key === 'ArrowUp') target = siblingStep(node, -1);
    else if (key === 'ArrowDown') target = siblingStep(node, 1);
    else if (!node._parent) {
      // the root fans out both ways, so each arrow picks its own side
      const want = key === 'ArrowLeft' ? -1 : 1;
      target = childrenOf(node).find((c) => sideOf(c) === want) || null;
    } else {
      const dir = (layoutById.get(node.id) || { dir: 1 }).dir;
      const towardsChildren = (key === 'ArrowRight' && dir > 0) || (key === 'ArrowLeft' && dir < 0);
      target = towardsChildren ? childrenOf(node)[0] || null : node._parent;
    }
    if (target) { setSelected(target.id); revealNode(target.id); }
  }

  window.addEventListener('keydown', (e) => {
    if (e.key === 'Escape' && !lightbox.hidden) { lightbox.hidden = true; return; }
    // ⌘\ работает всегда — и без карты, и в поиске, и посреди правки узла
    if ((e.metaKey || e.ctrlKey) && e.key === '\\') {
      e.preventDefault();
      setZen(!appEl.classList.contains('zen'));
      return;
    }
    // пока открыт список тем, клавиши его: иначе Tab создаёт узел под меню
    if (themePop.matches(':popover-open')) return;
    const t = e.target;
    if (t instanceof Element && t.closest('input, textarea')) return;
    if (!currentMap) return;
    if (editingId != null) { handleEditKey(e); return; }

    const mod = e.metaKey || e.ctrlKey;
    if (mod && e.key.toLowerCase() === 'z') {
      e.preventDefault();
      if (e.shiftKey) redo(); else undo();
      return;
    }
    if (isBoldKey(e)) {
      e.preventDefault();
      withSelected(toggleNodeBold);
      return;
    }
    if (mod && e.key.toLowerCase() === 's') {
      e.preventDefault();
      dirty = true;
      saveNow();
      return;
    }
    if (mod) return;

    const node = selectedNode();

    if (e.key === 'Tab') {
      e.preventDefault();
      addChild(node || currentMap.root);
      return;
    }
    if (e.key === 'Enter') {
      e.preventDefault();
      if (!node) { setSelected(currentMap.root.id); return; }
      addSibling(node);
      return;
    }
    if (e.key === 'F2' && node) { e.preventDefault(); startEditing(node.id); return; }
    if ((e.key === 'Delete' || e.key === 'Backspace') && node) {
      e.preventDefault();
      deleteNode(node);
      return;
    }
    if (e.key === 'Escape') { setSelected(null); return; }
    if (e.key.startsWith('Arrow') && node) {
      e.preventDefault();
      if (e.altKey) reorderNode(node, e.key === 'ArrowUp' ? -1 : e.key === 'ArrowDown' ? 1 : 0);
      else navigate(e.key);
      return;
    }

    // with a node selected, typing replaces its text — the MindMeister habit
    if (node && e.key.length === 1 && !e.altKey) {
      e.preventDefault();
      startEditing(node.id, e.key);
      return;
    }

    const vp = viewportSize();
    if (e.key === '+' || e.key === '=') zoomAt(vp.width / 2, vp.height / 2, 1.2);
    else if (e.key === '-' || e.key === '_') zoomAt(vp.width / 2, vp.height / 2, 1 / 1.2);
    else if (e.key === '0') fitToScreen();
  });

  // ===========================================================================================
  // Opening a folder
  // ===========================================================================================
  async function loadDirectory(handle) {
    rootDirHandle = handle;
    fileTree = await scanDirectoryHandle(handle, handle.name, []);
    renderSidebar();
  }

  async function pickFolder() {
    if (!window.showDirectoryPicker) {
      alert('Ваш браузер не поддерживает выбор папки. Перетащите файлы .mind в окно.');
      return;
    }
    try {
      // ask for write access up front so autosave does not stall on a prompt
      const handle = await window.showDirectoryPicker({ mode: 'readwrite' });
      await idbSet('dirHandle', handle);
      await loadDirectory(handle);
    } catch (err) {
      if (err.name !== 'AbortError') console.error(err);
    }
  }
  // ===========================================================================================
  // Sidebar collapse
  // ===========================================================================================
  function setSidebarCollapsed(collapsed) {
    sidebar.classList.toggle('collapsed', !!collapsed);
    $('sidebarToggle').title = collapsed ? 'Развернуть панель' : 'Свернуть панель';
    try { localStorage.setItem('mv.sidebar', collapsed ? '0' : '1'); } catch (e) { /* private mode */ }
  }
  $('sidebarToggle').addEventListener('click', () => {
    setSidebarCollapsed(!sidebar.classList.contains('collapsed'));
  });

  // ===========================================================================================
  // Внешний вид: тема приложения, одна на все карты
  // ===========================================================================================
  const THEME_NAMES = { classic: 'Базовая', light: 'Светлая', dark: 'Тёмная' };
  const themePop = $('themePop');

  function setTheme(id) {
    if (!THEME_NAMES[id]) id = 'classic';
    if (editingId != null) commitEditing();   // drawAll ниже пересоздаст узлы
    themeId = id;
    document.documentElement.dataset.theme = id;
    try { localStorage.setItem('mv.theme', id); } catch (e) { /* private mode */ }
    $('themeName').textContent = THEME_NAMES[id];
    themePop.querySelectorAll('input').forEach((r) => { r.checked = r.value === id; });
    drawAll();                                // отступы у тем разные — раскладку меряем заново
  }

  themePop.addEventListener('change', (e) => {
    const id = e.target.value;
    if (document.startViewTransition && !document.hidden) document.startViewTransition(() => setTheme(id));
    else setTheme(id);
  });

  // список раскрывается вверх от кнопки; в свёрнутой панели — тоже от неё
  themePop.addEventListener('beforetoggle', (e) => {
    if (e.newState !== 'open') return;
    const r = $('themeBtn').getBoundingClientRect();
    themePop.style.left = r.left + 'px';
    themePop.style.bottom = (window.innerHeight - r.top + 10) + 'px';
  });
  themePop.addEventListener('toggle', (e) => {
    const current = themePop.querySelector('input:checked');
    if (e.newState === 'open' && current) current.focus();   // дальше темы листаются стрелками
  });

  // ===========================================================================================
  // Zen: ⌘\ убирает все панели, остаётся холст
  // ===========================================================================================
  let zenHintTimer = null;

  function setZen(on) {
    if (appEl.classList.contains('zen') === !!on) return;
    if (on && themePop.matches(':popover-open')) themePop.hidePopover();
    // панели меняют размер вьюпорта, поэтому карта уехала бы по экрану —
    // компенсируем сдвигом панорамы на столько же
    const before = viewport.getBoundingClientRect();
    appEl.classList.toggle('zen', !!on);
    const after = viewport.getBoundingClientRect();
    panX += before.left - after.left;
    panY += before.top - after.top;
    applyTransform();

    clearTimeout(zenHintTimer);
    zenHint.hidden = true;
    if (on) {
      // перезапускаем анимацию: без reflow второй показ подсказки не сыграет
      void zenHint.offsetWidth;
      zenHint.hidden = false;
      zenHintTimer = setTimeout(() => { zenHint.hidden = true; }, 2400);
    }
  }

  $('openFolderBtn').addEventListener('click', pickFolder);
  $('openFolderBtn2').addEventListener('click', pickFolder);
  $('newMapBtn').addEventListener('click', createNewMap);
  $('newMapBtn2').addEventListener('click', createNewMap);

  // ===========================================================================================
  // Drag & drop fallback
  // ===========================================================================================
  // dragenter/dragleave also fire for every child element under the cursor, so
  // count them instead of hiding the overlay on the first leave
  let dragDepth = 0;
  window.addEventListener('dragenter', (e) => {
    e.preventDefault();
    dragDepth++;
    dropOverlay.hidden = false;
  });
  window.addEventListener('dragover', (e) => e.preventDefault());
  window.addEventListener('dragleave', () => {
    dragDepth = Math.max(0, dragDepth - 1);
    if (dragDepth === 0) dropOverlay.hidden = true;
  });
  window.addEventListener('drop', () => { dragDepth = 0; dropOverlay.hidden = true; });
  window.addEventListener('drop', async (e) => {
    e.preventDefault();
    const items = Array.from(e.dataTransfer.items || []);
    const entries = items.map((it) => it.webkitGetAsEntry && it.webkitGetAsEntry()).filter(Boolean);
    if (entries.length === 0) return;
    const roots = [];
    for (const entry of entries) {
      const scanned = await scanDroppedEntry(entry);
      if (scanned) roots.push(scanned);
    }
    if (!roots.length) {
      alert('В перетащенных файлах нет карт .mind');
      return;
    }
    rootDirHandle = null;   // dropped entries carry no writable handles
    fileTree = roots.length === 1 && roots[0].type === 'folder'
      ? roots[0]
      : { type: 'folder', name: 'Перетащенные файлы', children: roots };
    renderSidebar();
  });

  // ===========================================================================================
  // Init
  // ===========================================================================================
  (async function init() {
    if (!window.showDirectoryPicker) folderApiWarning.hidden = false;
    setTheme(document.documentElement.dataset.theme);
    try {
      setSidebarCollapsed(localStorage.getItem('mv.sidebar') === '0');
      setInspectorOpen(localStorage.getItem('mv.inspector') === '1');
    } catch (e) {
      setInspectorOpen(false);
    }
    try {
      const handle = await idbGet('dirHandle');
      if (handle) {
        const perm = await handle.queryPermission({ mode: 'readwrite' });
        if (perm === 'granted') {
          await loadDirectory(handle);
        } else {
          sidebarTree.innerHTML = '';
          const btn = document.createElement('button');
          btn.className = 'btn-primary';
          btn.style.margin = '8px 4px';
          btn.textContent = 'Восстановить доступ к папке «' + handle.name + '»';
          btn.addEventListener('click', async () => {
            const p = await handle.requestPermission({ mode: 'readwrite' });
            if (p === 'granted') { await idbSet('dirHandle', handle); await loadDirectory(handle); }
          });
          sidebarTree.appendChild(btn);
        }
      }
    } catch (err) {
      console.warn('No stored directory handle', err);
    }
  })();

  // test hook used for automated verification (loads a map straight from a URL, bypassing
  // the native directory/file picker which cannot be driven by browser automation)
  window.__mindViewerLoadFromUrl = async function (url, title, crumb) {
    const res = await fetch(url);
    const blob = await res.blob();
    currentFileNode = { type: 'file', name: title + '.mind', path: [] };
    await loadMapFromBlob(blob, title, crumb);
  };
  window.__mindViewerNewMap = function (title) {
    currentImages = {}; currentImageSizes = {}; currentZip = null;
    currentFileNode = { type: 'file', name: title + '.mind', path: [] };
    currentMap = blankMap(title);
    collapsed = new Set(); undoStack = []; redoStack = [];
    selectedId = null; editingId = null; dirty = false;
    renderMapUI(title, 'Тест');
    setSelected(currentMap.root.id);
  };
  // lets the tests stand in for the File System Access API, which no automation
  // can drive because its pickers are native dialogs
  window.__mindViewerMockStorage = function (rootHandle, fileHandle, path, name) {
    rootDirHandle = rootHandle;
    currentFileNode = { type: 'file', name, handle: fileHandle, dirHandle: rootHandle, path: path || [] };
    backedUp.clear();
  };
  window.__mindViewerRoundTrip = async function () {
    const blob = await buildMindBlob();
    const zip = await JSZip.loadAsync(blob);
    const json = await zip.file('map.json').async('string');
    const parsed = JSON.parse(json);
    return {
      size: blob.size,
      entries: Object.keys(zip.files),
      title: parsed.root.title,
      kids: (parsed.root.children || []).length,
      leakedInternals: json.indexOf('"_parent"') >= 0 || json.indexOf('"_el"') >= 0,
    };
  };
  window.__mindViewerSetTheme = setTheme;
  window.__mindViewerState = function () {
    return {
      title: currentMap && currentMap.root.title,
      nodes: currentMap ? collectVisible(currentMap.root).length : 0,
      selectedId, editingId, dirty,
      undo: undoStack.length, redo: redoStack.length,
      json: currentMap ? serializeMap() : null,
    };
  };
})();
