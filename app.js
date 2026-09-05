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

  function decodeTitle(title) {
    return (title || '').replace(/\r\n?/g, '\n').trim();
  }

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
  const openFolderBtn = $('openFolderBtn');
  const openFolderBtn2 = $('openFolderBtn2');
  const folderApiWarning = $('folderApiWarning');
  const emptyState = $('emptyState');
  const topbar = $('topbar');
  const mapTitleEl = $('mapTitle');
  const folderCrumbEl = $('folderCrumb');
  const viewport = $('viewport');
  const canvasLayer = $('canvasLayer');
  const svg = $('connectorsSvg');
  const nodesLayer = $('nodesLayer');
  const zoomLevelEl = $('zoomLevel');
  const dropOverlay = $('dropOverlay');
  const lightbox = $('lightbox');
  const lightboxImg = $('lightboxImg');

  // ---------------------------------------------------------------------
  // state
  // ---------------------------------------------------------------------
  let fileTree = null;           // {type:'folder'|'file', name, children|handle|file}
  let currentMap = null;         // parsed map.json data of the open map
  let currentImages = null;      // id -> object URL
  let currentImageSizes = {};    // id -> {w, h} of the decoded picture
  let collapsed = new Set();     // node ids collapsed by the user
  let layoutById = new Map();    // id -> {cx, cy, w, h, dir} computed by the layout pass
  let mapBounds = null;          // {minX, maxX, minY, maxY} of the laid out map
  let scale = 1, panX = 0, panY = 0;
  let activeFileEl = null;
  let viewToken = 0;             // guards a deferred reset against later view commands

  // layout metrics (in map units — the canvas layer is scaled as a whole)
  const H_GAP = 64;              // horizontal space between a node and its children
  const V_GAP = 14;              // vertical space between sibling subtrees
  const ROOT_GAP = 78;           // horizontal space between the root and its children
  const MIN_SCALE = 0.05, MAX_SCALE = 3;

  // ===========================================================================================
  // Folder scanning
  // ===========================================================================================
  async function scanDirectoryHandle(dirHandle, name) {
    const node = { type: 'folder', name, children: [] };
    for await (const [childName, handle] of dirHandle.entries()) {
      if (handle.kind === 'directory') {
        const sub = await scanDirectoryHandle(handle, childName);
        if (sub.children.length) node.children.push(sub);
      } else if (childName.toLowerCase().endsWith('.mind')) {
        node.children.push({ type: 'file', name: childName, handle });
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
  const folderIconSvg = '<svg width="14" height="14" viewBox="0 0 24 24" fill="none"><path d="M3 7a2 2 0 0 1 2-2h4l2 2h8a2 2 0 0 1 2 2v8a2 2 0 0 1-2 2H5a2 2 0 0 1-2-2V7Z" stroke="currentColor" stroke-width="1.8" stroke-linejoin="round"/></svg>';
  const fileIconSvg = '<svg width="13" height="13" viewBox="0 0 24 24" fill="none"><circle cx="12" cy="12" r="9" stroke="currentColor" stroke-width="1.6"/><path d="M8 12h8M12 8v8" stroke="currentColor" stroke-width="1.6" stroke-linecap="round"/></svg>';
  const chevSvg = '<svg class="chev" width="10" height="10" viewBox="0 0 24 24" fill="none"><path d="M6 9l6 6 6-6" stroke="currentColor" stroke-width="2.4" stroke-linecap="round" stroke-linejoin="round"/></svg>';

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
    setActiveFile(el || null);
    try {
      const file = fileNode.handle ? await fileNode.handle.getFile() : fileNode.file;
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

    currentMap = data;
    collapsed = new Set();
    renderMapUI(title, crumb);
  }

  // ===========================================================================================
  // Map rendering
  // ===========================================================================================
  function renderMapUI(title, crumb) {
    emptyState.style.display = 'none';
    topbar.hidden = false;
    mapTitleEl.textContent = title;
    folderCrumbEl.textContent = crumb || 'Мои карты';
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
    const bg = hex(st.backgroundColor, null);
    return {
      color: hex(st.color, hex(themeTextColor, '3D474D')),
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

  // links every node back to its parent, which the layout and the connectors
  // need, and makes sure every node has an id to key the layout maps by
  function buildIndex(root) {
    let auto = 0;
    (function walk(node, parent) {
      node._parent = parent;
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
    el.style.color = st.color;
    el.style.background = st.background;
    el.style.borderColor = st.borderColor;
    el.style.fontWeight = st.bold ? '700' : '400';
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

    const title = decodeTitle(node.title);
    if (title) {
      const txt = document.createElement('span');
      txt.className = 'node-text';
      txt.textContent = title;
      body.appendChild(txt);
    } else if (!localSrc && !iconSrc) {
      body.appendChild(document.createTextNode('—'));
    }

    if (node.link && node.link.url) {
      const a = document.createElement('a');
      a.className = 'node-link';
      a.href = node.link.url;
      a.target = '_blank';
      a.rel = 'noopener noreferrer';
      a.textContent = '↗';
      a.title = node.link.url;
      a.addEventListener('click', (e) => e.stopPropagation());
      body.appendChild(a);
    }
    if (node.note) {
      el.title = typeof node.note === 'string' ? node.note : (node.note.text || '');
    }

    el.appendChild(body);

    const kidCount = (node.children || []).length;
    if (kidCount) {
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
    layoutById = new Map();

    // 1. build every node and measure it in one layout pass
    const boxes = new Map();
    visible.forEach((node) => {
      const el = buildNodeEl(node, !node._parent);
      el.style.visibility = 'hidden';
      nodesLayer.appendChild(el);
      boxes.set(node.id, { node, el, w: 0, h: 0 });
    });
    boxes.forEach((b) => { b.w = b.el.offsetWidth; b.h = b.el.offsetHeight; });

    // 2. height of each subtree band
    const bandH = new Map();
    (function measure(node) {
      const b = boxes.get(node.id);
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

    // 3. assign positions inside those bands
    function place(node, dir, edgeX, bandTop) {
      const b = boxes.get(node.id);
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

    // 4. paint
    let minX = Infinity, maxX = -Infinity, minY = Infinity, maxY = -Infinity;
    boxes.forEach((b) => {
      const L = layoutById.get(b.node.id);
      b.el.style.left = L.cx + 'px';
      b.el.style.top = L.cy + 'px';
      if (L.dir < 0) b.el.classList.add('to-left');
      // a pill only reads well while the label stays on one line
      if (b.el._pill && b.h <= b.el._fontSize * 1.5 + 20) b.el.classList.add('pill');
      b.el.style.visibility = '';
      minX = Math.min(minX, L.cx - L.w / 2); maxX = Math.max(maxX, L.cx + L.w / 2);
      minY = Math.min(minY, L.cy - L.h / 2); maxY = Math.max(maxY, L.cy + L.h / 2);
    });
    mapBounds = { minX, maxX, minY, maxY };

    const ns = 'http://www.w3.org/2000/svg';
    const frag = document.createDocumentFragment();
    visible.forEach((node) => {
      if (!node._parent) return;
      const p = layoutById.get(node._parent.id);
      const c = layoutById.get(node.id);
      if (!p || !c) return;
      const dir = c.dir;
      const x1 = p.cx + dir * (p.w / 2), y1 = p.cy;
      const x2 = c.cx - dir * (c.w / 2), y2 = c.cy;
      const bend = Math.abs(x2 - x1) * 0.5;
      const st = styleForNode(node, false);
      const path = document.createElementNS(ns, 'path');
      path.setAttribute('d', `M ${x1} ${y1} C ${x1 + dir * bend} ${y1}, ${x2 - dir * bend} ${y2}, ${x2} ${y2}`);
      path.setAttribute('stroke', st.lineColor);
      path.setAttribute('stroke-width', st.lineWidth);
      path.setAttribute('fill', 'none');
      path.setAttribute('stroke-linecap', 'round');
      frag.appendChild(path);
    });
    svg.appendChild(frag);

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

  function openLightbox(src) {
    lightboxImg.src = src;
    lightbox.hidden = false;
  }
  $('lightboxClose').addEventListener('click', () => (lightbox.hidden = true));
  lightbox.addEventListener('click', (e) => { if (e.target === lightbox) lightbox.hidden = true; });

  // ===========================================================================================
  // Pan & zoom
  // ===========================================================================================
  function applyTransform() {
    canvasLayer.style.transform = `translate(${panX}px, ${panY}px) scale(${scale})`;
    zoomLevelEl.textContent = Math.round(scale * 100) + '%';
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

  // the rect can still be empty before the first paint — fall back to the window
  function viewportSize() {
    const r = viewport.getBoundingClientRect();
    return {
      width: Math.max(320, r.width || window.innerWidth - sidebar.offsetWidth),
      height: Math.max(240, r.height || window.innerHeight - topbar.offsetHeight),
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

  viewport.addEventListener('wheel', (e) => {
    e.preventDefault();
    const rect = viewport.getBoundingClientRect();
    const factor = e.deltaY < 0 ? 1.12 : 1 / 1.12;
    zoomAt(e.clientX - rect.left, e.clientY - rect.top, factor);
  }, { passive: false });

  let dragging = false, dragStart = null;
  viewport.addEventListener('pointerdown', (e) => {
    if (e.target.closest('.node')) return;
    viewToken++;
    dragging = true;
    dragStart = { x: e.clientX, y: e.clientY, panX, panY };
    viewport.classList.add('grabbing');
    viewport.setPointerCapture(e.pointerId);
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

  window.addEventListener('keydown', (e) => {
    if (e.key === 'Escape' && !lightbox.hidden) { lightbox.hidden = true; return; }
    const t = e.target;
    if (!currentMap || (t instanceof Element && t.closest('input, textarea'))) return;
    const vp = viewportSize();
    if (e.key === '+' || e.key === '=') zoomAt(vp.width / 2, vp.height / 2, 1.2);
    else if (e.key === '-' || e.key === '_') zoomAt(vp.width / 2, vp.height / 2, 1 / 1.2);
    else if (e.key === '0') fitToScreen();
  });

  // ===========================================================================================
  // Opening a folder
  // ===========================================================================================
  async function loadDirectory(handle) {
    fileTree = await scanDirectoryHandle(handle, handle.name);
    renderSidebar();
  }

  async function pickFolder() {
    if (!window.showDirectoryPicker) {
      alert('Ваш браузер не поддерживает выбор папки. Перетащите файлы .mind в окно.');
      return;
    }
    try {
      const handle = await window.showDirectoryPicker();
      await idbSet('dirHandle', handle);
      await loadDirectory(handle);
    } catch (err) {
      if (err.name !== 'AbortError') console.error(err);
    }
  }
  openFolderBtn.addEventListener('click', pickFolder);
  openFolderBtn2.addEventListener('click', pickFolder);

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
    try {
      const handle = await idbGet('dirHandle');
      if (handle) {
        const perm = await handle.queryPermission({ mode: 'read' });
        if (perm === 'granted') {
          await loadDirectory(handle);
        } else {
          sidebarTree.innerHTML = '';
          const btn = document.createElement('button');
          btn.className = 'btn-primary';
          btn.style.margin = '8px 4px';
          btn.textContent = 'Восстановить доступ к папке «' + handle.name + '»';
          btn.addEventListener('click', async () => {
            const p = await handle.requestPermission({ mode: 'read' });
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
    await loadMapFromBlob(blob, title, crumb);
  };
})();
