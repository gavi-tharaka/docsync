(function () {
  var HOST_ID = "docsync-bookmarklet-host";
  var existing = document.getElementById(HOST_ID);
  if (existing) {
    existing.style.display = existing.style.display === "none" ? "block" : "none";
    return;
  }

  /* ---- 1. Minimal Pure-JS QR Generator (Byte Mode, ECC M, V1-V4) ---- */
  var SimpleQR = (function () {
    var EXP = new Uint8Array(512), LOG = new Uint8Array(256), x = 1;
    for (var i = 0; i < 255; i++) { EXP[i] = x; LOG[x] = i; x <<= 1; if (x & 256) x ^= 285; }
    for (var i2 = 255; i2 < 512; i2++) EXP[i2] = EXP[i2 - 255];
    function gfMul(a, b) { return a === 0 || b === 0 ? 0 : EXP[LOG[a] + LOG[b]]; }
    function polyMul(p, q) {
      var res = new Uint8Array(p.length + q.length - 1);
      for (var a = 0; a < p.length; a++) for (var b = 0; b < q.length; b++) res[a + b] ^= gfMul(p[a], q[b]);
      return res;
    }
    function rsGen(deg) {
      var g = new Uint8Array([1]);
      for (var k = 0; k < deg; k++) g = polyMul(g, new Uint8Array([1, EXP[k]]));
      return g;
    }
    function rsEnc(data, ec) {
      var gen = rsGen(ec), msg = new Uint8Array(data.length + ec);
      msg.set(data);
      for (var a = 0; a < data.length; a++) {
        var f = msg[a];
        if (f !== 0) for (var b = 0; b < gen.length; b++) msg[a + b] ^= gfMul(gen[b], f);
      }
      return msg.slice(data.length);
    }
    var VER = [
      null,
      { s: 21, t: 26, e: 10, b: 1, d: 14, a: [] },
      { s: 25, t: 44, e: 16, b: 1, d: 26, a: [6, 18] },
      { s: 29, t: 70, e: 26, b: 1, d: 42, a: [6, 22] },
      { s: 33, t: 100, e: 18, b: 2, d: 62, a: [6, 26] }
    ];
    var FMT = [21522, 20773, 24188, 23371, 17913, 16590, 20375, 19104];
    function encodeBytes(text) {
      var bytes = new TextEncoder().encode(text), v = 1;
      while (v <= 4 && bytes.length > VER[v].d) v++;
      var sp = VER[v], tdc = sp.t - sp.e * sp.b, bits = [];
      function pb(val, len) { for (var k = len - 1; k >= 0; k--) bits.push((val >> k) & 1); }
      pb(4, 4); pb(bytes.length, 8);
      for (var bi = 0; bi < bytes.length; bi++) pb(bytes[bi], 8);
      var mb = tdc * 8;
      for (var z = 0; z < 4 && bits.length < mb; z++) bits.push(0);
      while (bits.length % 8 !== 0) bits.push(0);
      var db = [];
      for (var p = 0; p < bits.length; p += 8) {
        var val = 0;
        for (var j = 0; j < 8; j++) val = (val << 1) | bits[p + j];
        db.push(val);
      }
      var pads = [236, 17], pi = 0;
      while (db.length < tdc) db.push(pads[pi++ % 2]);
      var bdl = tdc / sp.b, dbs = [], ebs = [];
      for (var b = 0; b < sp.b; b++) {
        var sl = new Uint8Array(db.slice(b * bdl, (b + 1) * bdl));
        dbs.push(sl); ebs.push(rsEnc(sl, sp.e));
      }
      var cw = [];
      for (var r = 0; r < bdl; r++) for (var b2 = 0; b2 < sp.b; b2++) cw.push(dbs[b2][r]);
      for (var r2 = 0; r2 < sp.e; r2++) for (var b3 = 0; b3 < sp.b; b3++) cw.push(ebs[b3][r2]);
      var sz = sp.s, mat = [], fn = [];
      for (var rr = 0; rr < sz; rr++) { mat.push(new Int8Array(sz).fill(-1)); fn.push(new Uint8Array(sz)); }
      function sm(r0, c0, val0, f0) {
        if (r0 < 0 || c0 < 0 || r0 >= sz || c0 >= sz) return;
        mat[r0][c0] = val0 ? 1 : 0; if (f0) fn[r0][c0] = 1;
      }
      function df(r0, c0) {
        for (var dr = -1; dr <= 7; dr++) for (var dc = -1; dc <= 7; dc++) {
          var r1 = r0 + dr, c1 = c0 + dc;
          if (r1 < 0 || c1 < 0 || r1 >= sz || c1 >= sz) continue;
          var io = dr >= 0 && dr <= 6 && dc >= 0 && dc <= 6;
          var ob = dr === 0 || dr === 6 || dc === 0 || dc === 6;
          var ii = dr >= 2 && dr <= 4 && dc >= 2 && dc <= 4;
          sm(r1, c1, io && (ob || ii), true);
        }
      }
      df(0, 0); df(0, sz - 7); df(sz - 7, 0);
      for (var ai = 0; ai < sp.a.length; ai++) for (var aj = 0; aj < sp.a.length; aj++) {
        var ar = sp.a[ai], ac = sp.a[aj];
        if ((ar === 6 && ac === 6) || (ar === 6 && ac === sz - 7) || (ar === sz - 7 && ac === 6)) continue;
        for (var dr2 = -2; dr2 <= 2; dr2++) for (var dc2 = -2; dc2 <= 2; dc2++)
          sm(ar + dr2, ac + dc2, Math.max(Math.abs(dr2), Math.abs(dc2)) !== 1, true);
      }
      for (var t = 8; t < sz - 8; t++) { sm(6, t, t % 2 === 0, true); sm(t, 6, t % 2 === 0, true); }
      sm(sz - 8, 8, 1, true);
      for (var k2 = 0; k2 <= 8; k2++) if (k2 !== 6) { fn[8][k2] = 1; fn[k2][8] = 1; }
      for (var k3 = sz - 8; k3 < sz; k3++) { fn[8][k3] = 1; fn[k3][8] = 1; }
      var ab = [];
      for (var ci = 0; ci < cw.length; ci++) for (var bt = 7; bt >= 0; bt--) ab.push((cw[ci] >> bt) & 1);
      var bidx = 0, up = true;
      for (var col = sz - 1; col >= 1; col -= 2) {
        if (col === 6) col--;
        for (var s2 = 0; s2 < sz; s2++) {
          var row = up ? sz - 1 - s2 : s2;
          for (var co = 0; co < 2; co++) {
            var cc = col - co;
            if (!fn[row][cc]) mat[row][cc] = bidx < ab.length ? ab[bidx++] : 0;
          }
        }
        up = !up;
      }
      for (var rm = 0; rm < sz; rm++) for (var cm = 0; cm < sz; cm++) if (!fn[rm][cm] && (rm + cm) % 2 === 0) mat[rm][cm] ^= 1;
      var f = FMT[0];
      for (var fi = 0; fi < 6; fi++) sm(fi, 8, (f >> fi) & 1, true);
      sm(7, 8, (f >> 6) & 1, true); sm(8, 8, (f >> 7) & 1, true); sm(8, 7, (f >> 8) & 1, true);
      for (var fi2 = 9; fi2 < 15; fi2++) sm(8, 14 - fi2, (f >> fi2) & 1, true);
      for (var fi3 = 0; fi3 < 8; fi3++) sm(8, sz - 1 - fi3, (f >> fi3) & 1, true);
      for (var fi4 = 8; fi4 < 15; fi4++) sm(sz - 15 + fi4, 8, (f >> fi4) & 1, true);
      return { size: sz, matrix: mat };
    }
    function renderToCanvas(canvas, text, px) {
      var res = encodeBytes(text), q = 4, tot = res.size + q * 2, sc = Math.floor((px || 180) / tot) || 4, dim = tot * sc;
      canvas.width = dim; canvas.height = dim;
      var ctx = canvas.getContext("2d");
      ctx.fillStyle = "#FFFFFF"; ctx.fillRect(0, 0, dim, dim);
      ctx.fillStyle = "#0F172A";
      for (var r = 0; r < res.size; r++) for (var c = 0; c < res.size; c++)
        if (res.matrix[r][c] === 1) ctx.fillRect((c + q) * sc, (r + q) * sc, sc, sc);
    }
    return { encodeBytes: encodeBytes, renderToCanvas: renderToCanvas };
  })();

  /* ---- 2. DOM Auto-Uploader (v2.0 Update + Add New) ---- */
  var sleep = function (ms) { return new Promise(function (r) { setTimeout(r, ms); }); };
  var norm = function (s) { return (s || "").replace(/\s+/g, " ").trim().toLowerCase(); };

  function b64ToFile(b64, name, mime) {
    var clean = b64.indexOf(",") >= 0 ? b64.split(",")[1] : b64;
    var bin = atob(clean), arr = new Uint8Array(bin.length);
    for (var i = 0; i < bin.length; i++) arr[i] = bin.charCodeAt(i);
    return new File([arr], name, { type: mime || "image/jpeg" });
  }

  function findPanel(idx) {
    return document.getElementById("attachmentPanel_" + idx) ||
      document.querySelector('[id^="attachmentPanel_"][data-index="' + idx + '"]');
  }

  function findAddBtn(panel) {
    return panel.querySelector('.taskbar-button-panel a[data-original-title="Add"]') ||
      panel.querySelector('.taskbar-button-panel a[title="Add"]') ||
      panel.querySelector('a[data-original-title="Add"]') ||
      panel.querySelector('a[title="Add"]');
  }

  function waitFor(fn, ms) {
    return new Promise(function (res, rej) {
      var st = Date.now(), f = fn();
      if (f) return res(f);
      var obs = new MutationObserver(function () {
        var r = fn();
        if (r) { clean(); res(r); }
      });
      obs.observe(document.body, { childList: true, subtree: true, attributes: true });
      var tm = setInterval(function () {
        var r = fn();
        if (r) { clean(); res(r); }
        else if (Date.now() - st > (ms || 10000)) { clean(); rej(new Error("Timed out waiting for page element.")); }
      }, 120);
      function clean() { obs.disconnect(); clearInterval(tm); }
    });
  }

  async function selectDropdowns(catCode, subCode) {
    var catSel = document.querySelector('#dialog #attachmentUploadForm select[name="category"]');
    var subSel = document.querySelector('#dialog #attachmentUploadForm select[name="subCategory"]');
    if (!catSel || !subSel) return;
    catSel.value = catCode;
    catSel.dispatchEvent(new Event("change", { bubbles: true }));
    await sleep(200);
    var opt = subSel.querySelector('option[data-category="' + catCode + '"][value="' + subCode + '"]') ||
      subSel.querySelector('option[value="' + subCode + '"]');
    if (!opt) throw new Error("Option not found: " + catCode + " / " + subCode);
    opt.disabled = false;
    opt.style.display = "block";
    opt.selected = true;
    subSel.value = subCode;
    subSel.dispatchEvent(new Event("change", { bubbles: true }));
    await sleep(150);
  }

  async function injectModal(doc, autoSub, isAdd) {
    var inp = await waitFor(function () { return document.querySelector("#dialog #attachmentUploadForm input#attachment"); }, 10000);
    if (isAdd || document.querySelector('#dialog #attachmentUploadForm select[name="category"]')) {
      if (doc.categoryCode && doc.subCategoryCode) await selectDropdowns(doc.categoryCode, doc.subCategoryCode);
    }
    var dt = new DataTransfer();
    dt.items.add(b64ToFile(doc.base64Data, doc.filename, doc.mimeType));
    inp.files = dt.files;
    inp.dispatchEvent(new Event("change", { bubbles: true }));
    var btn = await waitFor(function () {
      var u = document.querySelector("#dialog button#updateAttachment");
      var a = document.querySelector("#dialog button#addAttachment");
      var list = (isAdd ? [a, u] : [u, a]).filter(Boolean);
      for (var i = 0; i < list.length; i++) {
        var s = window.getComputedStyle(list[i]);
        if (s.display !== "none" && s.visibility !== "hidden" && !list[i].classList.contains("hidden") && !list[i].disabled) return list[i];
      }
      return null;
    }, 7000);
    if (!autoSub) return { ok: true, paused: true };
    await sleep(200);
    btn.click();
    await waitFor(function () {
      var form = document.querySelector("#dialog #attachmentUploadForm"), dlg = document.getElementById("dialog");
      if (!form || !dlg) return true;
      var s = window.getComputedStyle(dlg);
      return s.display === "none" || !dlg.classList.contains("in");
    }, 18000);
    await sleep(550);
    return { ok: true };
  }

  async function uploadDoc(doc, autoSub) {
    var panel = findPanel(doc.applicantIndex);
    if (!panel) throw new Error("Panel " + doc.applicantIndex + " not found.");
    var oldForm = document.querySelector("#dialog #attachmentUploadForm");
    if (oldForm) {
      var cb = document.querySelector('#dialog button[data-dismiss="modal"], #dialog .close');
      if (cb) cb.click();
      await sleep(450);
    }
    var editBtn = null;
    if (doc.mode !== "add_new") {
      var tgt = norm(doc.subCategoryLabel || doc.subCategory);
      var rows = Array.prototype.slice.call(panel.querySelectorAll("table tbody tr"));
      var m = rows.filter(function (tr) {
        var td = tr.querySelector('td[data-id="subCategory"]');
        return td && norm(td.textContent) === tgt;
      });
      if (m.length) {
        var emp = m.find(function (tr) {
          var f = tr.querySelector('td[id="filename"], td[data-id="filename"]');
          return !f || !f.textContent.trim();
        });
        editBtn = (emp || m[0]).querySelector("a.editAttachment");
      }
    }
    if (editBtn) {
      editBtn.scrollIntoView({ behavior: "instant", block: "center" });
      editBtn.click();
      await sleep(300);
      return await injectModal(doc, autoSub, false);
    }
    var addBtn = findAddBtn(panel);
    if (!addBtn) throw new Error("Add button not found in Panel " + doc.applicantIndex);
    addBtn.scrollIntoView({ behavior: "instant", block: "center" });
    addBtn.click();
    await sleep(350);
    await waitFor(function () { return document.querySelector('#dialog #attachmentUploadForm select[name="category"]'); }, 10000);
    return await injectModal(doc, autoSub, true);
  }

  /* ---- 3. Shadow DOM Floating Drawer UI ---- */
  var host = document.createElement("div");
  host.id = HOST_ID;
  host.style.cssText = "position:fixed;top:12px;right:12px;z-index:2147483647;font-family:sans-serif;";
  document.body.appendChild(host);
  var shadow = host.attachShadow({ mode: "open" });

  shadow.innerHTML =
    '<style>' +
    '*{box-sizing:border-box;margin:0;padding:0;font-family:-apple-system,BlinkMacSystemFont,"Segoe UI",Roboto,sans-serif;}' +
    '.box{width:340px;max-height:92vh;overflow-y:auto;background:#0b0e1a;color:#f1f5f9;border:1px solid #2a3154;border-radius:14px;padding:13px;box-shadow:0 16px 40px rgba(0,0,0,0.65);font-size:12.5px;}' +
    '.hdr{display:flex;align-items:center;justify-content:space-between;margin-bottom:10px;}' +
    '.ttl{display:flex;align-items:center;gap:7px;font-weight:700;font-size:14px;}' +
    '.dot{width:9px;height:9px;border-radius:50%;background:linear-gradient(135deg,#7c3aed,#6366f1);}' +
    '.bdg{font-size:10.5px;font-weight:600;padding:2px 8px;border-radius:99px;background:#1c223d;color:#a5b4fc;border:1px solid #2a3154;}' +
    '.bdg.ok{background:rgba(16,185,129,.18);color:#34d399;border-color:rgba(16,185,129,.4);}' +
    '.bdg.err{background:rgba(239,68,68,.18);color:#f87171;border-color:rgba(239,68,68,.4);}' +
    '.xbtn{background:transparent;border:none;color:#94a3b8;font-size:18px;cursor:pointer;padding:0 4px;}' +
    '.card{background:#14182b;border:1px solid #2a3154;border-radius:11px;padding:11px;margin-bottom:10px;}' +
    '.qrw{display:flex;flex-direction:column;align-items:center;gap:8px;}' +
    '.qrb{background:#fff;padding:6px;border-radius:9px;display:inline-flex;}' +
    '.code{font-family:monospace;font-size:19px;font-weight:800;letter-spacing:4px;color:#c4b5fd;}' +
    '.row{display:flex;gap:6px;align-items:center;justify-content:space-between;}' +
    '.btn{border:1px solid #2a3154;border-radius:8px;padding:7px 10px;font-size:12px;font-weight:600;cursor:pointer;color:#fff;background:#1c223d;}' +
    '.btn:disabled{opacity:.45;cursor:not-allowed;}' +
    '.btnp{background:linear-gradient(135deg,#7c3aed,#6366f1);border:none;width:100%;}' +
    '.btnd{background:rgba(239,68,68,.15);color:#fca5a5;border-color:rgba(239,68,68,.35);}' +
    '.btns{padding:4px 8px;font-size:11px;}' +
    '.tgl{display:flex;align-items:center;justify-content:space-between;background:#1c223d;padding:7px 9px;border-radius:8px;margin-bottom:8px;font-size:11.5px;}' +
    '.gt{font-size:11px;font-weight:700;text-transform:uppercase;color:#a5b4fc;margin:9px 0 5px;}' +
    '.item{display:flex;align-items:center;gap:8px;background:#1c223d;border:1px solid #2a3154;border-radius:9px;padding:7px;margin-bottom:6px;}' +
    '.th{width:40px;height:40px;border-radius:5px;object-fit:cover;background:#000;flex-shrink:0;}' +
    '.mt{flex:1;min-width:0;}' +
    '.sb{font-weight:600;font-size:12px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis;}' +
    '.st{font-size:10.5px;font-weight:600;margin-top:2px;color:#94a3b8;}' +
    '.st.done{color:#10b981;}.st.err{color:#ef4444;}.st.up{color:#818cf8;}.st.ps{color:#f59e0b;}' +
    '.ac{display:flex;flex-direction:column;gap:4px;}' +
    '.emp{text-align:center;color:#94a3b8;padding:14px 6px;font-size:11.5px;}' +
    '</style>' +
    '<div class="box">' +
      '<div class="hdr"><div class="ttl"><span class="dot"></span>DocSync Lite</div><div class="row"><span id="bdg" class="bdg">Loading...</span><button id="cls" class="xbtn">&times;</button></div></div>' +
      '<div id="qrc" class="card"><div class="qrw"><div class="qrb"><canvas id="cv"></canvas></div><div id="cd" class="code">------</div>' +
      '<div class="row" style="width:100%"><button id="nc" class="btn btns" style="flex:1">New Code</button><button id="cp" class="btn btns" style="flex:1">Check Page</button></div></div></div>' +
      '<div id="pi" class="card" style="display:none;font-size:11px;color:#cbd5e1;"></div>' +
      '<div class="card">' +
        '<div class="tgl"><span>Auto-Click Update / Add</span><input id="as" type="checkbox" checked style="width:16px;height:16px;accent-color:#7c3aed;"/></div>' +
        '<button id="ua" class="btn btnp" disabled>Auto-Upload All (0)</button>' +
        '<div class="row" style="margin-top:7px"><button id="cl" class="btn btns btnd" style="flex:1" disabled>Clear RAM</button><button id="tq" class="btn btns" style="flex:1">Hide QR</button></div>' +
      '</div>' +
      '<div id="q"><div class="emp">Scan QR from DocSync Phone App to send photos directly here.</div></div>' +
    '</div>';

  var $s = function (id) { return shadow.getElementById(id); };
  var docs = [], peer = null, busy = false, ROOM_PREFIX = "docsync-p2p-";

  function setBdg(t, c) { $s("bdg").textContent = t; $s("bdg").className = "bdg " + (c || ""); }
  function genCode() {
    var ch = "ABCDEFGHJKLMNPQRSTUVWXYZ23456789", o = "";
    for (var i = 0; i < 6; i++) o += ch[Math.floor(Math.random() * ch.length)];
    return o;
  }

  function renderQ() {
    var pend = docs.filter(function (d) { return d.status !== "done"; }).length;
    $s("ua").disabled = busy || !pend;
    $s("ua").textContent = busy ? "Uploading..." : "Auto-Upload All (" + pend + ")";
    $s("cl").disabled = busy || !docs.length;
    var q = $s("q");
    if (!docs.length) { q.innerHTML = '<div class="emp">Scan QR from DocSync Phone App to send photos directly here.</div>'; return; }
    var grp = {};
    docs.forEach(function (d) { if (!grp[d.applicantIndex]) grp[d.applicantIndex] = []; grp[d.applicantIndex].push(d); });
    q.innerHTML = "";
    Object.keys(grp).sort(function (a, b) { return Number(a) - Number(b); }).forEach(function (k) {
      var h = document.createElement("div"); h.className = "gt"; h.textContent = "Applicant " + k; q.appendChild(h);
      grp[k].forEach(function (doc) {
        var it = document.createElement("div"); it.className = "item";
        var im = document.createElement("img"); im.className = "th"; im.src = doc.base64Data;
        var mt = document.createElement("div"); mt.className = "mt";
        var sb = document.createElement("div"); sb.className = "sb"; sb.textContent = doc.displayLabel + (doc.mode === "add_new" ? " (+Add)" : "");
        var st = document.createElement("div"); st.className = "st " + (doc.status === "done" ? "done" : doc.status === "error" ? "err" : doc.status === "uploading" ? "up" : doc.status === "paused" ? "ps" : "");
        st.textContent = doc.status === "done" ? "Uploaded ✓" : doc.status === "uploading" ? "Uploading..." : doc.status === "paused" ? "Injected (Review)" : doc.status === "error" ? (doc.err || "Failed") : "Ready • " + doc.sizeKB + " KB";
        mt.append(sb, st);
        var ac = document.createElement("div"); ac.className = "ac";
        var b1 = document.createElement("button"); b1.className = "btn btns"; b1.textContent = doc.status === "done" ? "Retry" : "Upload"; b1.disabled = busy;
        b1.onclick = function () { runOne(doc, false); };
        var b2 = document.createElement("button"); b2.className = "btn btns"; b2.textContent = "Modal"; b2.disabled = busy;
        b2.onclick = function () { runOne(doc, true); };
        ac.append(b1, b2);
        it.append(im, mt, ac);
        q.appendChild(it);
      });
    });
  }

  async function runOne(doc, openModalOnly) {
    busy = true; doc.status = "uploading"; doc.err = ""; renderQ();
    try {
      var r = openModalOnly ? await injectModal(doc, $s("as").checked, false) : await uploadDoc(doc, $s("as").checked);
      doc.status = r.paused ? "paused" : "done";
    } catch (e) { doc.status = "error"; doc.err = e.message; }
    busy = false; renderQ();
  }

  $s("ua").onclick = async function () {
    var pend = docs.filter(function (d) { return d.status !== "done"; });
    if (!pend.length) return;
    busy = true; renderQ();
    for (var i = 0; i < pend.length; i++) {
      var doc = pend[i];
      doc.status = "uploading"; doc.err = ""; renderQ();
      try {
        var r = await uploadDoc(doc, $s("as").checked);
        doc.status = r.paused ? "paused" : "done";
        if (r.paused) break;
      } catch (e) { doc.status = "error"; doc.err = e.message; }
      renderQ();
    }
    busy = false; renderQ();
  };

  $s("cls").onclick = function () { host.style.display = "none"; };
  $s("cl").onclick = function () { docs = []; renderQ(); };
  $s("tq").onclick = function () {
    var h = $s("qrc").style.display === "none";
    $s("qrc").style.display = h ? "block" : "none";
    $s("tq").textContent = h ? "Hide QR" : "Show QR";
  };
  $s("cp").onclick = function () {
    var panels = Array.prototype.slice.call(document.querySelectorAll('[id^="attachmentPanel_"]'));
    var pi = $s("pi"); pi.style.display = "block";
    var out = panels.map(function (p) {
      var idx = Number(p.getAttribute("data-index") || p.id.replace("attachmentPanel_", ""));
      if (!idx) return "";
      var rows = Array.prototype.slice.call(p.querySelectorAll('table tbody tr td[data-id="subCategory"]')).map(function (t) { return t.textContent.trim(); });
      return "<strong>Applicant " + idx + "</strong> (Add: " + (findAddBtn(p) ? "OK" : "No") + "): " + rows.join(", ");
    }).filter(Boolean);
    pi.innerHTML = out.length ? out.join("<br/>") : "No applicant panels found on this page.";
  };

  function startPeer() {
    if (peer) { try { peer.destroy(); } catch (e) {} }
    var code = genCode();
    $s("cd").textContent = code;
    SimpleQR.renderToCanvas($s("cv"), "DOCSYNC:" + code, 175);
    setBdg("Connecting...");
    peer = new window.Peer(ROOM_PREFIX + code, { debug: 1 });
    peer.on("open", function () { setBdg("Ready • Scan QR"); });
    peer.on("connection", function (conn) {
      setBdg("Connected", "ok");
      conn.on("data", function (p) {
        if (!p || !p.type) return;
        if (p.type === "DOC_ITEM") {
          var item = {
            slotId: p.slotId || p.id, id: p.id, applicantIndex: Number(p.applicantIndex || 1),
            categoryCode: p.categoryCode || "APPLICATION", subCategoryCode: p.subCategoryCode || "",
            subCategoryLabel: p.subCategoryLabel || p.subCategory || "Document",
            displayLabel: p.displayLabel || p.subCategoryLabel || "Document",
            mode: p.mode || "add_new", filename: p.filename || "doc.jpg", mimeType: p.mimeType || "image/jpeg",
            sizeKB: p.sizeKB || 0, base64Data: p.base64Data, status: "pending", err: ""
          };
          var ix = docs.findIndex(function (d) { return d.slotId === item.slotId; });
          if (ix >= 0) docs[ix] = item; else docs.push(item);
          renderQ();
          try { conn.send({ type: "ACK", id: item.id }); } catch (e) {}
        } else if (p.type === "BATCH_DONE") {
          setBdg("Received " + docs.length, "ok");
          $s("qrc").style.display = "none";
          $s("tq").textContent = "Show QR";
        }
      });
    });
    peer.on("error", function () { setBdg("Peer Error", "err"); });
  }

  $s("nc").onclick = startPeer;

  if (window.Peer) {
    startPeer();
  } else {
    var sc = document.createElement("script");
    sc.src = "https://unpkg.com/peerjs@1.5.4/dist/peerjs.min.js";
    sc.onload = startPeer;
    sc.onerror = function () { setBdg("PeerJS Blocked", "err"); };
    document.head.appendChild(sc);
  }
})();