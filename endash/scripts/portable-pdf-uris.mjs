// Chromium resolves relative links against the temporary HTTP origin. Decode
// PDF strings (including indirect and hex strings) before classifying the URL.
export function isLocalUri(text) {
  const value = text.trim();
  if (/^file:/i.test(value)) return true;
  if (!/^(?:[a-z][a-z0-9+.-]*:)?\/\//i.test(value)) return false;
  const host = new URL(value, 'https://example.invalid').hostname.toLowerCase().replace(/\.$/, '');
  return host === 'localhost' || host.endsWith('.localhost') ||
    host.startsWith('127.') && /^127(?:\.\d+){3}$/.test(host) ||
    host === '[::1]' || /^\[::ffff:7f[0-9a-f]{2}:/.test(host);
}

export function portableUri(text, targets) {
  if (!isLocalUri(text)) return text;
  const { pathname, search, hash } = new URL(text, 'https://example.invalid');
  // Public articles are rendered under /paper/ and /overview/ but their
  // Markdown links are relative to the public distribution root.
  const article = /^\/(paper|overview)\//.test(pathname);
  const rel = pathname.replace(/^\/(?:paper\/|overview\/)?/, '');
  const target = targets.find(t => t.urlPath === pathname ||
    t.urlPath.replace(/index\.html$/, '') === pathname ||
    rel === 'books/pdf/' + t.filename || rel === 'pdf/' + t.filename ||
    (rel === 'RESEARCH_PAPER.md' && t.id === 'research-paper') ||
    (rel === 'OVERVIEW_ARTICLE.md' && t.id === 'overview-article'));
  if (target) {
    const dest = hash && !/^#(?:page|nameddest)=/.test(hash)
      ? '#nameddest=' + hash.slice(1) : hash;
    return './' + target.filename + search + dest;
  }
  if (rel === '' || rel === 'index.html') return '../index.html' + search + hash;
  if (rel.startsWith('books/')) return '../' + rel.slice(6) + search + hash;
  if (rel.startsWith('poster/')) return '../' + rel + search + hash;
  if (article && (rel.startsWith('stdlib/') || /^[A-Z_]+\.md$/.test(rel))) {
    return '../../' + rel + search + hash;
  }
  throw new Error('Unmapped local PDF link: ' + text);
}

// Visit direct dictionaries inside arrays and streams as well as every
// indirect object. A URI action must have a readable string destination.
export function visitPdfUris(pdf, lib, transform) {
  const { PDFArray, PDFDict, PDFHexString, PDFName, PDFRef, PDFStream, PDFString } = lib;
  const key = PDFName.of('URI');
  const action = PDFName.of('S');
  const seen = new Set();
  let count = 0;
  function visit(obj) {
    if (!obj || seen.has(obj)) return;
    seen.add(obj);
    if (obj instanceof PDFDict) {
      const raw = obj.get(key);
      const value = pdf.context.lookup(raw);
      if (value instanceof PDFString || value instanceof PDFHexString) {
        const text = value.decodeText();
        const mapped = transform(text);
        count++;
        if (mapped !== text) {
          // PDF URI actions carry ASCII URI bytes, not a UTF-16 text string.
          const next = PDFHexString.of(Buffer.from(mapped, 'ascii').toString('hex'));
          if (raw instanceof PDFRef) pdf.context.assign(raw, next);
          else obj.set(key, next);
        }
      } else if (obj.lookup(action) === key) {
        throw new Error('Malformed PDF /URI action');
      }
      for (const [, child] of obj.entries()) visit(child);
    } else if (obj instanceof PDFArray) {
      for (let i = 0; i < obj.size(); i++) visit(obj.get(i));
    } else if (obj instanceof PDFStream) visit(obj.dict);
  }
  for (const [, obj] of pdf.context.enumerateIndirectObjects()) visit(obj);
  return count;
}
