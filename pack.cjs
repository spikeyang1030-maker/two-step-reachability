// Produce a single HTML file that can be shared and opened offline.
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const { Script } = require('node:vm');
const read = (name) => fs.readFileSync(path.join(__dirname, name), 'utf8');

let html = read('index.html');
for (const file of ['model.js', 'ui.js']) {
  const tag = `<script src="${file}"></script>`;
  assert.equal(html.split(tag).length, 2, `Expected a single script tag for ${file}`);
  const src = read(file);
  new Script(src, { filename: file });
  assert.doesNotMatch(src, /<\/script/i);
  html = html.replace(tag, () => `<script>\n${src}\n</script>`);
}
assert.doesNotMatch(html, /<script[^>]+src=/i);
const out = path.join(__dirname, 'dist');
fs.mkdirSync(out, { recursive: true });
fs.writeFileSync(
  path.join(out, 'two-step-reachability.html'),
  html + '\n<!--\n' + read('LICENSE') + '\n-->\n',
);
