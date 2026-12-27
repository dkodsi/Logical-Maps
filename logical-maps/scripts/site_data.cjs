// A built topic's data file, build/<topic>/data.json.gz: the viewer's payload with every part inline.
const fs = require('node:fs'), path = require('node:path'), zlib = require('node:zlib');
module.exports = topic => JSON.parse(zlib.gunzipSync(fs.readFileSync(path.join(__dirname, '..', 'build', topic, 'data.json.gz'))).toString('utf8'));
