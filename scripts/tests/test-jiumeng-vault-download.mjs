import test from 'node:test';
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {safeFilename, verifiedChunks} from '../../scores/library/jiumeng/vault/download.mjs';

const digest = value => createHash('sha256').update(value).digest('hex');
const reader = chunks => ({async *streamChunks() { for (const chunk of chunks) yield chunk; }});
const collect = async (chunks, options) => { const output=[]; for await(const value of verifiedChunks(reader(chunks), options)) output.push(value); return Buffer.concat(output); };

test('stream preserves exact bytes and checks an independent SHA-256', async () => {
  const input=Buffer.alloc(9000001); for(let i=0;i<input.length;i++)input[i]=i%251;
  const actual=await collect([input.subarray(0,8388608),input.subarray(8388608)], {bytes:input.length,sha256:digest(input)});
  assert.deepEqual(actual,input);
});
test('truncated and extra chunks fail before successful end', async () => {
  const a=Buffer.from('original');
  await assert.rejects(collect([a.subarray(0,3)], {bytes:a.length,sha256:digest(a)}));
  await assert.rejects(collect([a,Buffer.from('extra')], {bytes:a.length,sha256:digest(a)}));
});
test('same size corruption fails the final SHA-256', async () => {
  await assert.rejects(collect([Buffer.from('changed!')], {bytes:8,sha256:digest(Buffer.from('original'))}));
});
test('a failed checksum never releases the final bytes of a Content-Length response', async () => {
  const output = [];
  const stream = verifiedChunks(reader([Buffer.from('first'), Buffer.from('wrong')]),
    {bytes:10,sha256:digest('firstvalid')});
  await assert.rejects(async () => {for await (const chunk of stream) output.push(chunk);});
  assert.equal(Buffer.concat(output).toString(), 'first');
});
test('cancellation terminates download verification', async () => {
  const controller=new AbortController(); controller.abort();
  await assert.rejects(collect([Buffer.from('x')], {bytes:1,sha256:digest('x'),signal:controller.signal}), {name:'AbortError'});
});
test('filenames cannot inject paths or response headers', () => {
  assert.equal(safeFilename('../a\r\nX: y.pdf'), '.._a__X_ y.pdf');
  assert.ok(new TextEncoder().encode(safeFilename('谱'.repeat(500))).length<=224);
  assert.equal(safeFilename(''), 'score.pdf');
});
