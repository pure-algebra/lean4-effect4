// The build cache's reader: what CI built, for any machine that asks. An R2 bucket is behind it, and
// this Worker can only read that bucket.
//
//   GET or HEAD  a/SCOPE/HASH.art       one build output, named by Lake's hash of its bytes
//   GET or HEAD  r/SCOPE/.../REV.jsonl  what the build of one commit made, as Lake maps it
//
// `lake cache get` asks for both and sends no key. The repository is public, and so is what is built
// from it. Uploads do not come through here: CI writes the bucket itself.

const say = (status, text) => new Response(text + "\n", { status });
const output = /^a[/]([A-Za-z0-9._-]+[/])+[0-9a-f]{16}[.]art$/;
const revision = /^r[/]([A-Za-z0-9._-]+[/])+[0-9a-f]{40}[.]jsonl$/;

export default {
  async fetch(request, env) {
    if (request.method !== "GET" && request.method !== "HEAD")
      return say(405, "The build cache is read here. CI writes its bucket directly.");
    const name = new URL(request.url).pathname.slice(1);
    if (!output.test(name) && !revision.test(name)) return say(404, "The build cache has no such name.");
    const held = request.method === "HEAD" ? await env.CACHE.head(name) : await env.CACHE.get(name);
    if (!held) return say(404, "The build cache does not hold " + name + ".");
    return new Response(held.body ?? null, {
      headers: { ETag: held.httpEtag, "Content-Length": held.size, "Content-Type": "application/octet-stream" },
    });
  },
};
