// The build cache: what a commit built, for any machine that asks. An R2 bucket is behind it.
//
//   GET or HEAD  a/SCOPE/HASH.art       one build output, named by Lake's hash of its bytes
//   GET or HEAD  r/SCOPE/.../REV.jsonl  what the build of one commit made, as Lake maps it
//
//   PUT          either                 the same, from a machine that holds the upload key
//
// `lake cache get` reads both and sends no key: the repository is public, and so is what is built from
// it. `tools/cache/put.sh` writes them. UPLOAD_KEY_SHA256 is the hash of a random key of 256 bits.

const say = (status, text) => new Response(text + "\n", { status });
const output = /^a[/]([A-Za-z0-9._-]+[/])+[0-9a-f]{16}[.]art$/;
const revision = /^r[/]([A-Za-z0-9._-]+[/])+[0-9a-f]{40}[.]jsonl$/;

const mayWrite = async (request, env) => {
  const sent = new TextEncoder().encode((request.headers.get("Authorization") ?? "").replace(/^Bearer /, ""));
  const hash = new Uint8Array(await crypto.subtle.digest("SHA-256", sent));
  return Array.from(hash, (byte) => byte.toString(16).padStart(2, "0")).join("") === env.UPLOAD_KEY_SHA256;
};

export default {
  async fetch(request, env) {
    if (!["GET", "HEAD", "PUT"].includes(request.method)) return say(405, "The build cache takes GET, HEAD and PUT.");
    const name = new URL(request.url).pathname.slice(1);
    if (!output.test(name) && !revision.test(name)) return say(404, "The build cache has no such name.");
    if (request.method === "PUT") {
      if (!(await mayWrite(request, env))) return say(403, "An upload needs the key.");
      await env.CACHE.put(name, request.body);
      return say(200, "Kept.");
    }
    const held = request.method === "HEAD" ? await env.CACHE.head(name) : await env.CACHE.get(name);
    if (!held) return say(404, "The build cache does not hold " + name + ".");
    return new Response(held.body ?? null, {
      headers: { ETag: held.httpEtag, "Content-Length": held.size, "Content-Type": "application/octet-stream" },
    });
  },
};
