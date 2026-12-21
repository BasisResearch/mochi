// Mochi hooks for OpenCode: the same checks as Claude Code's and Codex's hooks,
// run by tools/agent/mochi_hook.py (docs/agent-skill.md). Installed by
// `tools/agent/install.py opencode`, which fills in HOOK.
import { spawnSync } from "node:child_process"
import { existsSync } from "node:fs"
import { join } from "node:path"

const installedHook = "@HOOK@"
const HOOK = installedHook.startsWith("@") ? process.env.MOCHI_HOOK : installedHook

function hook(mode, ev) {
  const r = spawnSync("python3", [HOOK, mode, "--plain"], {
    input: JSON.stringify(ev), encoding: "utf8", timeout: 30000,
  })
  return { code: r.status, out: (r.stdout || "").trim(), err: (r.stderr || "").trim() }
}

export const MochiPlugin = async ({ client, directory }) => {
  const reminded = new Set()
  const context = new Map()
  return {
    // no git in a Mochi workspace or store: refuse, naming the mochi command
    "tool.execute.before": async (input, output) => {
      if (input.tool !== "bash") return
      const a = output.args || {}
      const r = hook("pre", { cwd: a.workdir || directory, tool_input: { command: a.command || "" } })
      if (r.code === 2) throw new Error(r.err)
    },
    // A teammate can finish while this worker is editing or testing.
    "tool.execute.after": async (input, output) => {
      if (input.tool !== "bash" && !existsSync(join(directory, ".mochi", "agent-watch.json"))) return
      const a = input.args || {}
      const r = hook("post", {
        cwd: a.workdir || directory, tool_input: { command: a.command || "" },
        tool_response: { stdout: input.tool === "bash" ? output.output || "" : "" },
      })
      if (r.out) output.output = (output.output || "") + "\n" + r.out
    },
    // in a workspace: the skill's short session block in the system prompt
    "experimental.chat.system.transform": async (_input, output) => {
      if (!context.has(directory)) context.set(directory, hook("session", { cwd: directory }).out)
      const c = context.get(directory)
      if (c) output.system.push(c)
    },
    // the land-before-stopping reminder, once per session
    event: async ({ event }) => {
      if (event.type !== "session.idle") return
      const id = event.properties && event.properties.sessionID
      if (!id || reminded.has(id)) return
      const r = hook("stop", { cwd: directory })
      if (!r.out) return
      reminded.add(id)
      await client.session.prompt({ path: { id }, body: { parts: [{ type: "text", text: r.out }] } })
    },
  }
}
