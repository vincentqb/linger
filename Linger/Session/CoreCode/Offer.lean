module

public import Linger.Session.CoreSpec.Offer
public import Terminal.CoreCode.Vt
import ExactJSON.Solution.Read
import Linger.Display.CoreSpec
import Terminal.CoreCode.Ops

public section

/-! # Linger.Session.Offer — the command a resume offers

What a save of a session's checkpoint holds of the command that runs in the session, when the daemon
looks at that and what it saves then, and to which client a resume offers it, one bundle,
`Linger.Session.offer`, of the spec's `Offer.Offers`. The daemon looks off its loop (`Resume.look`),
and types nothing: it offers the bytes of a paste to one client (`Wire.Msg.offer`), which types them
at the session's prompt as it types what its person does, unless they typed something first
(`Offer.typed`), and there the line waits for Enter. -/

namespace Linger.Session.Offer

/-- A character of a word between single quotes, as sh, bash, zsh and fish all read it: a quote or
a backslash outside them, behind a backslash, and any other character itself. -/
def escape (c : Char) : List Char := if c = '\'' ∨ c = '\\' then ['\'', '\\', c, '\''] else [c]

/-- A word as those shells read it back: itself when it holds a character and each is plain
(`plain`), and else between single quotes. -/
def quote (word : List Char) : List Char :=
  if !word.isEmpty && word.all (plain word) then word else '\'' :: word.flatMap escape ++ ['\'']

/-- The line that those shells read as the words `ws` (`words_line`). -/
def line (ws : List String) : String :=
  String.ofList ([' '].intercalate (ws.map fun w => quote w.toList))

/-- The line a save holds, as `Holds` says. -/
def holds (v : Terminal.Vt.Vt) (s : Seen) : Option String :=
  if s.over && s.opens then none
  else
    match (goes s).or s.command with
    | some ws => if whole ws then some (line ws) else none
    | none =>
      (s.offered.filter fun offered => s.due || stands Terminal.ops v offered).filter typeable

/-- When the daemon next looks at what runs, of when the session's program last wrote and when the
daemon last looked: once the program has written nothing for `quietMs`, or `busyMs` after the last
look when it still writes then, and not before it writes again once the daemon looked since that. -/
def looks (wrote looked : Nat) : Option Nat :=
  if wrote + quietMs ≤ looked then none else some (min (wrote + quietMs) (looked + busyMs))

/-- Whether a look that found `ran` asks a save: when the save last asked holds anything else. -/
def saves (saved : Option Ran) (ran : Ran) : Bool := saved != some ran

/-- The words a program runs with, as the system lists them, without the empty ones that end them,
which a program that writes its title over its words leaves. -/
def listed (ws : List String) : List String := (ws.reverse.dropWhile (·.isEmpty)).reverse

/-- Claude Code, with the options its `--help` lists, as of 2.1.358. -/
def claude : Agent where
  name := "claude"
  resume := ["--resume"]
  chooses :=
    ["-c", "--continue", "-r", "--resume", "--session-id", "--fork-session", "--from-pr",
      "--teleport", "--"]
  flags :=
    ["--allow-account-switch", "--allow-dangerously-skip-permissions", "--ax-screen-reader",
      "--bare", "--brief", "--chrome", "--dangerously-skip-permissions", "--disable-slash-commands",
      "--exclude-dynamic-system-prompt-sections", "--forward-subagent-text", "--ide", "--no-chrome",
      "--restricted", "--safe-mode", "--strict-mcp-config", "--tmux", "--verbose"]
  singles :=
    ["--agent", "--agents", "--append-system-prompt", "--autocompact", "-d", "--debug",
      "--debug-file", "--effort", "--fallback-model", "--model", "-n", "--name",
      "--permission-mode", "--plugin-dir", "--plugin-url", "--prompt-suggestions",
      "--remote-control", "--remote-control-session-name-prefix", "--setting-sources", "--settings",
      "--system-prompt", "--system-prompt-snapshot", "-w", "--worktree"]

/-- Codex, with the options its `--help` lists, as of 0.180. -/
def codex : Agent where
  name := "codex"
  resume := ["resume"]
  chooses := ["--last", "--all", "--include-non-interactive", "-i", "--image", "--worktree", "--"]
  flags :=
    ["--approve-for-me", "--cloud", "--dangerously-bypass-approvals-and-sandbox",
      "--dangerously-bypass-hook-trust", "--no-alt-screen", "--no-daemon", "--oss", "--search",
      "--strict-config"]
  singles :=
    ["-a", "--add-dir", "--ask-for-approval", "-c", "-C", "--cd", "--config", "--disable",
      "--enable", "--env", "--local-provider", "-m", "--model", "-p", "--profile", "--remote",
      "--remote-auth-token-env", "-s", "--sandbox"]

/-- Kiro's command line, with the options `kiro-cli chat --help` lists, as of 3.14.0. -/
def kiro : Agent where
  name := "kiro-cli"
  resume := ["chat", "--resume-id"]
  chooses := ["-r", "--resume", "--resume-id", "--resume-picker", "--sessions", "--"]
  flags :=
    ["-a", "--classic", "--cloud", "--legacy-ui", "--no-interactive", "--require-mcp-startup",
      "--trust-all-tools", "--trust-workspace", "--tui", "-v", "--v2", "--v3", "--verbose"]
  singles :=
    ["--agent", "--agent-engine", "--effort", "--mode", "--model", "--output-format", "--repo",
      "--trust-tools", "-w", "--workspace-trust", "--wrap"]

/-- Whether a process with these words may run the agent `a`: its name is in one of them. -/
def runs (a : Agent) (ws : List String) : Bool := ws.any (·.contains a.name)

/-- Codex's own commands that answer no person. -/
def codexAlone : List String := ["exec", "e", "review"]

/-- An ID a command line can name a conversation by: none that could read as an option. -/
def identified (id : String) : Option String :=
  if
      id.toList.head?.any (·.isAlphanum) && decide (id.length ≤ 64) &&
        id.toList.all fun c => c.isAlphanum || c == '-' || c == '_' then
    some id
  else none

/-- The value under `key` in the JSON object these bytes are. -/
private def memberOf (bytes : ByteArray) (key : String) : Option ExactJSON.Value :=
  match (ExactJSON.Value.reader Linger.Display.Listing.depth).run bytes with
  | .ok (.table members) => members.toList.lookup key
  | _ => none

/-- An agent that keeps a file for each of its processes, in one directory below the home. -/
structure Keeper where
  /-- The agent. -/
  agent : Agent
  /-- The directory. -/
  dir : String
  /-- What the names of those files end with, and no other file's there. -/
  suffix : String
  /-- The process such a file is of, since when, as a text that sorts by time, and the ID of the
  conversation it is in with a person, by its name without that ending and its bytes. -/
  reads : String → ByteArray → Option (Nat × String × String)
  /-- The directory below the home that holds one for each project, with a file named for each
  conversation that has begun, when the agent keeps a process's file before that. -/
  begun : Option String := none

/-- Claude Code's files, `~/.claude/sessions/<pid>.json`, and its conversations',
`~/.claude/projects/<project>/<ID>.jsonl`, which one has from its first message on. -/
def claudeFiles : Keeper where
  agent := claude
  dir := ".claude/sessions"
  suffix := ".json"
  reads := fun name bytes => do
    let pid ← name.toNat?
    let some (.string "interactive") := memberOf bytes "kind" | none
    let some (.string id) := memberOf bytes "sessionId" | none
    return (pid, "", ← identified id)
  begun := some ".claude/projects"

/-- Kiro's files, `~/.kiro/session-leases/<ID>.lease`, each of a process that the one at the
terminal started, which may hold conversations of its subagents too, begun later. -/
def kiroFiles : Keeper where
  agent := kiro
  dir := ".kiro/session-leases"
  suffix := ".lease"
  reads := fun name bytes => do
    let some (.string "kiro-cli") := memberOf bytes "clientName" | none
    let some (.integer pid) := memberOf bytes "parentPid" | none
    let some (.string since) := memberOf bytes "acquiredAt" | none
    return (pid.toNat, since, ← identified name)

/-- The ID in the name of the file in which Codex keeps a conversation, which it holds open while it
is in it: `<...>/sessions/<year>/<month>/<day>/rollout-<19 characters of time>-<ID>.jsonl`. -/
def codexTalk (path : String) : Option String := do
  let name := String.ofList (baseName path.toList)
  guard (path.contains "/sessions/")
  let rest ← (name.dropPrefix? "rollout-").bind (·.toString.dropSuffix? ".jsonl")
  identified ((rest.toString.drop 20).toString)

/-- The most bytes of a file an agent keeps of a process that linger reads. -/
def recordCap : Nat := 65536

/-- The key of the field in which a checkpoint holds the line of the command that ran. -/
def key : String := "ran"

/-- The field a save adds to a checkpoint for the line it holds: empty for none, so that a
checkpoint a session saved always has it, and one an import wrote never does. -/
def fields (held : Option String) : List (String × String) := [(key, held.getD "")]

/-- The most bytes of a line a resume offers: more than a program's words take, and few enough that
the paste that types it is one message (`Wire.maxPayload`). -/
def lineCap : Nat := 65536

/-- The line a resume offers of a checkpoint that holds `saved`: the one its save held, or, in one
an import wrote, the command its tmux pane ran, when it can be typed. -/
def saved (saved : List (String × String)) : Option String :=
  ((saved.lookup key).or (saved.lookup "tmux.saved-command")).filter fun line =>
    typeable line && decide (line.utf8ByteSize ≤ lineCap)

/-- Whether output names the number of the mode in which a program takes pastes, as a program that
sets it or resets it does. -/
def switches : List UInt8 → Bool
  | [] => false
  | bytes@(_ :: rest) => "2004".toUTF8.toList.isPrefixOf bytes || switches rest

/-- The line still due once the program wrote `wrote` in a round, of the terminal `v` before it:
what `next` leaves of it at each state the terminal passes through, with nobody there to offer it
to, so that a command that ran at the first prompt withdraws it though the shell was at its next
prompt before the round ended. Each switch of the mode begins at an ESC, and a round that holds none
(`switches`) passes through no prompt that its end does not show. -/
def still (v : Terminal.Vt.Vt) (wrote : List UInt8) (due : Due) : Option Due :=
  if switches wrote then
    ((wrote.splitBy fun _ b => b != 0x1B).foldl
        (fun (v, due) part =>
          let v := v.feed part
          (v, due.bind fun due => (next (keyModes v.getModes) [] due).2))
        (v, some due)).2
  else some due

end Linger.Session.Offer

namespace Linger.Session

/-- What linger does with the command that runs in a session, the bundle `command_held`,
`command_known` and `command_offered` state. -/
def offer : Offer.Offers Terminal.Vt.Vt where
  holds := Offer.holds
  looks := Offer.looks
  saves := Offer.saves
  next := fun v roster due => Offer.next (keyModes v.getModes) roster due

end Linger.Session
