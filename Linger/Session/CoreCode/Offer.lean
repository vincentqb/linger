module

public import Linger.Session.CoreSpec.Offer
public import Terminal.CoreCode.Vt
import ExactJSON.Solution.Read
import Linger.Display.CoreSpec
import Terminal.CoreCode.Ops

public section

namespace Linger.Session.Offer

def escape (c : Char) : List Char := if c = '\'' ∨ c = '\\' then ['\'', '\\', c, '\''] else [c]

def quote (word : List Char) : List Char :=
  if !word.isEmpty && word.all (plain word) then word else '\'' :: word.flatMap escape ++ ['\'']

def line (ws : List String) : String :=
  String.ofList ([' '].intercalate (ws.map fun w => quote w.toList))

def holds (v : Terminal.Vt.Vt) (s : Seen) : Option String :=
  if s.over && s.opens then none
  else
    match (goes s).or s.command with
    | some ws => if whole ws then some (line ws) else none
    | none =>
      (s.offered.filter fun offered => s.due || stands Terminal.ops v offered).filter typeable

def looks (wrote looked : Nat) : Option Nat :=
  if wrote + quietMs ≤ looked then none else some (min (wrote + quietMs) (looked + busyMs))

def saves (saved : Option Ran) (ran : Ran) : Bool := saved != some ran

def listed (ws : List String) : List String := (ws.reverse.dropWhile (·.isEmpty)).reverse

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

def runs (a : Agent) (ws : List String) : Bool := ws.any (·.contains a.name)

def codexAlone : List String := ["exec", "e", "review"]

def identified (id : String) : Option String :=
  if
      id.toList.head?.any (·.isAlphanum) && decide (id.length ≤ 64) &&
        id.toList.all fun c => c.isAlphanum || c == '-' || c == '_' then
    some id
  else none

private def memberOf (bytes : ByteArray) (key : String) : Option ExactJSON.Value :=
  match (ExactJSON.Value.reader Linger.Display.Listing.depth).run bytes with
  | .ok (.table members) => members.toList.lookup key
  | _ => none

structure Keeper where
  agent : Agent
  dir : String
  suffix : String
  reads : String → ByteArray → Option (Nat × String × String)
  begun : Option String := none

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

def kiroFiles : Keeper where
  agent := kiro
  dir := ".kiro/session-leases"
  suffix := ".lease"
  reads := fun name bytes => do
    let some (.string "kiro-cli") := memberOf bytes "clientName" | none
    let some (.integer pid) := memberOf bytes "parentPid" | none
    let some (.string since) := memberOf bytes "acquiredAt" | none
    return (pid.toNat, since, ← identified name)

def codexTalk (path : String) : Option String := do
  let name := String.ofList (baseName path.toList)
  guard (path.contains "/sessions/")
  let rest ← (name.dropPrefix? "rollout-").bind (·.toString.dropSuffix? ".jsonl")
  identified ((rest.toString.drop 20).toString)

def recordCap : Nat := 65536

def key : String := "ran"

def fields (held : Option String) : List (String × String) := [(key, held.getD "")]

def lineCap : Nat := 65536

def saved (saved : List (String × String)) : Option String :=
  ((saved.lookup key).or (saved.lookup "tmux.saved-command")).filter fun line =>
    typeable line && decide (line.utf8ByteSize ≤ lineCap)

def switches : List UInt8 → Bool
  | [] => false
  | bytes@(_ :: rest) => "2004".toUTF8.toList.isPrefixOf bytes || switches rest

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

def offer : Offer.Offers Terminal.Vt.Vt where
  holds := Offer.holds
  looks := Offer.looks
  saves := Offer.saves
  next := fun v roster due => Offer.next (keyModes v.getModes) roster due

end Linger.Session
