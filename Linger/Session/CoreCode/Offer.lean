module

public import Linger.Session.CoreSpec.Offer
public import Terminal.CoreCode.Vt
import ExactJSON.Solution.Read
import Linger.Display.CoreSpec
import Terminal.CoreCode.Ops

public section

/-! # Linger.Session.Offer — the command a resume offers

What a save of a session's checkpoint holds of the command that runs in the session, and when a
resume types it at the session's prompt, where it waits for Enter: one bundle,
`Linger.Session.offer`, of the spec's `Offer.Offers`. A save looks at what is in the foreground as
it runs, off the daemon's loop (`Resume.saver`), and the daemon types the line as a connection of
its own that gives the program a paste (`events`), so that what the program reads is what
`program_hears_exactly` says of any connection's paste. -/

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
  match s.front, goes s, toldLine s with
  | .ended, _, _ => none
  | _, some ws, _ => some (line ws)
  | _, none, some told => some told
  | .program ws, none, none => if whole ws then some (line ws) else none
  | .shell, none, none =>
    (s.last.filter fun last => s.due || stands Terminal.ops v last).filter typeable
  | .unseen, none, none => s.last.filter typeable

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

/-- Whether a process with these words may be the agent `a`: one of them names it. -/
def runs (a : Agent) (ws : List String) : Bool :=
  ws.any fun w => a.name.toList.isPrefixOf (baseName w.toList)

/-- The most bytes of the file an agent keeps of a process that linger reads. -/
def recordCap : Nat := 65536

/-- The ID of the conversation that Claude Code says one of its processes is in with a person, in
the bytes of the JSON file it keeps of the process, `~/.claude/sessions/<pid>.json`: none of a
process that answers no person, or whose file says it otherwise. -/
def claudeTalk (bytes : ByteArray) : Option String := do
  let .ok (.table members) := (ExactJSON.Value.reader Linger.Display.Listing.depth).run bytes | none
  let text (key : String) : Option String :=
    match members.toList.lookup key with
    | some (.string value) => some value
    | _ => none
  guard (text "kind" == some "interactive")
  (text "sessionId").filter fun id =>
      id.toList.head?.any (·.isAlphanum) && decide (id.length ≤ 64) &&
        id.toList.all fun c => c.isAlphanum || c == '-' || c == '_'

/-- The key of the field in which a checkpoint holds the line of the command that ran. -/
def key : String := "ran"

/-- The field a save adds to a checkpoint for the line it holds: empty for none, so that a
checkpoint a session saved always has it, and one an import wrote never does. -/
def fields (held : Option String) : List (String × String) := [(key, held.getD "")]

/-- The most bytes of a line a resume offers: more than a program's words or a shell's mark take. -/
def lineCap : Nat := 65536

/-- The line a resume offers of a checkpoint that holds `saved`: the one its save held, or, in one
an import wrote, the command its tmux pane ran, when it can be typed. -/
def saved (saved : List (String × String)) : Option String :=
  ((saved.lookup key).or (saved.lookup "tmux.saved-command")).filter fun line =>
    typeable line && decide (line.utf8ByteSize ≤ lineCap)

/-- The number of the connection the daemon itself gives the program the line on: the descriptor of
its standard input, which no connection of a client's has. -/
def self : Nat := 0

/-- The events that give the session's program `line` as a paste, on a connection of the daemon's
own that opens for it and closes. -/
def events (line : String) : List Event :=
  [.connected self, .msg self (.keys [.event (.paste line)]), .closed self]

end Linger.Session.Offer

namespace Linger.Session

/-- What linger does with the command that runs in a session, the bundle `command_held` and
`command_offered` state. -/
def offer : Offer.Offers Terminal.Vt.Vt where
  holds := Offer.holds
  next := fun v roster evs offer => Offer.next v.getModes.bracketedPaste roster evs offer

end Linger.Session
