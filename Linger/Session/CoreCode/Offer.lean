module

public import Linger.Session.CoreSpec.Offer
public import Terminal.CoreCode.Vt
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

/-- A word as those shells read it back: itself when it holds a character and each is bare
(`bare`), and else between single quotes. -/
def quote (word : List Char) : List Char :=
  if !word.isEmpty && word.all bare then word else '\'' :: word.flatMap escape ++ ['\'']

/-- The line that those shells read as the words `ws` (`words_line`). -/
def line (ws : List String) : String :=
  String.ofList ([' '].intercalate (ws.map fun w => quote w.toList))

/-- The line a save holds, as `Holds` says. -/
def holds (v : Terminal.Vt.Vt) (s : Seen) : Option String :=
  match s.front, toldLine s with
  | .ended, _ => none
  | _, some told => some told
  | .program ws, none => if whole ws then some (line ws) else none
  | .shell, none => (s.last.filter fun last => s.due || stands Terminal.ops v last).filter typeable
  | .unseen, none => s.last.filter typeable

/-- The words a program runs with, as the system lists them, without the empty ones that end them,
which a program that writes its title over its words leaves. -/
def listed (ws : List String) : List String := (ws.reverse.dropWhile (·.isEmpty)).reverse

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
