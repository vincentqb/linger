module

import Linger.Session.CoreCode.Offer
meta import Linger.Session.CoreCode.Offer
meta import Terminal.CoreCode.Vt
meta import Terminal.CoreCode.Ops

/-! # Offer fixtures — the command a save holds and a resume types, evaluated

The headlines say that linger's part does what `Offer.Holds` and `Offer.next` say; these evaluate
what they say of a shell reached through `ssh`, of a line at a prompt, and of what a checkpoint
holds. -/

namespace Linger.Session.Offer.Tests

/-- What a save sees of `program` in the foreground, whose shell told that it runs `line`. -/
def sees (program : List String) (line : String) : Seen :=
  { front := .program program, told := some { bytes := line.toUTF8.toList, whole := true } }

/-- The terminal after these bytes. -/
def after (bytes : String) : Terminal.Vt.Vt := (Terminal.Vt.Vt.init 20 3).feed bytes.toUTF8.toList

/-- The line a shell told is held as it was typed, not as the program's words. -/
example :
    holds (after "") (sees ["node", "/opt/claude.js"] "claude --model 'a b'") =
      some "claude --model 'a b'" := by
  native_decide

/-- The line a shell beyond `ssh` told is not this session's, whose command is the `ssh`. -/
example : holds (after "") (sees ["/usr/bin/ssh", "box"] "rm -r x") = some "/usr/bin/ssh box" := by
  native_decide

/-- The line the session's own shell told of an `ssh` is. -/
example : holds (after "") (sees ["ssh", "box"] "ssh box # é") = some "ssh box # é" := by
  native_decide

/-- Whether a save with the shell in front holds `line`, which a resume typed, after these bytes. -/
def stays (line bytes : String) : Bool :=
  holds (after bytes) { front := .shell, last := some line } == some line

/-- A line a resume typed is held while it stands at the prompt, over two rows as well, and not
once it is cleared or was run. -/
example :
    stays "claude -c" "$ claude -c" &&
      stays "claude --resume 1234567" "$ claude --resume 1234567" &&
      !stays "claude -c" "$ claude -c\x1b[2K\r$ " &&
      !stays "claude -c" "$ claude -c\r\nhi\r\n$ " := by
  native_decide

/-- The line held for Claude Code in the conversation `7a`, whose shell told that it runs `line`, or
told nothing. -/
def talks (line : String) (program : List String := ["claude"]) : Option String :=
  holds (after "") { sees program line with talk := some (claude, "7a") }

/-- The line held for an agent goes on with the very conversation it is in, with the options it was
started with, whichever conversation those chose, and without the message that began it; a person's
own wrapper of it keeps the words it takes first; and an agent some other program started is run by
its name. -/
example :
    [talks "claude -c", talks "claude --model opus --resume 'some name' 'fix the bug'",
        talks "claude --allowedTools Read 'Bash(git *)' --verbose 'fix the bug'",
        talks "claude-mine opus --profile=p -c", talks "cd x && claude" ["/usr/bin/claude", "-c"],
        talks "./start" ["sh", "./start"]] =
      [some "claude --resume 7a", some "claude --resume 7a --model opus",
        some "claude --resume 7a --allowedTools Read 'Bash(git *)' --verbose",
        some "claude-mine opus --resume 7a --profile=p", some "/usr/bin/claude --resume 7a",
        some "claude --resume 7a"] := by
  native_decide

/-- What Claude Code writes of a process names the conversation, unless no person is in it or its ID
is none a command line can name. -/
example :
    ["{\"pid\":7,\"kind\":\"interactive\",\"sessionId\":\"7a-b\",\"peers\":[{}]}",
            "{\"kind\":\"print\",\"sessionId\":\"7a\"}",
            "{\"kind\":\"interactive\",\"sessionId\":\"-c\"}", "{\"kind\":\"interactive\"}",
            "not JSON"].map
        (claudeTalk ·.toUTF8) =
      [some "7a-b", none, none, none, none] := by
  native_decide

/-- A resume offers what the last save held, a tmux pane's command where an import wrote the
checkpoint, and no line that would run by itself. -/
example :
    [[("ran", "claude -c"), ("tmux.saved-command", "vim")], [("tmux.saved-command", "vim")],
            [("ran", ""), ("tmux.saved-command", "vim")], [("ran", "a\nb")], []].map
        saved =
      [some "claude -c", some "vim", none, none, none] := by
  native_decide

end Linger.Session.Offer.Tests
