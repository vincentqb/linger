module

import Linger.Session.CoreCode.Offer
meta import Linger.Session.CoreCode.Offer
meta import Terminal.CoreCode.Vt
meta import Terminal.CoreCode.Ops

/-! # Offer fixtures — the command a save holds and a resume offers, evaluated

The headlines say that linger's part does what `Offer.Holds`, `Offer.Known` and `Offer.next` say;
these evaluate what they say of a program's words, of a session's shell, of a line at a prompt, of
a prompt used within one round and of what a checkpoint holds. -/

namespace Linger.Session.Offer.Tests

/-- What a daemon knows of a session whose shell runs `program`. -/
def sees (program : List String) : Seen := { login := true, front := some program, wrote := true }

/-- The terminal after these bytes. -/
def after (bytes : String) : Terminal.Vt.Vt := (Terminal.Vt.Vt.init 20 3).feed bytes.toUTF8.toList

/-- The line of a program is its words, whatever the session's output says that a shell runs. -/
example :
    holds (after "\x1b]133;C;cmdline_url=planted\x07") (sees ["/usr/bin/ssh", "box", "rm -r x"]) =
      some "/usr/bin/ssh box 'rm -r x'" := by
  native_decide

/-- The shell a resume opens in any case is no command, whether or not the session began with it by
name, nor is what it runs as it starts; that shell begun for more is one, and so is another. -/
example :
    [{ login := true, own := ["-zsh"] }, { shell := "/bin/zsh", own := ["/usr/bin/zsh", "-i"] },
            { login := true, front := some ["grep", "x"] },
            { shell := "/bin/zsh", own := ["zsh", "-c", "make"] },
            { shell := "/bin/zsh", own := ["bash"], front := some ["grep", "x"] }].map
        (holds (after "")) =
      [none, none, none, some "zsh -c make", some "bash"] := by
  native_decide

/-- Whether a save with the shell in front holds `line`, which a resume typed, after these bytes. -/
def stays (line bytes : String) : Bool :=
  holds (after bytes) { login := true, offered := some line, wrote := true } == some line

/-- A line a resume typed is held while it stands at the prompt, over two rows as well, and not
once it is cleared or was run. -/
example :
    stays "claude -c" "$ claude -c" &&
      stays "claude --resume 1234567" "$ claude --resume 1234567" &&
      !stays "claude -c" "$ claude -c\x1b[2K\r$ " &&
      !stays "claude -c" "$ claude -c\r\nhi\r\n$ " := by
  native_decide

/-- The line held for the agent `a`, Claude Code, in the conversation `7a`, which runs with the
words `ws`, those of the program in the foreground or of one that program started. -/
def talks (program : List String) (a : Agent := claude) (ws : List String := program) :
    Option String := holds (after "") { sees program with talk := some (a, "7a", ws) }

/-- The line held for an agent goes on with the very conversation it is in, with the options it was
started with, whichever conversation those chose, and without the message that began it; a person's
own wrapper of it keeps the words it takes first for itself; and an agent some other program started
is run by its name. -/
example :
    [talks ["claude", "-c"],
        talks ["claude", "--model", "opus", "--resume", "some name", "fix the bug"],
        talks ["claude", "--allowedTools", "Read", "Bash(git *)", "--verbose", "fix the bug"],
        talks ["sh", "claude-mine", "opus", "--profile=p", "-c"] (ws :=
          ["claude", "--profile=p", "-c"]),
        talks ["sh", "claude-mine", "opus", "fix the bug"] (ws :=
          ["claude", "--model", "opus", "fix the bug"]),
        talks ["/usr/bin/claude", "-c"], talks ["sh", "./start"] (ws := ["claude"])] =
      [some "claude --resume 7a", some "claude --resume 7a --model opus",
        some "claude --resume 7a --allowedTools Read 'Bash(git *)' --verbose",
        some "sh claude-mine opus --resume 7a --profile=p", some "sh claude-mine opus --resume 7a",
        some "/usr/bin/claude --resume 7a", some "claude --resume 7a"] := by
  native_decide

/-- So do those held for Codex and Kiro, whose commands take a word before the ID that the line may
have had already, a wrapper's as well. -/
example :
    [talks ["codex", "-m", "gpt", "--image", "a.png", "fix the bug"] codex,
        talks ["codex", "resume", "--last", "--search"] codex,
        talks ["sh", "codex-mine", "resume", "9", "-m", "gpt"] codex
          ["codex", "-p", "mine", "resume", "9", "-m", "gpt"],
        talks ["kiro-cli"] kiro,
        talks ["kiro-cli", "chat", "--resume-id", "9", "--agent", "mine", "-a", "fix the bug"]
          kiro] =
      [some "codex resume 7a -m gpt", some "codex resume 7a --search",
        some "sh codex-mine resume 7a -m gpt", some "kiro-cli chat --resume-id 7a",
        some "kiro-cli chat --resume-id 7a --agent mine -a"] := by
  native_decide

/-- What Claude Code writes of a process names the conversation, unless no person is in it or its ID
is none a command line can name. -/
example :
    ["{\"pid\":7,\"kind\":\"interactive\",\"sessionId\":\"7a-b\",\"peers\":[{}]}",
            "{\"kind\":\"print\",\"sessionId\":\"7a\"}",
            "{\"kind\":\"interactive\",\"sessionId\":\"-c\"}", "{\"kind\":\"interactive\"}",
            "not JSON"].map
        (claudeFiles.reads "7" ·.toUTF8) =
      [some (7, "", "7a-b"), none, none, none, none] := by
  native_decide

/-- A file Kiro writes of a process is named for the conversation and names the process at the
terminal, which started that one, unless no person is in it. -/
example :
    ["kiro-cli", "Kiro CLI (non-interactive)"].map
        (fun client =>
          kiroFiles.reads "sess_7a"
            s!"\{\"pid\":8,\"parentPid\":7,\"acquiredAt\":\"3Z\",\"clientName\":\"{client}\"}".toUTF8) =
      [some (7, "3Z", "sess_7a"), none] := by
  native_decide

/-- The file in which Codex keeps a conversation is named for it, and no other file it holds open
names one. -/
example :
    ["/h/.codex/sessions/2026/12/27/rollout-2026-12-27T05-05-43-01a2-ed52.jsonl",
            "/h/.codex/thread-writer-locks/01a2-ef60.lock",
            "/h/rollout-2026-12-27T05-05-43-1.jsonl", "/h/.codex/sessions/rollout-2026.jsonl"].map
        codexTalk =
      [some "01a2-ed52", none, none, none] := by
  native_decide

/-- A resume offers what the last save held, a tmux pane's command where an import wrote the
checkpoint, and no line that would run by itself. -/
example :
    [[("ran", "claude -c"), ("tmux.saved-command", "vim")], [("tmux.saved-command", "vim")],
            [("ran", ""), ("tmux.saved-command", "vim")], [("ran", "a\nb")], []].map
        saved =
      [some "claude -c", some "vim", none, none, none] := by
  native_decide

/-- A line stays due until the shell gave up its first prompt, as it does to run a command, whether
or not it was at its next one before the round ended. -/
example :
    ["starting", "\x1b[?2004h$ ", "\x1b[?2004h$ ls\x1b[?2004l\r\n",
            "\x1b[?2004h$ ls\x1b[?2004l\r\nREADME\r\n\x1b[?2004h$ "].map
        (fun wrote => still (after "") wrote.toUTF8.toList { line := "ls" }) =
      [some { line := "ls" }, some { line := "ls", prompted := true }, none, none] := by
  native_decide

end Linger.Session.Offer.Tests
