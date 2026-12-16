module

public import Linger.Os.CoreSpec

public section

/-! # Linger.Os.Answer — the exit statuses of linger's commands

**One vocabulary.** Every command answers with an `Answer` and exits with its code (`code`), the
session commands and the selector alike: each of linger's own answers has one code, the one
`linger --help` lists for it beside what it means (`Answer.meaning`), a signal's status says which
signal, as a shell reports it, and a program's status passes through. Help lists each of linger's
answers once (`listed`, which the spec holds with the answer a status read back gives, `ofCode`). -/

namespace Linger.Os.Answer

/-- The exit status that gives an answer: a shell's conventions, as `timeout(1)` and `env`
follow them, for linger's own answers, 128 plus the signal's number, as a shell reports a program
that signal ended, for a signal's, and the program's status for a program's. -/
def code : Answer → UInt32
  | .done => 0
  | .notDone => 1
  | .usage => 2
  | .timedOut => 124
  | .failed => 125
  | .cannotRun => 126
  | .notFound => 127
  | .cancelled => 130
  | .stopped signal => 128 + signal.toUInt32
  | .saved signal => 128 + signal.toUInt32
  | .program status => status

end Linger.Os.Answer
