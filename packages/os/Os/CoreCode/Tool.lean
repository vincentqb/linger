module

public import Os.CoreSpec

public section

/-! # Os.Tool — how long a tool linger runs may take

A tool linger runs, as `stty` setting a terminal or `ps` reporting a process, answers when the
host lets it: a loaded host makes it slower and leaves its answer as it was. So linger gives it
the hang bound, as it gives any peer, before it takes it to hang (`tool_patient`). -/

namespace Os.Tool

/-- How long a tool linger runs (`Os.Shell.Tool.run`) may take before linger takes it to hang:
the hang bound. -/
def patienceMs : Nat := Os.hangMs

end Os.Tool
