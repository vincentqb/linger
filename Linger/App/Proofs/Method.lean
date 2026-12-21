module

public import Linger.App.CoreCode.Codec
import Linger.App.Proofs.Codec
import ExactJSON.Lawful

@[expose] public section

/-! # `Method`'s codec is lawful

`derive_json` writes `Method`'s codec, and this module proves it lawful, and writing the object
`Linger.App.CoreSpec` states of a call (`Method.json`), from `ExactJSON.Derive`'s lemmas, one
constructor at a time: each constructor's reader reads back what its writer writes (`read_…`),
reads only what it sees of a value as a call whose object is that part of it (`sees_…`, `reads_…`),
sees all of what it writes (`covers_…`), and its writer writes a valid value (`valid_…`).
`derive_json LawfulValue` states the same proof as one declaration, each constructor's part over
every constructor's reader, so that its elaboration grows with the square of the constructors and
leaves the heartbeat budget at `Method`'s twenty; these are its terms, a constructor at a time.
`serve`'s reader, which reads and sees as the codec does and words its refusals as `Method.params`
does (`Method.refusal`), is lawful as well (`reader_lawful`). -/

namespace Linger.App.Serve.Method

open ExactJSON ExactJSON.Derive

theorem tags_increase :
    keysIncrease
        ["initialize", "initialized", "session/attach", "session/capture", "session/detach",
          "session/history", "session/input", "session/keys", "session/kill", "session/rename",
          "session/resize", "session/resume", "session/screen", "session/send", "session/start",
          "session/table", "session/wait", "sessions/list", "sessions/subscribe",
          "sessions/unsubscribe"] =
      true :=
  keysIncrease_cons
    (keysIncreaseFrom_cons (string_lt rfl)
      (keysIncreaseFrom_cons (string_lt rfl)
        (keysIncreaseFrom_cons (string_lt rfl)
          (keysIncreaseFrom_cons (string_lt rfl)
            (keysIncreaseFrom_cons (string_lt rfl)
              (keysIncreaseFrom_cons (string_lt rfl)
                (keysIncreaseFrom_cons (string_lt rfl)
                  (keysIncreaseFrom_cons (string_lt rfl)
                    (keysIncreaseFrom_cons (string_lt rfl)
                      (keysIncreaseFrom_cons (string_lt rfl)
                        (keysIncreaseFrom_cons (string_lt rfl)
                          (keysIncreaseFrom_cons (string_lt rfl)
                            (keysIncreaseFrom_cons (string_lt rfl)
                              (keysIncreaseFrom_cons (string_lt rfl)
                                (keysIncreaseFrom_cons (string_lt rfl)
                                  (keysIncreaseFrom_cons (string_lt rfl)
                                    (keysIncreaseFrom_cons (string_lt rfl)
                                      (keysIncreaseFrom_cons (string_lt rfl)
                                        (keysIncreaseFrom_cons (string_lt rfl)
                                          keysIncreaseFrom_nil)))))))))))))))))))

theorem tags_nodup : (["initialize", "initialized", "session/attach", "session/capture", "session/detach", "session/history", "session/input", "session/keys", "session/kill", "session/rename", "session/resize", "session/resume", "session/screen", "session/send", "session/start", "session/table", "session/wait", "sessions/list", "sessions/subscribe", "sessions/unsubscribe"] : List String).Nodup :=
  nodup_of_increase tags_increase

/-- How `Method`'s codec reads the params of `initialize`, as its derived codec does. -/
def Read.initialize : Value → Except String Method :=
  decodeFields "initialize" [("capabilities", true), ("clientInfo", false), ("protocolVersion", false)] (Rd.ap (Rd.ap (Rd.ap (Rd.pure Method.initialize) (opt fromValue? "capabilities")) (req fromValue? "clientInfo")) (req fromValue? "protocolVersion"))

/-- The members of `initialize`'s params, each as its type's codec sees it. -/
def See.initialize : List (String × (Value → Value)) := [("capabilities", FromValue.view (α := NoParams)), ("clientInfo", FromValue.view (α := Info)), ("protocolVersion", FromValue.view (α := String))]

/-- How `Method`'s codec reads the params of `initialized`, as its derived codec does. -/
def Read.initialized : Value → Except String Method :=
  decodeFields "initialized" [] (Rd.pure Method.initialized)

/-- The members of `initialized`'s params, each as its type's codec sees it. -/
def See.initialized : List (String × (Value → Value)) := []

/-- How `Method`'s codec reads the params of `sessions/list`, as its derived codec does. -/
def Read.sessionsList : Value → Except String Method :=
  decodeFields "sessions/list" [("names", true)] (Rd.ap (Rd.pure Method.«sessions/list») (opt fromValue? "names"))

/-- The members of `sessions/list`'s params, each as its type's codec sees it. -/
def See.sessionsList : List (String × (Value → Value)) := [("names", FromValue.view (α := List String))]

/-- How `Method`'s codec reads the params of `sessions/subscribe`, as its derived codec does. -/
def Read.sessionsSubscribe : Value → Except String Method :=
  decodeFields "sessions/subscribe" [] (Rd.pure Method.«sessions/subscribe»)

/-- The members of `sessions/subscribe`'s params, each as its type's codec sees it. -/
def See.sessionsSubscribe : List (String × (Value → Value)) := []

/-- How `Method`'s codec reads the params of `sessions/unsubscribe`, as its derived codec does. -/
def Read.sessionsUnsubscribe : Value → Except String Method :=
  decodeFields "sessions/unsubscribe" [("subscription", false)] (Rd.ap (Rd.pure Method.«sessions/unsubscribe») (req fromValue? "subscription"))

/-- The members of `sessions/unsubscribe`'s params, each as its type's codec sees it. -/
def See.sessionsUnsubscribe : List (String × (Value → Value)) := [("subscription", FromValue.view (α := Id))]

/-- How `Method`'s codec reads the params of `session/screen`, as its derived codec does. -/
def Read.sessionScreen : Value → Except String Method :=
  decodeFields "session/screen" [("name", false)] (Rd.ap (Rd.pure Method.«session/screen») (req fromValue? "name"))

/-- The members of `session/screen`'s params, each as its type's codec sees it. -/
def See.sessionScreen : List (String × (Value → Value)) := [("name", FromValue.view (α := String))]

/-- How `Method`'s codec reads the params of `session/history`, as its derived codec does. -/
def Read.sessionHistory : Value → Except String Method :=
  decodeFields "session/history" [("name", false)] (Rd.ap (Rd.pure Method.«session/history») (req fromValue? "name"))

/-- The members of `session/history`'s params, each as its type's codec sees it. -/
def See.sessionHistory : List (String × (Value → Value)) := [("name", FromValue.view (α := String))]

/-- How `Method`'s codec reads the params of `session/attach`, as its derived codec does. -/
def Read.sessionAttach : Value → Except String Method :=
  decodeFields "session/attach" [("command", true), ("name", false), ("readOnly", true)] (Rd.ap (Rd.ap (Rd.ap (Rd.pure Method.«session/attach») (opt fromValue? "command")) (req fromValue? "name")) (opt fromValue? "readOnly"))

/-- The members of `session/attach`'s params, each as its type's codec sees it. -/
def See.sessionAttach : List (String × (Value → Value)) := [("command", FromValue.view (α := List String)), ("name", FromValue.view (α := String)), ("readOnly", FromValue.view (α := Bool))]

/-- How `Method`'s codec reads the params of `session/start`, as its derived codec does. -/
def Read.sessionStart : Value → Except String Method :=
  decodeFields "session/start" [("args", true), ("name", false), ("program", false)] (Rd.ap (Rd.ap (Rd.ap (Rd.pure Method.«session/start») (opt fromValue? "args")) (req fromValue? "name")) (req fromValue? "program"))

/-- The members of `session/start`'s params, each as its type's codec sees it. -/
def See.sessionStart : List (String × (Value → Value)) := [("args", FromValue.view (α := List String)), ("name", FromValue.view (α := String)), ("program", FromValue.view (α := String))]

/-- How `Method`'s codec reads the params of `session/table`, as its derived codec does. -/
def Read.sessionTable : Value → Except String Method :=
  decodeFields "session/table" [("name", false), ("readOnly", true)] (Rd.ap (Rd.ap (Rd.pure Method.«session/table») (req fromValue? "name")) (opt fromValue? "readOnly"))

/-- The members of `session/table`'s params, each as its type's codec sees it. -/
def See.sessionTable : List (String × (Value → Value)) := [("name", FromValue.view (α := String)), ("readOnly", FromValue.view (α := Bool))]

/-- How `Method`'s codec reads the params of `session/resume`, as its derived codec does. -/
def Read.sessionResume : Value → Except String Method :=
  decodeFields "session/resume" [("name", false)] (Rd.ap (Rd.pure Method.«session/resume») (req fromValue? "name"))

/-- The members of `session/resume`'s params, each as its type's codec sees it. -/
def See.sessionResume : List (String × (Value → Value)) := [("name", FromValue.view (α := String))]

/-- How `Method`'s codec reads the params of `session/send`, as its derived codec does. -/
def Read.sessionSend : Value → Except String Method :=
  decodeFields "session/send" [("data", false), ("name", false)] (Rd.ap (Rd.ap (Rd.pure Method.«session/send») (req fromValue? "data")) (req fromValue? "name"))

/-- The members of `session/send`'s params, each as its type's codec sees it. -/
def See.sessionSend : List (String × (Value → Value)) := [("data", FromValue.view (α := String)), ("name", FromValue.view (α := String))]

/-- How `Method`'s codec reads the params of `session/input`, as its derived codec does. -/
def Read.sessionInput : Value → Except String Method :=
  decodeFields "session/input" [("data", false), ("subscription", false)] (Rd.ap (Rd.ap (Rd.pure Method.«session/input») (req fromValue? "data")) (req fromValue? "subscription"))

/-- The members of `session/input`'s params, each as its type's codec sees it. -/
def See.sessionInput : List (String × (Value → Value)) := [("data", FromValue.view (α := String)), ("subscription", FromValue.view (α := Id))]

/-- How `Method`'s codec reads the params of `session/keys`, as its derived codec does. -/
def Read.sessionKeys : Value → Except String Method :=
  decodeFields "session/keys" [("events", false), ("subscription", false)] (Rd.ap (Rd.ap (Rd.pure Method.«session/keys») (req fromValue? "events")) (req fromValue? "subscription"))

/-- The members of `session/keys`'s params, each as its type's codec sees it. -/
def See.sessionKeys : List (String × (Value → Value)) := [("events", FromValue.view (α := List Stroke)), ("subscription", FromValue.view (α := Id))]

/-- How `Method`'s codec reads the params of `session/detach`, as its derived codec does. -/
def Read.sessionDetach : Value → Except String Method :=
  decodeFields "session/detach" [("name", true), ("subscription", true)] (Rd.ap (Rd.ap (Rd.pure Method.«session/detach») (opt fromValue? "name")) (opt fromValue? "subscription"))

/-- The members of `session/detach`'s params, each as its type's codec sees it. -/
def See.sessionDetach : List (String × (Value → Value)) := [("name", FromValue.view (α := String)), ("subscription", FromValue.view (α := Id))]

/-- How `Method`'s codec reads the params of `session/kill`, as its derived codec does. -/
def Read.sessionKill : Value → Except String Method :=
  decodeFields "session/kill" [("name", false)] (Rd.ap (Rd.pure Method.«session/kill») (req fromValue? "name"))

/-- The members of `session/kill`'s params, each as its type's codec sees it. -/
def See.sessionKill : List (String × (Value → Value)) := [("name", FromValue.view (α := String))]

/-- How `Method`'s codec reads the params of `session/rename`, as its derived codec does. -/
def Read.sessionRename : Value → Except String Method :=
  decodeFields "session/rename" [("name", false), ("new", false)] (Rd.ap (Rd.ap (Rd.pure Method.«session/rename») (req fromValue? "name")) (req fromValue? "new"))

/-- The members of `session/rename`'s params, each as its type's codec sees it. -/
def See.sessionRename : List (String × (Value → Value)) := [("name", FromValue.view (α := String)), ("new", FromValue.view (α := String))]

/-- How `Method`'s codec reads the params of `session/capture`, as its derived codec does. -/
def Read.sessionCapture : Value → Except String Method :=
  decodeFields "session/capture" [("history", true), ("name", false)] (Rd.ap (Rd.ap (Rd.pure Method.«session/capture») (opt fromValue? "history")) (req fromValue? "name"))

/-- The members of `session/capture`'s params, each as its type's codec sees it. -/
def See.sessionCapture : List (String × (Value → Value)) := [("history", FromValue.view (α := Bool)), ("name", FromValue.view (α := String))]

/-- How `Method`'s codec reads the params of `session/resize`, as its derived codec does. -/
def Read.sessionResize : Value → Except String Method :=
  decodeFields "session/resize" [("cols", false), ("name", true), ("rows", false), ("subscription", true)] (Rd.ap (Rd.ap (Rd.ap (Rd.ap (Rd.pure Method.«session/resize») (req fromValue? "cols")) (opt fromValue? "name")) (req fromValue? "rows")) (opt fromValue? "subscription"))

/-- The members of `session/resize`'s params, each as its type's codec sees it. -/
def See.sessionResize : List (String × (Value → Value)) := [("cols", FromValue.view (α := Nat)), ("name", FromValue.view (α := String)), ("rows", FromValue.view (α := Nat)), ("subscription", FromValue.view (α := Id))]

/-- How `Method`'s codec reads the params of `session/wait`, as its derived codec does. -/
def Read.sessionWait : Value → Except String Method :=
  decodeFields "session/wait" [("name", false)] (Rd.ap (Rd.pure Method.«session/wait») (req fromValue? "name"))

/-- The members of `session/wait`'s params, each as its type's codec sees it. -/
def See.sessionWait : List (String × (Value → Value)) := [("name", FromValue.view (α := String))]

/-- The readers of `Method`'s constructors by increasing name, as its derived codec holds them. -/
def alts : List (String × (Value → Except String Method)) :=
  [("initialize", Read.initialize), ("initialized", Read.initialized), ("session/attach", Read.sessionAttach), ("session/capture", Read.sessionCapture), ("session/detach", Read.sessionDetach), ("session/history", Read.sessionHistory), ("session/input", Read.sessionInput), ("session/keys", Read.sessionKeys), ("session/kill", Read.sessionKill), ("session/rename", Read.sessionRename), ("session/resize", Read.sessionResize), ("session/resume", Read.sessionResume), ("session/screen", Read.sessionScreen), ("session/send", Read.sessionSend), ("session/start", Read.sessionStart), ("session/table", Read.sessionTable), ("session/wait", Read.sessionWait), ("sessions/list", Read.sessionsList), ("sessions/subscribe", Read.sessionsSubscribe), ("sessions/unsubscribe", Read.sessionsUnsubscribe)]

/-- What each constructor's reader sees of its params, by increasing name, as `Method`'s derived
codec holds them. -/
def views : List (String × (Value → Value)) :=
  [("initialize", Value.keepWith See.initialize), ("initialized", Value.keepWith See.initialized), ("session/attach", Value.keepWith See.sessionAttach), ("session/capture", Value.keepWith See.sessionCapture), ("session/detach", Value.keepWith See.sessionDetach), ("session/history", Value.keepWith See.sessionHistory), ("session/input", Value.keepWith See.sessionInput), ("session/keys", Value.keepWith See.sessionKeys), ("session/kill", Value.keepWith See.sessionKill), ("session/rename", Value.keepWith See.sessionRename), ("session/resize", Value.keepWith See.sessionResize), ("session/resume", Value.keepWith See.sessionResume), ("session/screen", Value.keepWith See.sessionScreen), ("session/send", Value.keepWith See.sessionSend), ("session/start", Value.keepWith See.sessionStart), ("session/table", Value.keepWith See.sessionTable), ("session/wait", Value.keepWith See.sessionWait), ("sessions/list", Value.keepWith See.sessionsList), ("sessions/subscribe", Value.keepWith See.sessionsSubscribe), ("sessions/unsubscribe", Value.keepWith See.sessionsUnsubscribe)]

theorem fromValue_eq (w : Value) : (fromValue? w : Except String Method) = decodeTagged alts w := rfl

theorem view_eq (w : Value) : FromValue.view (α := Method) w = Value.keepWith views w := rfl

theorem keys_initialize : keysIncrease (([("capabilities", true), ("clientInfo", false), ("protocolVersion", false)] : List (String × Bool)).map (·.1)) = true :=
  keysIncrease_cons (keysIncreaseFrom_cons (string_lt rfl) (keysIncreaseFrom_cons (string_lt rfl) keysIncreaseFrom_nil))

theorem mem_initialize : ("initialize", Read.initialize) ∈ alts := (List.Mem.head _)

theorem see_initialize : ("initialize", Value.keepWith See.initialize) ∈ views := (List.Mem.head _)

theorem keys_initialized : keysIncrease (([] : List (String × Bool)).map (·.1)) = true :=
  keysIncrease_nil

theorem mem_initialized : ("initialized", Read.initialized) ∈ alts := (List.Mem.tail _ (List.Mem.head _))

theorem see_initialized : ("initialized", Value.keepWith See.initialized) ∈ views := (List.Mem.tail _ (List.Mem.head _))

theorem keys_sessionsList : keysIncrease (([("names", true)] : List (String × Bool)).map (·.1)) = true :=
  keysIncrease_cons keysIncreaseFrom_nil

theorem mem_sessionsList : ("sessions/list", Read.sessionsList) ∈ alts := (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))

theorem see_sessionsList : ("sessions/list", Value.keepWith See.sessionsList) ∈ views := (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))

theorem keys_sessionsSubscribe : keysIncrease (([] : List (String × Bool)).map (·.1)) = true :=
  keysIncrease_nil

theorem mem_sessionsSubscribe : ("sessions/subscribe", Read.sessionsSubscribe) ∈ alts := (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))

theorem see_sessionsSubscribe : ("sessions/subscribe", Value.keepWith See.sessionsSubscribe) ∈ views := (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))

theorem keys_sessionsUnsubscribe : keysIncrease (([("subscription", false)] : List (String × Bool)).map (·.1)) = true :=
  keysIncrease_cons keysIncreaseFrom_nil

theorem mem_sessionsUnsubscribe : ("sessions/unsubscribe", Read.sessionsUnsubscribe) ∈ alts := (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))

theorem see_sessionsUnsubscribe : ("sessions/unsubscribe", Value.keepWith See.sessionsUnsubscribe) ∈ views := (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))

theorem keys_sessionScreen : keysIncrease (([("name", false)] : List (String × Bool)).map (·.1)) = true :=
  keysIncrease_cons keysIncreaseFrom_nil

theorem mem_sessionScreen : ("session/screen", Read.sessionScreen) ∈ alts := (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))

theorem see_sessionScreen : ("session/screen", Value.keepWith See.sessionScreen) ∈ views := (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))

theorem keys_sessionHistory : keysIncrease (([("name", false)] : List (String × Bool)).map (·.1)) = true :=
  keysIncrease_cons keysIncreaseFrom_nil

theorem mem_sessionHistory : ("session/history", Read.sessionHistory) ∈ alts := (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))

theorem see_sessionHistory : ("session/history", Value.keepWith See.sessionHistory) ∈ views := (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))

theorem keys_sessionAttach : keysIncrease (([("command", true), ("name", false), ("readOnly", true)] : List (String × Bool)).map (·.1)) = true :=
  keysIncrease_cons (keysIncreaseFrom_cons (string_lt rfl) (keysIncreaseFrom_cons (string_lt rfl) keysIncreaseFrom_nil))

theorem mem_sessionAttach : ("session/attach", Read.sessionAttach) ∈ alts := (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))

theorem see_sessionAttach : ("session/attach", Value.keepWith See.sessionAttach) ∈ views := (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))

theorem keys_sessionStart : keysIncrease (([("args", true), ("name", false), ("program", false)] : List (String × Bool)).map (·.1)) = true :=
  keysIncrease_cons (keysIncreaseFrom_cons (string_lt rfl) (keysIncreaseFrom_cons (string_lt rfl) keysIncreaseFrom_nil))

theorem mem_sessionStart : ("session/start", Read.sessionStart) ∈ alts := (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))

theorem see_sessionStart : ("session/start", Value.keepWith See.sessionStart) ∈ views := (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))

theorem keys_sessionTable : keysIncrease (([("name", false), ("readOnly", true)] : List (String × Bool)).map (·.1)) = true :=
  keysIncrease_cons (keysIncreaseFrom_cons (string_lt rfl) keysIncreaseFrom_nil)

theorem mem_sessionTable : ("session/table", Read.sessionTable) ∈ alts := (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))

theorem see_sessionTable : ("session/table", Value.keepWith See.sessionTable) ∈ views := (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))

theorem keys_sessionResume : keysIncrease (([("name", false)] : List (String × Bool)).map (·.1)) = true :=
  keysIncrease_cons keysIncreaseFrom_nil

theorem mem_sessionResume : ("session/resume", Read.sessionResume) ∈ alts := (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))

theorem see_sessionResume : ("session/resume", Value.keepWith See.sessionResume) ∈ views := (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))

theorem keys_sessionSend : keysIncrease (([("data", false), ("name", false)] : List (String × Bool)).map (·.1)) = true :=
  keysIncrease_cons (keysIncreaseFrom_cons (string_lt rfl) keysIncreaseFrom_nil)

theorem mem_sessionSend : ("session/send", Read.sessionSend) ∈ alts := (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))

theorem see_sessionSend : ("session/send", Value.keepWith See.sessionSend) ∈ views := (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))

theorem keys_sessionInput : keysIncrease (([("data", false), ("subscription", false)] : List (String × Bool)).map (·.1)) = true :=
  keysIncrease_cons (keysIncreaseFrom_cons (string_lt rfl) keysIncreaseFrom_nil)

theorem mem_sessionInput : ("session/input", Read.sessionInput) ∈ alts := (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))

theorem see_sessionInput : ("session/input", Value.keepWith See.sessionInput) ∈ views := (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))

theorem keys_sessionKeys : keysIncrease (([("events", false), ("subscription", false)] : List (String × Bool)).map (·.1)) = true :=
  keysIncrease_cons (keysIncreaseFrom_cons (string_lt rfl) keysIncreaseFrom_nil)

theorem mem_sessionKeys : ("session/keys", Read.sessionKeys) ∈ alts := (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))

theorem see_sessionKeys : ("session/keys", Value.keepWith See.sessionKeys) ∈ views := (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))

theorem keys_sessionDetach : keysIncrease (([("name", true), ("subscription", true)] : List (String × Bool)).map (·.1)) = true :=
  keysIncrease_cons (keysIncreaseFrom_cons (string_lt rfl) keysIncreaseFrom_nil)

theorem mem_sessionDetach : ("session/detach", Read.sessionDetach) ∈ alts := (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))

theorem see_sessionDetach : ("session/detach", Value.keepWith See.sessionDetach) ∈ views := (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))

theorem keys_sessionKill : keysIncrease (([("name", false)] : List (String × Bool)).map (·.1)) = true :=
  keysIncrease_cons keysIncreaseFrom_nil

theorem mem_sessionKill : ("session/kill", Read.sessionKill) ∈ alts := (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))

theorem see_sessionKill : ("session/kill", Value.keepWith See.sessionKill) ∈ views := (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))

theorem keys_sessionRename : keysIncrease (([("name", false), ("new", false)] : List (String × Bool)).map (·.1)) = true :=
  keysIncrease_cons (keysIncreaseFrom_cons (string_lt rfl) keysIncreaseFrom_nil)

theorem mem_sessionRename : ("session/rename", Read.sessionRename) ∈ alts := (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))

theorem see_sessionRename : ("session/rename", Value.keepWith See.sessionRename) ∈ views := (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))

theorem keys_sessionCapture : keysIncrease (([("history", true), ("name", false)] : List (String × Bool)).map (·.1)) = true :=
  keysIncrease_cons (keysIncreaseFrom_cons (string_lt rfl) keysIncreaseFrom_nil)

theorem mem_sessionCapture : ("session/capture", Read.sessionCapture) ∈ alts := (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))

theorem see_sessionCapture : ("session/capture", Value.keepWith See.sessionCapture) ∈ views := (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))

theorem keys_sessionResize : keysIncrease (([("cols", false), ("name", true), ("rows", false), ("subscription", true)] : List (String × Bool)).map (·.1)) = true :=
  keysIncrease_cons (keysIncreaseFrom_cons (string_lt rfl) (keysIncreaseFrom_cons (string_lt rfl) (keysIncreaseFrom_cons (string_lt rfl) keysIncreaseFrom_nil)))

theorem mem_sessionResize : ("session/resize", Read.sessionResize) ∈ alts := (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))

theorem see_sessionResize : ("session/resize", Value.keepWith See.sessionResize) ∈ views := (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))

theorem keys_sessionWait : keysIncrease (([("name", false)] : List (String × Bool)).map (·.1)) = true :=
  keysIncrease_cons keysIncreaseFrom_nil

theorem mem_sessionWait : ("session/wait", Read.sessionWait) ∈ alts := (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))

theorem see_sessionWait : ("session/wait", Value.keepWith See.sessionWait) ∈ views := (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))

theorem read_initialize (capabilities? : Option NoParams) (clientInfo : Info) (protocolVersion : String) : decodeTagged alts (toValue (Method.initialize capabilities? clientInfo protocolVersion)) = .ok (Method.initialize capabilities? clientInfo protocolVersion) :=
  decodeTagged_ofTag tags_nodup mem_initialize (decodeFields_record keys_initialize (Fits.opt (Fits.req (Fits.req Fits.nil))) (Reads.ap (Reads.ap (Reads.ap Reads.pure (opt_map LawfulValue.fromValue_toValue capabilities?)) (req_some (LawfulValue.fromValue_toValue clientInfo))) (req_some (LawfulValue.fromValue_toValue protocolVersion))))

theorem sees_initialize (p : Value) (a : Method) (h : Read.initialize p = .ok a) :
    ofTag "initialize" (Value.keepWith See.initialize p) = toValue a := by
  obtain ⟨es, rest, hf, hlen, hr3⟩ := decodeFields_ok h
  obtain ⟨g3, e3, a3, hr2, h3, hb3⟩ := Rd.ap_ok hr3
  subst hb3
  obtain ⟨g2, e2, a2, hr1, h2, hb2⟩ := Rd.ap_ok hr2
  subst hb2
  obtain ⟨g1, e1, a1, hr0, h1, hb1⟩ := Rd.ap_ok hr1
  subst hb1
  obtain ⟨hb, hes⟩ := Rd.pure_ok hr0
  subst hb hes
  obtain rfl := nil_of_length (l := [e1, e2, e3]) hlen
  exact congrArg (ofTag "initialize") ((keepWith_of_fields (views := See.initialize) (by exact rfl) keys_initialize hf).trans
    (congrArg (record _) (seeAll_cons (opt_view h1 LawfulValue.fromValue_iff) (seeAll_cons (req_view h2 LawfulValue.fromValue_iff) (seeAll_cons (req_view h3 LawfulValue.fromValue_iff) seeAll_nil)))))

theorem reads_initialize (capabilities? : Option NoParams) (clientInfo : Info) (protocolVersion : String) (w : Value)
    (hw : Value.keepWith views w = toValue (Method.initialize capabilities? clientInfo protocolVersion)) : decodeTagged alts w = .ok (Method.initialize capabilities? clientInfo protocolVersion) :=
  decodeTagged_of_view tags_nodup rfl mem_initialize see_initialize hw
    fun p hp => by
  obtain ⟨es, hf, hs⟩ := fields_of_keepWith (name := "initialize") (views := See.initialize) (by exact rfl) keys_initialize
    (Fits.opt (Fits.req (Fits.req Fits.nil))) hp
  obtain ⟨e1, es1, rfl, hv1, hs⟩ := seeAll_cons_inv hs
  obtain ⟨e2, es2, rfl, hv2, hs⟩ := seeAll_cons_inv hs
  obtain ⟨e3, es3, rfl, hv3, hs⟩ := seeAll_cons_inv hs
  obtain rfl := seeAll_nil_inv hs
  exact decodeFields_of_fields hf (Reads.ap (Reads.ap (Reads.ap Reads.pure (opt_see hv1 LawfulValue.fromValue_iff)) (req_see hv2 LawfulValue.fromValue_iff)) (req_see hv3 LawfulValue.fromValue_iff))

theorem covers_initialize (capabilities? : Option NoParams) (clientInfo : Info) (protocolVersion : String) :
    Covers (toValue (Method.initialize capabilities? clientInfo protocolVersion)) (Value.keepWith views) :=
  ofTag_covers tags_nodup see_initialize (record_covers (nodup_of_increase keys_initialize) (CoverSlots.cons (coverEntry_map fun b _ => covers_view b) (CoverSlots.cons (coverEntry_some (covers_view clientInfo)) (CoverSlots.cons (coverEntry_some (covers_view protocolVersion)) CoverSlots.nil))))

theorem valid_initialize (capabilities? : Option NoParams) (clientInfo : Info) (protocolVersion : String) : (toValue (Method.initialize capabilities? clientInfo protocolVersion)).Valid :=
  valid_ofTag (valid_record keys_initialize (AllValid.map LawfulValue.toValue_valid capabilities? (AllValid.some (LawfulValue.toValue_valid clientInfo) (AllValid.some (LawfulValue.toValue_valid protocolVersion) AllValid.nil))))

theorem read_initialized : decodeTagged alts (toValue Method.initialized) = .ok Method.initialized :=
  decodeTagged_ofTag tags_nodup mem_initialized (decodeFields_record keys_initialized Fits.nil Reads.pure)

theorem sees_initialized (p : Value) (a : Method) (h : Read.initialized p = .ok a) :
    ofTag "initialized" (Value.keepWith See.initialized p) = toValue a := by
  obtain ⟨es, rest, hf, hlen, hr0⟩ := decodeFields_ok h
  obtain ⟨hb, hes⟩ := Rd.pure_ok hr0
  subst hb hes
  obtain rfl := nil_of_length (l := []) hlen
  exact congrArg (ofTag "initialized") ((keepWith_of_fields (views := See.initialized) (by exact rfl) keys_initialized hf).trans
    (congrArg (record _) seeAll_nil))

theorem reads_initialized (w : Value)
    (hw : Value.keepWith views w = toValue Method.initialized) : decodeTagged alts w = .ok Method.initialized :=
  decodeTagged_of_view tags_nodup rfl mem_initialized see_initialized hw
    fun p hp => by
  obtain ⟨es, hf, hs⟩ := fields_of_keepWith (name := "initialized") (views := See.initialized) (by exact rfl) keys_initialized
    Fits.nil hp
  obtain rfl := seeAll_nil_inv hs
  exact decodeFields_of_fields hf Reads.pure

theorem covers_initialized :
    Covers (toValue Method.initialized) (Value.keepWith views) :=
  ofTag_covers tags_nodup see_initialized (record_covers (nodup_of_increase keys_initialized) CoverSlots.nil)

theorem valid_initialized : (toValue Method.initialized).Valid :=
  valid_ofTag (valid_record keys_initialized AllValid.nil)

theorem read_sessionsList (names? : Option (List String)) : decodeTagged alts (toValue (Method.«sessions/list» names?)) = .ok (Method.«sessions/list» names?) :=
  decodeTagged_ofTag tags_nodup mem_sessionsList (decodeFields_record keys_sessionsList (Fits.opt Fits.nil) (Reads.ap Reads.pure (opt_map LawfulValue.fromValue_toValue names?)))

theorem sees_sessionsList (p : Value) (a : Method) (h : Read.sessionsList p = .ok a) :
    ofTag "sessions/list" (Value.keepWith See.sessionsList p) = toValue a := by
  obtain ⟨es, rest, hf, hlen, hr1⟩ := decodeFields_ok h
  obtain ⟨g1, e1, a1, hr0, h1, hb1⟩ := Rd.ap_ok hr1
  subst hb1
  obtain ⟨hb, hes⟩ := Rd.pure_ok hr0
  subst hb hes
  obtain rfl := nil_of_length (l := [e1]) hlen
  exact congrArg (ofTag "sessions/list") ((keepWith_of_fields (views := See.sessionsList) (by exact rfl) keys_sessionsList hf).trans
    (congrArg (record _) (seeAll_cons (opt_view h1 LawfulValue.fromValue_iff) seeAll_nil)))

theorem reads_sessionsList (names? : Option (List String)) (w : Value)
    (hw : Value.keepWith views w = toValue (Method.«sessions/list» names?)) : decodeTagged alts w = .ok (Method.«sessions/list» names?) :=
  decodeTagged_of_view tags_nodup rfl mem_sessionsList see_sessionsList hw
    fun p hp => by
  obtain ⟨es, hf, hs⟩ := fields_of_keepWith (name := "sessions/list") (views := See.sessionsList) (by exact rfl) keys_sessionsList
    (Fits.opt Fits.nil) hp
  obtain ⟨e1, es1, rfl, hv1, hs⟩ := seeAll_cons_inv hs
  obtain rfl := seeAll_nil_inv hs
  exact decodeFields_of_fields hf (Reads.ap Reads.pure (opt_see hv1 LawfulValue.fromValue_iff))

theorem covers_sessionsList (names? : Option (List String)) :
    Covers (toValue (Method.«sessions/list» names?)) (Value.keepWith views) :=
  ofTag_covers tags_nodup see_sessionsList (record_covers (nodup_of_increase keys_sessionsList) (CoverSlots.cons (coverEntry_map fun b _ => covers_view b) CoverSlots.nil))

theorem valid_sessionsList (names? : Option (List String)) : (toValue (Method.«sessions/list» names?)).Valid :=
  valid_ofTag (valid_record keys_sessionsList (AllValid.map LawfulValue.toValue_valid names? AllValid.nil))

theorem read_sessionsSubscribe : decodeTagged alts (toValue Method.«sessions/subscribe») = .ok Method.«sessions/subscribe» :=
  decodeTagged_ofTag tags_nodup mem_sessionsSubscribe (decodeFields_record keys_sessionsSubscribe Fits.nil Reads.pure)

theorem sees_sessionsSubscribe (p : Value) (a : Method) (h : Read.sessionsSubscribe p = .ok a) :
    ofTag "sessions/subscribe" (Value.keepWith See.sessionsSubscribe p) = toValue a := by
  obtain ⟨es, rest, hf, hlen, hr0⟩ := decodeFields_ok h
  obtain ⟨hb, hes⟩ := Rd.pure_ok hr0
  subst hb hes
  obtain rfl := nil_of_length (l := []) hlen
  exact congrArg (ofTag "sessions/subscribe") ((keepWith_of_fields (views := See.sessionsSubscribe) (by exact rfl) keys_sessionsSubscribe hf).trans
    (congrArg (record _) seeAll_nil))

theorem reads_sessionsSubscribe (w : Value)
    (hw : Value.keepWith views w = toValue Method.«sessions/subscribe») : decodeTagged alts w = .ok Method.«sessions/subscribe» :=
  decodeTagged_of_view tags_nodup rfl mem_sessionsSubscribe see_sessionsSubscribe hw
    fun p hp => by
  obtain ⟨es, hf, hs⟩ := fields_of_keepWith (name := "sessions/subscribe") (views := See.sessionsSubscribe) (by exact rfl) keys_sessionsSubscribe
    Fits.nil hp
  obtain rfl := seeAll_nil_inv hs
  exact decodeFields_of_fields hf Reads.pure

theorem covers_sessionsSubscribe :
    Covers (toValue Method.«sessions/subscribe») (Value.keepWith views) :=
  ofTag_covers tags_nodup see_sessionsSubscribe (record_covers (nodup_of_increase keys_sessionsSubscribe) CoverSlots.nil)

theorem valid_sessionsSubscribe : (toValue Method.«sessions/subscribe»).Valid :=
  valid_ofTag (valid_record keys_sessionsSubscribe AllValid.nil)

theorem read_sessionsUnsubscribe (subscription : Id) : decodeTagged alts (toValue (Method.«sessions/unsubscribe» subscription)) = .ok (Method.«sessions/unsubscribe» subscription) :=
  decodeTagged_ofTag tags_nodup mem_sessionsUnsubscribe (decodeFields_record keys_sessionsUnsubscribe (Fits.req Fits.nil) (Reads.ap Reads.pure (req_some (LawfulValue.fromValue_toValue subscription))))

theorem sees_sessionsUnsubscribe (p : Value) (a : Method) (h : Read.sessionsUnsubscribe p = .ok a) :
    ofTag "sessions/unsubscribe" (Value.keepWith See.sessionsUnsubscribe p) = toValue a := by
  obtain ⟨es, rest, hf, hlen, hr1⟩ := decodeFields_ok h
  obtain ⟨g1, e1, a1, hr0, h1, hb1⟩ := Rd.ap_ok hr1
  subst hb1
  obtain ⟨hb, hes⟩ := Rd.pure_ok hr0
  subst hb hes
  obtain rfl := nil_of_length (l := [e1]) hlen
  exact congrArg (ofTag "sessions/unsubscribe") ((keepWith_of_fields (views := See.sessionsUnsubscribe) (by exact rfl) keys_sessionsUnsubscribe hf).trans
    (congrArg (record _) (seeAll_cons (req_view h1 LawfulValue.fromValue_iff) seeAll_nil)))

theorem reads_sessionsUnsubscribe (subscription : Id) (w : Value)
    (hw : Value.keepWith views w = toValue (Method.«sessions/unsubscribe» subscription)) : decodeTagged alts w = .ok (Method.«sessions/unsubscribe» subscription) :=
  decodeTagged_of_view tags_nodup rfl mem_sessionsUnsubscribe see_sessionsUnsubscribe hw
    fun p hp => by
  obtain ⟨es, hf, hs⟩ := fields_of_keepWith (name := "sessions/unsubscribe") (views := See.sessionsUnsubscribe) (by exact rfl) keys_sessionsUnsubscribe
    (Fits.req Fits.nil) hp
  obtain ⟨e1, es1, rfl, hv1, hs⟩ := seeAll_cons_inv hs
  obtain rfl := seeAll_nil_inv hs
  exact decodeFields_of_fields hf (Reads.ap Reads.pure (req_see hv1 LawfulValue.fromValue_iff))

theorem covers_sessionsUnsubscribe (subscription : Id) :
    Covers (toValue (Method.«sessions/unsubscribe» subscription)) (Value.keepWith views) :=
  ofTag_covers tags_nodup see_sessionsUnsubscribe (record_covers (nodup_of_increase keys_sessionsUnsubscribe) (CoverSlots.cons (coverEntry_some (covers_view subscription)) CoverSlots.nil))

theorem valid_sessionsUnsubscribe (subscription : Id) : (toValue (Method.«sessions/unsubscribe» subscription)).Valid :=
  valid_ofTag (valid_record keys_sessionsUnsubscribe (AllValid.some (LawfulValue.toValue_valid subscription) AllValid.nil))

theorem read_sessionScreen (name : String) : decodeTagged alts (toValue (Method.«session/screen» name)) = .ok (Method.«session/screen» name) :=
  decodeTagged_ofTag tags_nodup mem_sessionScreen (decodeFields_record keys_sessionScreen (Fits.req Fits.nil) (Reads.ap Reads.pure (req_some (LawfulValue.fromValue_toValue name))))

theorem sees_sessionScreen (p : Value) (a : Method) (h : Read.sessionScreen p = .ok a) :
    ofTag "session/screen" (Value.keepWith See.sessionScreen p) = toValue a := by
  obtain ⟨es, rest, hf, hlen, hr1⟩ := decodeFields_ok h
  obtain ⟨g1, e1, a1, hr0, h1, hb1⟩ := Rd.ap_ok hr1
  subst hb1
  obtain ⟨hb, hes⟩ := Rd.pure_ok hr0
  subst hb hes
  obtain rfl := nil_of_length (l := [e1]) hlen
  exact congrArg (ofTag "session/screen") ((keepWith_of_fields (views := See.sessionScreen) (by exact rfl) keys_sessionScreen hf).trans
    (congrArg (record _) (seeAll_cons (req_view h1 LawfulValue.fromValue_iff) seeAll_nil)))

theorem reads_sessionScreen (name : String) (w : Value)
    (hw : Value.keepWith views w = toValue (Method.«session/screen» name)) : decodeTagged alts w = .ok (Method.«session/screen» name) :=
  decodeTagged_of_view tags_nodup rfl mem_sessionScreen see_sessionScreen hw
    fun p hp => by
  obtain ⟨es, hf, hs⟩ := fields_of_keepWith (name := "session/screen") (views := See.sessionScreen) (by exact rfl) keys_sessionScreen
    (Fits.req Fits.nil) hp
  obtain ⟨e1, es1, rfl, hv1, hs⟩ := seeAll_cons_inv hs
  obtain rfl := seeAll_nil_inv hs
  exact decodeFields_of_fields hf (Reads.ap Reads.pure (req_see hv1 LawfulValue.fromValue_iff))

theorem covers_sessionScreen (name : String) :
    Covers (toValue (Method.«session/screen» name)) (Value.keepWith views) :=
  ofTag_covers tags_nodup see_sessionScreen (record_covers (nodup_of_increase keys_sessionScreen) (CoverSlots.cons (coverEntry_some (covers_view name)) CoverSlots.nil))

theorem valid_sessionScreen (name : String) : (toValue (Method.«session/screen» name)).Valid :=
  valid_ofTag (valid_record keys_sessionScreen (AllValid.some (LawfulValue.toValue_valid name) AllValid.nil))

theorem read_sessionHistory (name : String) : decodeTagged alts (toValue (Method.«session/history» name)) = .ok (Method.«session/history» name) :=
  decodeTagged_ofTag tags_nodup mem_sessionHistory (decodeFields_record keys_sessionHistory (Fits.req Fits.nil) (Reads.ap Reads.pure (req_some (LawfulValue.fromValue_toValue name))))

theorem sees_sessionHistory (p : Value) (a : Method) (h : Read.sessionHistory p = .ok a) :
    ofTag "session/history" (Value.keepWith See.sessionHistory p) = toValue a := by
  obtain ⟨es, rest, hf, hlen, hr1⟩ := decodeFields_ok h
  obtain ⟨g1, e1, a1, hr0, h1, hb1⟩ := Rd.ap_ok hr1
  subst hb1
  obtain ⟨hb, hes⟩ := Rd.pure_ok hr0
  subst hb hes
  obtain rfl := nil_of_length (l := [e1]) hlen
  exact congrArg (ofTag "session/history") ((keepWith_of_fields (views := See.sessionHistory) (by exact rfl) keys_sessionHistory hf).trans
    (congrArg (record _) (seeAll_cons (req_view h1 LawfulValue.fromValue_iff) seeAll_nil)))

theorem reads_sessionHistory (name : String) (w : Value)
    (hw : Value.keepWith views w = toValue (Method.«session/history» name)) : decodeTagged alts w = .ok (Method.«session/history» name) :=
  decodeTagged_of_view tags_nodup rfl mem_sessionHistory see_sessionHistory hw
    fun p hp => by
  obtain ⟨es, hf, hs⟩ := fields_of_keepWith (name := "session/history") (views := See.sessionHistory) (by exact rfl) keys_sessionHistory
    (Fits.req Fits.nil) hp
  obtain ⟨e1, es1, rfl, hv1, hs⟩ := seeAll_cons_inv hs
  obtain rfl := seeAll_nil_inv hs
  exact decodeFields_of_fields hf (Reads.ap Reads.pure (req_see hv1 LawfulValue.fromValue_iff))

theorem covers_sessionHistory (name : String) :
    Covers (toValue (Method.«session/history» name)) (Value.keepWith views) :=
  ofTag_covers tags_nodup see_sessionHistory (record_covers (nodup_of_increase keys_sessionHistory) (CoverSlots.cons (coverEntry_some (covers_view name)) CoverSlots.nil))

theorem valid_sessionHistory (name : String) : (toValue (Method.«session/history» name)).Valid :=
  valid_ofTag (valid_record keys_sessionHistory (AllValid.some (LawfulValue.toValue_valid name) AllValid.nil))

theorem read_sessionAttach (command? : Option (List String)) (name : String) (readOnly? : Option Bool) : decodeTagged alts (toValue (Method.«session/attach» command? name readOnly?)) = .ok (Method.«session/attach» command? name readOnly?) :=
  decodeTagged_ofTag tags_nodup mem_sessionAttach (decodeFields_record keys_sessionAttach (Fits.opt (Fits.req (Fits.opt Fits.nil))) (Reads.ap (Reads.ap (Reads.ap Reads.pure (opt_map LawfulValue.fromValue_toValue command?)) (req_some (LawfulValue.fromValue_toValue name))) (opt_map LawfulValue.fromValue_toValue readOnly?)))

theorem sees_sessionAttach (p : Value) (a : Method) (h : Read.sessionAttach p = .ok a) :
    ofTag "session/attach" (Value.keepWith See.sessionAttach p) = toValue a := by
  obtain ⟨es, rest, hf, hlen, hr3⟩ := decodeFields_ok h
  obtain ⟨g3, e3, a3, hr2, h3, hb3⟩ := Rd.ap_ok hr3
  subst hb3
  obtain ⟨g2, e2, a2, hr1, h2, hb2⟩ := Rd.ap_ok hr2
  subst hb2
  obtain ⟨g1, e1, a1, hr0, h1, hb1⟩ := Rd.ap_ok hr1
  subst hb1
  obtain ⟨hb, hes⟩ := Rd.pure_ok hr0
  subst hb hes
  obtain rfl := nil_of_length (l := [e1, e2, e3]) hlen
  exact congrArg (ofTag "session/attach") ((keepWith_of_fields (views := See.sessionAttach) (by exact rfl) keys_sessionAttach hf).trans
    (congrArg (record _) (seeAll_cons (opt_view h1 LawfulValue.fromValue_iff) (seeAll_cons (req_view h2 LawfulValue.fromValue_iff) (seeAll_cons (opt_view h3 LawfulValue.fromValue_iff) seeAll_nil)))))

theorem reads_sessionAttach (command? : Option (List String)) (name : String) (readOnly? : Option Bool) (w : Value)
    (hw : Value.keepWith views w = toValue (Method.«session/attach» command? name readOnly?)) : decodeTagged alts w = .ok (Method.«session/attach» command? name readOnly?) :=
  decodeTagged_of_view tags_nodup rfl mem_sessionAttach see_sessionAttach hw
    fun p hp => by
  obtain ⟨es, hf, hs⟩ := fields_of_keepWith (name := "session/attach") (views := See.sessionAttach) (by exact rfl) keys_sessionAttach
    (Fits.opt (Fits.req (Fits.opt Fits.nil))) hp
  obtain ⟨e1, es1, rfl, hv1, hs⟩ := seeAll_cons_inv hs
  obtain ⟨e2, es2, rfl, hv2, hs⟩ := seeAll_cons_inv hs
  obtain ⟨e3, es3, rfl, hv3, hs⟩ := seeAll_cons_inv hs
  obtain rfl := seeAll_nil_inv hs
  exact decodeFields_of_fields hf (Reads.ap (Reads.ap (Reads.ap Reads.pure (opt_see hv1 LawfulValue.fromValue_iff)) (req_see hv2 LawfulValue.fromValue_iff)) (opt_see hv3 LawfulValue.fromValue_iff))

theorem covers_sessionAttach (command? : Option (List String)) (name : String) (readOnly? : Option Bool) :
    Covers (toValue (Method.«session/attach» command? name readOnly?)) (Value.keepWith views) :=
  ofTag_covers tags_nodup see_sessionAttach (record_covers (nodup_of_increase keys_sessionAttach) (CoverSlots.cons (coverEntry_map fun b _ => covers_view b) (CoverSlots.cons (coverEntry_some (covers_view name)) (CoverSlots.cons (coverEntry_map fun b _ => covers_view b) CoverSlots.nil))))

theorem valid_sessionAttach (command? : Option (List String)) (name : String) (readOnly? : Option Bool) : (toValue (Method.«session/attach» command? name readOnly?)).Valid :=
  valid_ofTag (valid_record keys_sessionAttach (AllValid.map LawfulValue.toValue_valid command? (AllValid.some (LawfulValue.toValue_valid name) (AllValid.map LawfulValue.toValue_valid readOnly? AllValid.nil))))

theorem read_sessionStart (args? : Option (List String)) (name : String) (program : String) : decodeTagged alts (toValue (Method.«session/start» args? name program)) = .ok (Method.«session/start» args? name program) :=
  decodeTagged_ofTag tags_nodup mem_sessionStart (decodeFields_record keys_sessionStart (Fits.opt (Fits.req (Fits.req Fits.nil))) (Reads.ap (Reads.ap (Reads.ap Reads.pure (opt_map LawfulValue.fromValue_toValue args?)) (req_some (LawfulValue.fromValue_toValue name))) (req_some (LawfulValue.fromValue_toValue program))))

theorem sees_sessionStart (p : Value) (a : Method) (h : Read.sessionStart p = .ok a) :
    ofTag "session/start" (Value.keepWith See.sessionStart p) = toValue a := by
  obtain ⟨es, rest, hf, hlen, hr3⟩ := decodeFields_ok h
  obtain ⟨g3, e3, a3, hr2, h3, hb3⟩ := Rd.ap_ok hr3
  subst hb3
  obtain ⟨g2, e2, a2, hr1, h2, hb2⟩ := Rd.ap_ok hr2
  subst hb2
  obtain ⟨g1, e1, a1, hr0, h1, hb1⟩ := Rd.ap_ok hr1
  subst hb1
  obtain ⟨hb, hes⟩ := Rd.pure_ok hr0
  subst hb hes
  obtain rfl := nil_of_length (l := [e1, e2, e3]) hlen
  exact congrArg (ofTag "session/start") ((keepWith_of_fields (views := See.sessionStart) (by exact rfl) keys_sessionStart hf).trans
    (congrArg (record _) (seeAll_cons (opt_view h1 LawfulValue.fromValue_iff) (seeAll_cons (req_view h2 LawfulValue.fromValue_iff) (seeAll_cons (req_view h3 LawfulValue.fromValue_iff) seeAll_nil)))))

theorem reads_sessionStart (args? : Option (List String)) (name : String) (program : String) (w : Value)
    (hw : Value.keepWith views w = toValue (Method.«session/start» args? name program)) : decodeTagged alts w = .ok (Method.«session/start» args? name program) :=
  decodeTagged_of_view tags_nodup rfl mem_sessionStart see_sessionStart hw
    fun p hp => by
  obtain ⟨es, hf, hs⟩ := fields_of_keepWith (name := "session/start") (views := See.sessionStart) (by exact rfl) keys_sessionStart
    (Fits.opt (Fits.req (Fits.req Fits.nil))) hp
  obtain ⟨e1, es1, rfl, hv1, hs⟩ := seeAll_cons_inv hs
  obtain ⟨e2, es2, rfl, hv2, hs⟩ := seeAll_cons_inv hs
  obtain ⟨e3, es3, rfl, hv3, hs⟩ := seeAll_cons_inv hs
  obtain rfl := seeAll_nil_inv hs
  exact decodeFields_of_fields hf (Reads.ap (Reads.ap (Reads.ap Reads.pure (opt_see hv1 LawfulValue.fromValue_iff)) (req_see hv2 LawfulValue.fromValue_iff)) (req_see hv3 LawfulValue.fromValue_iff))

theorem covers_sessionStart (args? : Option (List String)) (name : String) (program : String) :
    Covers (toValue (Method.«session/start» args? name program)) (Value.keepWith views) :=
  ofTag_covers tags_nodup see_sessionStart (record_covers (nodup_of_increase keys_sessionStart) (CoverSlots.cons (coverEntry_map fun b _ => covers_view b) (CoverSlots.cons (coverEntry_some (covers_view name)) (CoverSlots.cons (coverEntry_some (covers_view program)) CoverSlots.nil))))

theorem valid_sessionStart (args? : Option (List String)) (name : String) (program : String) : (toValue (Method.«session/start» args? name program)).Valid :=
  valid_ofTag (valid_record keys_sessionStart (AllValid.map LawfulValue.toValue_valid args? (AllValid.some (LawfulValue.toValue_valid name) (AllValid.some (LawfulValue.toValue_valid program) AllValid.nil))))

theorem read_sessionTable (name : String) (readOnly? : Option Bool) : decodeTagged alts (toValue (Method.«session/table» name readOnly?)) = .ok (Method.«session/table» name readOnly?) :=
  decodeTagged_ofTag tags_nodup mem_sessionTable (decodeFields_record keys_sessionTable (Fits.req (Fits.opt Fits.nil)) (Reads.ap (Reads.ap Reads.pure (req_some (LawfulValue.fromValue_toValue name))) (opt_map LawfulValue.fromValue_toValue readOnly?)))

theorem sees_sessionTable (p : Value) (a : Method) (h : Read.sessionTable p = .ok a) :
    ofTag "session/table" (Value.keepWith See.sessionTable p) = toValue a := by
  obtain ⟨es, rest, hf, hlen, hr2⟩ := decodeFields_ok h
  obtain ⟨g2, e2, a2, hr1, h2, hb2⟩ := Rd.ap_ok hr2
  subst hb2
  obtain ⟨g1, e1, a1, hr0, h1, hb1⟩ := Rd.ap_ok hr1
  subst hb1
  obtain ⟨hb, hes⟩ := Rd.pure_ok hr0
  subst hb hes
  obtain rfl := nil_of_length (l := [e1, e2]) hlen
  exact congrArg (ofTag "session/table") ((keepWith_of_fields (views := See.sessionTable) (by exact rfl) keys_sessionTable hf).trans
    (congrArg (record _) (seeAll_cons (req_view h1 LawfulValue.fromValue_iff) (seeAll_cons (opt_view h2 LawfulValue.fromValue_iff) seeAll_nil))))

theorem reads_sessionTable (name : String) (readOnly? : Option Bool) (w : Value)
    (hw : Value.keepWith views w = toValue (Method.«session/table» name readOnly?)) : decodeTagged alts w = .ok (Method.«session/table» name readOnly?) :=
  decodeTagged_of_view tags_nodup rfl mem_sessionTable see_sessionTable hw
    fun p hp => by
  obtain ⟨es, hf, hs⟩ := fields_of_keepWith (name := "session/table") (views := See.sessionTable) (by exact rfl) keys_sessionTable
    (Fits.req (Fits.opt Fits.nil)) hp
  obtain ⟨e1, es1, rfl, hv1, hs⟩ := seeAll_cons_inv hs
  obtain ⟨e2, es2, rfl, hv2, hs⟩ := seeAll_cons_inv hs
  obtain rfl := seeAll_nil_inv hs
  exact decodeFields_of_fields hf (Reads.ap (Reads.ap Reads.pure (req_see hv1 LawfulValue.fromValue_iff)) (opt_see hv2 LawfulValue.fromValue_iff))

theorem covers_sessionTable (name : String) (readOnly? : Option Bool) :
    Covers (toValue (Method.«session/table» name readOnly?)) (Value.keepWith views) :=
  ofTag_covers tags_nodup see_sessionTable (record_covers (nodup_of_increase keys_sessionTable) (CoverSlots.cons (coverEntry_some (covers_view name)) (CoverSlots.cons (coverEntry_map fun b _ => covers_view b) CoverSlots.nil)))

theorem valid_sessionTable (name : String) (readOnly? : Option Bool) : (toValue (Method.«session/table» name readOnly?)).Valid :=
  valid_ofTag (valid_record keys_sessionTable (AllValid.some (LawfulValue.toValue_valid name) (AllValid.map LawfulValue.toValue_valid readOnly? AllValid.nil)))

theorem read_sessionResume (name : String) : decodeTagged alts (toValue (Method.«session/resume» name)) = .ok (Method.«session/resume» name) :=
  decodeTagged_ofTag tags_nodup mem_sessionResume (decodeFields_record keys_sessionResume (Fits.req Fits.nil) (Reads.ap Reads.pure (req_some (LawfulValue.fromValue_toValue name))))

theorem sees_sessionResume (p : Value) (a : Method) (h : Read.sessionResume p = .ok a) :
    ofTag "session/resume" (Value.keepWith See.sessionResume p) = toValue a := by
  obtain ⟨es, rest, hf, hlen, hr1⟩ := decodeFields_ok h
  obtain ⟨g1, e1, a1, hr0, h1, hb1⟩ := Rd.ap_ok hr1
  subst hb1
  obtain ⟨hb, hes⟩ := Rd.pure_ok hr0
  subst hb hes
  obtain rfl := nil_of_length (l := [e1]) hlen
  exact congrArg (ofTag "session/resume") ((keepWith_of_fields (views := See.sessionResume) (by exact rfl) keys_sessionResume hf).trans
    (congrArg (record _) (seeAll_cons (req_view h1 LawfulValue.fromValue_iff) seeAll_nil)))

theorem reads_sessionResume (name : String) (w : Value)
    (hw : Value.keepWith views w = toValue (Method.«session/resume» name)) : decodeTagged alts w = .ok (Method.«session/resume» name) :=
  decodeTagged_of_view tags_nodup rfl mem_sessionResume see_sessionResume hw
    fun p hp => by
  obtain ⟨es, hf, hs⟩ := fields_of_keepWith (name := "session/resume") (views := See.sessionResume) (by exact rfl) keys_sessionResume
    (Fits.req Fits.nil) hp
  obtain ⟨e1, es1, rfl, hv1, hs⟩ := seeAll_cons_inv hs
  obtain rfl := seeAll_nil_inv hs
  exact decodeFields_of_fields hf (Reads.ap Reads.pure (req_see hv1 LawfulValue.fromValue_iff))

theorem covers_sessionResume (name : String) :
    Covers (toValue (Method.«session/resume» name)) (Value.keepWith views) :=
  ofTag_covers tags_nodup see_sessionResume (record_covers (nodup_of_increase keys_sessionResume) (CoverSlots.cons (coverEntry_some (covers_view name)) CoverSlots.nil))

theorem valid_sessionResume (name : String) : (toValue (Method.«session/resume» name)).Valid :=
  valid_ofTag (valid_record keys_sessionResume (AllValid.some (LawfulValue.toValue_valid name) AllValid.nil))

theorem read_sessionSend (data : String) (name : String) : decodeTagged alts (toValue (Method.«session/send» data name)) = .ok (Method.«session/send» data name) :=
  decodeTagged_ofTag tags_nodup mem_sessionSend (decodeFields_record keys_sessionSend (Fits.req (Fits.req Fits.nil)) (Reads.ap (Reads.ap Reads.pure (req_some (LawfulValue.fromValue_toValue data))) (req_some (LawfulValue.fromValue_toValue name))))

theorem sees_sessionSend (p : Value) (a : Method) (h : Read.sessionSend p = .ok a) :
    ofTag "session/send" (Value.keepWith See.sessionSend p) = toValue a := by
  obtain ⟨es, rest, hf, hlen, hr2⟩ := decodeFields_ok h
  obtain ⟨g2, e2, a2, hr1, h2, hb2⟩ := Rd.ap_ok hr2
  subst hb2
  obtain ⟨g1, e1, a1, hr0, h1, hb1⟩ := Rd.ap_ok hr1
  subst hb1
  obtain ⟨hb, hes⟩ := Rd.pure_ok hr0
  subst hb hes
  obtain rfl := nil_of_length (l := [e1, e2]) hlen
  exact congrArg (ofTag "session/send") ((keepWith_of_fields (views := See.sessionSend) (by exact rfl) keys_sessionSend hf).trans
    (congrArg (record _) (seeAll_cons (req_view h1 LawfulValue.fromValue_iff) (seeAll_cons (req_view h2 LawfulValue.fromValue_iff) seeAll_nil))))

theorem reads_sessionSend (data : String) (name : String) (w : Value)
    (hw : Value.keepWith views w = toValue (Method.«session/send» data name)) : decodeTagged alts w = .ok (Method.«session/send» data name) :=
  decodeTagged_of_view tags_nodup rfl mem_sessionSend see_sessionSend hw
    fun p hp => by
  obtain ⟨es, hf, hs⟩ := fields_of_keepWith (name := "session/send") (views := See.sessionSend) (by exact rfl) keys_sessionSend
    (Fits.req (Fits.req Fits.nil)) hp
  obtain ⟨e1, es1, rfl, hv1, hs⟩ := seeAll_cons_inv hs
  obtain ⟨e2, es2, rfl, hv2, hs⟩ := seeAll_cons_inv hs
  obtain rfl := seeAll_nil_inv hs
  exact decodeFields_of_fields hf (Reads.ap (Reads.ap Reads.pure (req_see hv1 LawfulValue.fromValue_iff)) (req_see hv2 LawfulValue.fromValue_iff))

theorem covers_sessionSend (data : String) (name : String) :
    Covers (toValue (Method.«session/send» data name)) (Value.keepWith views) :=
  ofTag_covers tags_nodup see_sessionSend (record_covers (nodup_of_increase keys_sessionSend) (CoverSlots.cons (coverEntry_some (covers_view data)) (CoverSlots.cons (coverEntry_some (covers_view name)) CoverSlots.nil)))

theorem valid_sessionSend (data : String) (name : String) : (toValue (Method.«session/send» data name)).Valid :=
  valid_ofTag (valid_record keys_sessionSend (AllValid.some (LawfulValue.toValue_valid data) (AllValid.some (LawfulValue.toValue_valid name) AllValid.nil)))

theorem read_sessionInput (data : String) (subscription : Id) : decodeTagged alts (toValue (Method.«session/input» data subscription)) = .ok (Method.«session/input» data subscription) :=
  decodeTagged_ofTag tags_nodup mem_sessionInput (decodeFields_record keys_sessionInput (Fits.req (Fits.req Fits.nil)) (Reads.ap (Reads.ap Reads.pure (req_some (LawfulValue.fromValue_toValue data))) (req_some (LawfulValue.fromValue_toValue subscription))))

theorem sees_sessionInput (p : Value) (a : Method) (h : Read.sessionInput p = .ok a) :
    ofTag "session/input" (Value.keepWith See.sessionInput p) = toValue a := by
  obtain ⟨es, rest, hf, hlen, hr2⟩ := decodeFields_ok h
  obtain ⟨g2, e2, a2, hr1, h2, hb2⟩ := Rd.ap_ok hr2
  subst hb2
  obtain ⟨g1, e1, a1, hr0, h1, hb1⟩ := Rd.ap_ok hr1
  subst hb1
  obtain ⟨hb, hes⟩ := Rd.pure_ok hr0
  subst hb hes
  obtain rfl := nil_of_length (l := [e1, e2]) hlen
  exact congrArg (ofTag "session/input") ((keepWith_of_fields (views := See.sessionInput) (by exact rfl) keys_sessionInput hf).trans
    (congrArg (record _) (seeAll_cons (req_view h1 LawfulValue.fromValue_iff) (seeAll_cons (req_view h2 LawfulValue.fromValue_iff) seeAll_nil))))

theorem reads_sessionInput (data : String) (subscription : Id) (w : Value)
    (hw : Value.keepWith views w = toValue (Method.«session/input» data subscription)) : decodeTagged alts w = .ok (Method.«session/input» data subscription) :=
  decodeTagged_of_view tags_nodup rfl mem_sessionInput see_sessionInput hw
    fun p hp => by
  obtain ⟨es, hf, hs⟩ := fields_of_keepWith (name := "session/input") (views := See.sessionInput) (by exact rfl) keys_sessionInput
    (Fits.req (Fits.req Fits.nil)) hp
  obtain ⟨e1, es1, rfl, hv1, hs⟩ := seeAll_cons_inv hs
  obtain ⟨e2, es2, rfl, hv2, hs⟩ := seeAll_cons_inv hs
  obtain rfl := seeAll_nil_inv hs
  exact decodeFields_of_fields hf (Reads.ap (Reads.ap Reads.pure (req_see hv1 LawfulValue.fromValue_iff)) (req_see hv2 LawfulValue.fromValue_iff))

theorem covers_sessionInput (data : String) (subscription : Id) :
    Covers (toValue (Method.«session/input» data subscription)) (Value.keepWith views) :=
  ofTag_covers tags_nodup see_sessionInput (record_covers (nodup_of_increase keys_sessionInput) (CoverSlots.cons (coverEntry_some (covers_view data)) (CoverSlots.cons (coverEntry_some (covers_view subscription)) CoverSlots.nil)))

theorem valid_sessionInput (data : String) (subscription : Id) : (toValue (Method.«session/input» data subscription)).Valid :=
  valid_ofTag (valid_record keys_sessionInput (AllValid.some (LawfulValue.toValue_valid data) (AllValid.some (LawfulValue.toValue_valid subscription) AllValid.nil)))

theorem read_sessionKeys (events : List Stroke) (subscription : Id) : decodeTagged alts (toValue (Method.«session/keys» events subscription)) = .ok (Method.«session/keys» events subscription) :=
  decodeTagged_ofTag tags_nodup mem_sessionKeys (decodeFields_record keys_sessionKeys (Fits.req (Fits.req Fits.nil)) (Reads.ap (Reads.ap Reads.pure (req_some (LawfulValue.fromValue_toValue events))) (req_some (LawfulValue.fromValue_toValue subscription))))

theorem sees_sessionKeys (p : Value) (a : Method) (h : Read.sessionKeys p = .ok a) :
    ofTag "session/keys" (Value.keepWith See.sessionKeys p) = toValue a := by
  obtain ⟨es, rest, hf, hlen, hr2⟩ := decodeFields_ok h
  obtain ⟨g2, e2, a2, hr1, h2, hb2⟩ := Rd.ap_ok hr2
  subst hb2
  obtain ⟨g1, e1, a1, hr0, h1, hb1⟩ := Rd.ap_ok hr1
  subst hb1
  obtain ⟨hb, hes⟩ := Rd.pure_ok hr0
  subst hb hes
  obtain rfl := nil_of_length (l := [e1, e2]) hlen
  exact congrArg (ofTag "session/keys") ((keepWith_of_fields (views := See.sessionKeys) (by exact rfl) keys_sessionKeys hf).trans
    (congrArg (record _) (seeAll_cons (req_view h1 LawfulValue.fromValue_iff) (seeAll_cons (req_view h2 LawfulValue.fromValue_iff) seeAll_nil))))

theorem reads_sessionKeys (events : List Stroke) (subscription : Id) (w : Value)
    (hw : Value.keepWith views w = toValue (Method.«session/keys» events subscription)) : decodeTagged alts w = .ok (Method.«session/keys» events subscription) :=
  decodeTagged_of_view tags_nodup rfl mem_sessionKeys see_sessionKeys hw
    fun p hp => by
  obtain ⟨es, hf, hs⟩ := fields_of_keepWith (name := "session/keys") (views := See.sessionKeys) (by exact rfl) keys_sessionKeys
    (Fits.req (Fits.req Fits.nil)) hp
  obtain ⟨e1, es1, rfl, hv1, hs⟩ := seeAll_cons_inv hs
  obtain ⟨e2, es2, rfl, hv2, hs⟩ := seeAll_cons_inv hs
  obtain rfl := seeAll_nil_inv hs
  exact decodeFields_of_fields hf (Reads.ap (Reads.ap Reads.pure (req_see hv1 LawfulValue.fromValue_iff)) (req_see hv2 LawfulValue.fromValue_iff))

theorem covers_sessionKeys (events : List Stroke) (subscription : Id) :
    Covers (toValue (Method.«session/keys» events subscription)) (Value.keepWith views) :=
  ofTag_covers tags_nodup see_sessionKeys (record_covers (nodup_of_increase keys_sessionKeys) (CoverSlots.cons (coverEntry_some (covers_view events)) (CoverSlots.cons (coverEntry_some (covers_view subscription)) CoverSlots.nil)))

theorem valid_sessionKeys (events : List Stroke) (subscription : Id) : (toValue (Method.«session/keys» events subscription)).Valid :=
  valid_ofTag (valid_record keys_sessionKeys (AllValid.some (LawfulValue.toValue_valid events) (AllValid.some (LawfulValue.toValue_valid subscription) AllValid.nil)))

theorem read_sessionDetach (name? : Option String) (subscription? : Option Id) : decodeTagged alts (toValue (Method.«session/detach» name? subscription?)) = .ok (Method.«session/detach» name? subscription?) :=
  decodeTagged_ofTag tags_nodup mem_sessionDetach (decodeFields_record keys_sessionDetach (Fits.opt (Fits.opt Fits.nil)) (Reads.ap (Reads.ap Reads.pure (opt_map LawfulValue.fromValue_toValue name?)) (opt_map LawfulValue.fromValue_toValue subscription?)))

theorem sees_sessionDetach (p : Value) (a : Method) (h : Read.sessionDetach p = .ok a) :
    ofTag "session/detach" (Value.keepWith See.sessionDetach p) = toValue a := by
  obtain ⟨es, rest, hf, hlen, hr2⟩ := decodeFields_ok h
  obtain ⟨g2, e2, a2, hr1, h2, hb2⟩ := Rd.ap_ok hr2
  subst hb2
  obtain ⟨g1, e1, a1, hr0, h1, hb1⟩ := Rd.ap_ok hr1
  subst hb1
  obtain ⟨hb, hes⟩ := Rd.pure_ok hr0
  subst hb hes
  obtain rfl := nil_of_length (l := [e1, e2]) hlen
  exact congrArg (ofTag "session/detach") ((keepWith_of_fields (views := See.sessionDetach) (by exact rfl) keys_sessionDetach hf).trans
    (congrArg (record _) (seeAll_cons (opt_view h1 LawfulValue.fromValue_iff) (seeAll_cons (opt_view h2 LawfulValue.fromValue_iff) seeAll_nil))))

theorem reads_sessionDetach (name? : Option String) (subscription? : Option Id) (w : Value)
    (hw : Value.keepWith views w = toValue (Method.«session/detach» name? subscription?)) : decodeTagged alts w = .ok (Method.«session/detach» name? subscription?) :=
  decodeTagged_of_view tags_nodup rfl mem_sessionDetach see_sessionDetach hw
    fun p hp => by
  obtain ⟨es, hf, hs⟩ := fields_of_keepWith (name := "session/detach") (views := See.sessionDetach) (by exact rfl) keys_sessionDetach
    (Fits.opt (Fits.opt Fits.nil)) hp
  obtain ⟨e1, es1, rfl, hv1, hs⟩ := seeAll_cons_inv hs
  obtain ⟨e2, es2, rfl, hv2, hs⟩ := seeAll_cons_inv hs
  obtain rfl := seeAll_nil_inv hs
  exact decodeFields_of_fields hf (Reads.ap (Reads.ap Reads.pure (opt_see hv1 LawfulValue.fromValue_iff)) (opt_see hv2 LawfulValue.fromValue_iff))

theorem covers_sessionDetach (name? : Option String) (subscription? : Option Id) :
    Covers (toValue (Method.«session/detach» name? subscription?)) (Value.keepWith views) :=
  ofTag_covers tags_nodup see_sessionDetach (record_covers (nodup_of_increase keys_sessionDetach) (CoverSlots.cons (coverEntry_map fun b _ => covers_view b) (CoverSlots.cons (coverEntry_map fun b _ => covers_view b) CoverSlots.nil)))

theorem valid_sessionDetach (name? : Option String) (subscription? : Option Id) : (toValue (Method.«session/detach» name? subscription?)).Valid :=
  valid_ofTag (valid_record keys_sessionDetach (AllValid.map LawfulValue.toValue_valid name? (AllValid.map LawfulValue.toValue_valid subscription? AllValid.nil)))

theorem read_sessionKill (name : String) : decodeTagged alts (toValue (Method.«session/kill» name)) = .ok (Method.«session/kill» name) :=
  decodeTagged_ofTag tags_nodup mem_sessionKill (decodeFields_record keys_sessionKill (Fits.req Fits.nil) (Reads.ap Reads.pure (req_some (LawfulValue.fromValue_toValue name))))

theorem sees_sessionKill (p : Value) (a : Method) (h : Read.sessionKill p = .ok a) :
    ofTag "session/kill" (Value.keepWith See.sessionKill p) = toValue a := by
  obtain ⟨es, rest, hf, hlen, hr1⟩ := decodeFields_ok h
  obtain ⟨g1, e1, a1, hr0, h1, hb1⟩ := Rd.ap_ok hr1
  subst hb1
  obtain ⟨hb, hes⟩ := Rd.pure_ok hr0
  subst hb hes
  obtain rfl := nil_of_length (l := [e1]) hlen
  exact congrArg (ofTag "session/kill") ((keepWith_of_fields (views := See.sessionKill) (by exact rfl) keys_sessionKill hf).trans
    (congrArg (record _) (seeAll_cons (req_view h1 LawfulValue.fromValue_iff) seeAll_nil)))

theorem reads_sessionKill (name : String) (w : Value)
    (hw : Value.keepWith views w = toValue (Method.«session/kill» name)) : decodeTagged alts w = .ok (Method.«session/kill» name) :=
  decodeTagged_of_view tags_nodup rfl mem_sessionKill see_sessionKill hw
    fun p hp => by
  obtain ⟨es, hf, hs⟩ := fields_of_keepWith (name := "session/kill") (views := See.sessionKill) (by exact rfl) keys_sessionKill
    (Fits.req Fits.nil) hp
  obtain ⟨e1, es1, rfl, hv1, hs⟩ := seeAll_cons_inv hs
  obtain rfl := seeAll_nil_inv hs
  exact decodeFields_of_fields hf (Reads.ap Reads.pure (req_see hv1 LawfulValue.fromValue_iff))

theorem covers_sessionKill (name : String) :
    Covers (toValue (Method.«session/kill» name)) (Value.keepWith views) :=
  ofTag_covers tags_nodup see_sessionKill (record_covers (nodup_of_increase keys_sessionKill) (CoverSlots.cons (coverEntry_some (covers_view name)) CoverSlots.nil))

theorem valid_sessionKill (name : String) : (toValue (Method.«session/kill» name)).Valid :=
  valid_ofTag (valid_record keys_sessionKill (AllValid.some (LawfulValue.toValue_valid name) AllValid.nil))

theorem read_sessionRename (name : String) (new : String) : decodeTagged alts (toValue (Method.«session/rename» name new)) = .ok (Method.«session/rename» name new) :=
  decodeTagged_ofTag tags_nodup mem_sessionRename (decodeFields_record keys_sessionRename (Fits.req (Fits.req Fits.nil)) (Reads.ap (Reads.ap Reads.pure (req_some (LawfulValue.fromValue_toValue name))) (req_some (LawfulValue.fromValue_toValue new))))

theorem sees_sessionRename (p : Value) (a : Method) (h : Read.sessionRename p = .ok a) :
    ofTag "session/rename" (Value.keepWith See.sessionRename p) = toValue a := by
  obtain ⟨es, rest, hf, hlen, hr2⟩ := decodeFields_ok h
  obtain ⟨g2, e2, a2, hr1, h2, hb2⟩ := Rd.ap_ok hr2
  subst hb2
  obtain ⟨g1, e1, a1, hr0, h1, hb1⟩ := Rd.ap_ok hr1
  subst hb1
  obtain ⟨hb, hes⟩ := Rd.pure_ok hr0
  subst hb hes
  obtain rfl := nil_of_length (l := [e1, e2]) hlen
  exact congrArg (ofTag "session/rename") ((keepWith_of_fields (views := See.sessionRename) (by exact rfl) keys_sessionRename hf).trans
    (congrArg (record _) (seeAll_cons (req_view h1 LawfulValue.fromValue_iff) (seeAll_cons (req_view h2 LawfulValue.fromValue_iff) seeAll_nil))))

theorem reads_sessionRename (name : String) (new : String) (w : Value)
    (hw : Value.keepWith views w = toValue (Method.«session/rename» name new)) : decodeTagged alts w = .ok (Method.«session/rename» name new) :=
  decodeTagged_of_view tags_nodup rfl mem_sessionRename see_sessionRename hw
    fun p hp => by
  obtain ⟨es, hf, hs⟩ := fields_of_keepWith (name := "session/rename") (views := See.sessionRename) (by exact rfl) keys_sessionRename
    (Fits.req (Fits.req Fits.nil)) hp
  obtain ⟨e1, es1, rfl, hv1, hs⟩ := seeAll_cons_inv hs
  obtain ⟨e2, es2, rfl, hv2, hs⟩ := seeAll_cons_inv hs
  obtain rfl := seeAll_nil_inv hs
  exact decodeFields_of_fields hf (Reads.ap (Reads.ap Reads.pure (req_see hv1 LawfulValue.fromValue_iff)) (req_see hv2 LawfulValue.fromValue_iff))

theorem covers_sessionRename (name : String) (new : String) :
    Covers (toValue (Method.«session/rename» name new)) (Value.keepWith views) :=
  ofTag_covers tags_nodup see_sessionRename (record_covers (nodup_of_increase keys_sessionRename) (CoverSlots.cons (coverEntry_some (covers_view name)) (CoverSlots.cons (coverEntry_some (covers_view new)) CoverSlots.nil)))

theorem valid_sessionRename (name : String) (new : String) : (toValue (Method.«session/rename» name new)).Valid :=
  valid_ofTag (valid_record keys_sessionRename (AllValid.some (LawfulValue.toValue_valid name) (AllValid.some (LawfulValue.toValue_valid new) AllValid.nil)))

theorem read_sessionCapture (history? : Option Bool) (name : String) : decodeTagged alts (toValue (Method.«session/capture» history? name)) = .ok (Method.«session/capture» history? name) :=
  decodeTagged_ofTag tags_nodup mem_sessionCapture (decodeFields_record keys_sessionCapture (Fits.opt (Fits.req Fits.nil)) (Reads.ap (Reads.ap Reads.pure (opt_map LawfulValue.fromValue_toValue history?)) (req_some (LawfulValue.fromValue_toValue name))))

theorem sees_sessionCapture (p : Value) (a : Method) (h : Read.sessionCapture p = .ok a) :
    ofTag "session/capture" (Value.keepWith See.sessionCapture p) = toValue a := by
  obtain ⟨es, rest, hf, hlen, hr2⟩ := decodeFields_ok h
  obtain ⟨g2, e2, a2, hr1, h2, hb2⟩ := Rd.ap_ok hr2
  subst hb2
  obtain ⟨g1, e1, a1, hr0, h1, hb1⟩ := Rd.ap_ok hr1
  subst hb1
  obtain ⟨hb, hes⟩ := Rd.pure_ok hr0
  subst hb hes
  obtain rfl := nil_of_length (l := [e1, e2]) hlen
  exact congrArg (ofTag "session/capture") ((keepWith_of_fields (views := See.sessionCapture) (by exact rfl) keys_sessionCapture hf).trans
    (congrArg (record _) (seeAll_cons (opt_view h1 LawfulValue.fromValue_iff) (seeAll_cons (req_view h2 LawfulValue.fromValue_iff) seeAll_nil))))

theorem reads_sessionCapture (history? : Option Bool) (name : String) (w : Value)
    (hw : Value.keepWith views w = toValue (Method.«session/capture» history? name)) : decodeTagged alts w = .ok (Method.«session/capture» history? name) :=
  decodeTagged_of_view tags_nodup rfl mem_sessionCapture see_sessionCapture hw
    fun p hp => by
  obtain ⟨es, hf, hs⟩ := fields_of_keepWith (name := "session/capture") (views := See.sessionCapture) (by exact rfl) keys_sessionCapture
    (Fits.opt (Fits.req Fits.nil)) hp
  obtain ⟨e1, es1, rfl, hv1, hs⟩ := seeAll_cons_inv hs
  obtain ⟨e2, es2, rfl, hv2, hs⟩ := seeAll_cons_inv hs
  obtain rfl := seeAll_nil_inv hs
  exact decodeFields_of_fields hf (Reads.ap (Reads.ap Reads.pure (opt_see hv1 LawfulValue.fromValue_iff)) (req_see hv2 LawfulValue.fromValue_iff))

theorem covers_sessionCapture (history? : Option Bool) (name : String) :
    Covers (toValue (Method.«session/capture» history? name)) (Value.keepWith views) :=
  ofTag_covers tags_nodup see_sessionCapture (record_covers (nodup_of_increase keys_sessionCapture) (CoverSlots.cons (coverEntry_map fun b _ => covers_view b) (CoverSlots.cons (coverEntry_some (covers_view name)) CoverSlots.nil)))

theorem valid_sessionCapture (history? : Option Bool) (name : String) : (toValue (Method.«session/capture» history? name)).Valid :=
  valid_ofTag (valid_record keys_sessionCapture (AllValid.map LawfulValue.toValue_valid history? (AllValid.some (LawfulValue.toValue_valid name) AllValid.nil)))

theorem read_sessionResize (cols : Nat) (name? : Option String) (rows : Nat) (subscription? : Option Id) : decodeTagged alts (toValue (Method.«session/resize» cols name? rows subscription?)) = .ok (Method.«session/resize» cols name? rows subscription?) :=
  decodeTagged_ofTag tags_nodup mem_sessionResize (decodeFields_record keys_sessionResize (Fits.req (Fits.opt (Fits.req (Fits.opt Fits.nil)))) (Reads.ap (Reads.ap (Reads.ap (Reads.ap Reads.pure (req_some (LawfulValue.fromValue_toValue cols))) (opt_map LawfulValue.fromValue_toValue name?)) (req_some (LawfulValue.fromValue_toValue rows))) (opt_map LawfulValue.fromValue_toValue subscription?)))

theorem sees_sessionResize (p : Value) (a : Method) (h : Read.sessionResize p = .ok a) :
    ofTag "session/resize" (Value.keepWith See.sessionResize p) = toValue a := by
  obtain ⟨es, rest, hf, hlen, hr4⟩ := decodeFields_ok h
  obtain ⟨g4, e4, a4, hr3, h4, hb4⟩ := Rd.ap_ok hr4
  subst hb4
  obtain ⟨g3, e3, a3, hr2, h3, hb3⟩ := Rd.ap_ok hr3
  subst hb3
  obtain ⟨g2, e2, a2, hr1, h2, hb2⟩ := Rd.ap_ok hr2
  subst hb2
  obtain ⟨g1, e1, a1, hr0, h1, hb1⟩ := Rd.ap_ok hr1
  subst hb1
  obtain ⟨hb, hes⟩ := Rd.pure_ok hr0
  subst hb hes
  obtain rfl := nil_of_length (l := [e1, e2, e3, e4]) hlen
  exact congrArg (ofTag "session/resize") ((keepWith_of_fields (views := See.sessionResize) (by exact rfl) keys_sessionResize hf).trans
    (congrArg (record _) (seeAll_cons (req_view h1 LawfulValue.fromValue_iff) (seeAll_cons (opt_view h2 LawfulValue.fromValue_iff) (seeAll_cons (req_view h3 LawfulValue.fromValue_iff) (seeAll_cons (opt_view h4 LawfulValue.fromValue_iff) seeAll_nil))))))

theorem reads_sessionResize (cols : Nat) (name? : Option String) (rows : Nat) (subscription? : Option Id) (w : Value)
    (hw : Value.keepWith views w = toValue (Method.«session/resize» cols name? rows subscription?)) : decodeTagged alts w = .ok (Method.«session/resize» cols name? rows subscription?) :=
  decodeTagged_of_view tags_nodup rfl mem_sessionResize see_sessionResize hw
    fun p hp => by
  obtain ⟨es, hf, hs⟩ := fields_of_keepWith (name := "session/resize") (views := See.sessionResize) (by exact rfl) keys_sessionResize
    (Fits.req (Fits.opt (Fits.req (Fits.opt Fits.nil)))) hp
  obtain ⟨e1, es1, rfl, hv1, hs⟩ := seeAll_cons_inv hs
  obtain ⟨e2, es2, rfl, hv2, hs⟩ := seeAll_cons_inv hs
  obtain ⟨e3, es3, rfl, hv3, hs⟩ := seeAll_cons_inv hs
  obtain ⟨e4, es4, rfl, hv4, hs⟩ := seeAll_cons_inv hs
  obtain rfl := seeAll_nil_inv hs
  exact decodeFields_of_fields hf (Reads.ap (Reads.ap (Reads.ap (Reads.ap Reads.pure (req_see hv1 LawfulValue.fromValue_iff)) (opt_see hv2 LawfulValue.fromValue_iff)) (req_see hv3 LawfulValue.fromValue_iff)) (opt_see hv4 LawfulValue.fromValue_iff))

theorem covers_sessionResize (cols : Nat) (name? : Option String) (rows : Nat) (subscription? : Option Id) :
    Covers (toValue (Method.«session/resize» cols name? rows subscription?)) (Value.keepWith views) :=
  ofTag_covers tags_nodup see_sessionResize (record_covers (nodup_of_increase keys_sessionResize) (CoverSlots.cons (coverEntry_some (covers_view cols)) (CoverSlots.cons (coverEntry_map fun b _ => covers_view b) (CoverSlots.cons (coverEntry_some (covers_view rows)) (CoverSlots.cons (coverEntry_map fun b _ => covers_view b) CoverSlots.nil)))))

theorem valid_sessionResize (cols : Nat) (name? : Option String) (rows : Nat) (subscription? : Option Id) : (toValue (Method.«session/resize» cols name? rows subscription?)).Valid :=
  valid_ofTag (valid_record keys_sessionResize (AllValid.some (LawfulValue.toValue_valid cols) (AllValid.map LawfulValue.toValue_valid name? (AllValid.some (LawfulValue.toValue_valid rows) (AllValid.map LawfulValue.toValue_valid subscription? AllValid.nil)))))

theorem read_sessionWait (name : String) : decodeTagged alts (toValue (Method.«session/wait» name)) = .ok (Method.«session/wait» name) :=
  decodeTagged_ofTag tags_nodup mem_sessionWait (decodeFields_record keys_sessionWait (Fits.req Fits.nil) (Reads.ap Reads.pure (req_some (LawfulValue.fromValue_toValue name))))

theorem sees_sessionWait (p : Value) (a : Method) (h : Read.sessionWait p = .ok a) :
    ofTag "session/wait" (Value.keepWith See.sessionWait p) = toValue a := by
  obtain ⟨es, rest, hf, hlen, hr1⟩ := decodeFields_ok h
  obtain ⟨g1, e1, a1, hr0, h1, hb1⟩ := Rd.ap_ok hr1
  subst hb1
  obtain ⟨hb, hes⟩ := Rd.pure_ok hr0
  subst hb hes
  obtain rfl := nil_of_length (l := [e1]) hlen
  exact congrArg (ofTag "session/wait") ((keepWith_of_fields (views := See.sessionWait) (by exact rfl) keys_sessionWait hf).trans
    (congrArg (record _) (seeAll_cons (req_view h1 LawfulValue.fromValue_iff) seeAll_nil)))

theorem reads_sessionWait (name : String) (w : Value)
    (hw : Value.keepWith views w = toValue (Method.«session/wait» name)) : decodeTagged alts w = .ok (Method.«session/wait» name) :=
  decodeTagged_of_view tags_nodup rfl mem_sessionWait see_sessionWait hw
    fun p hp => by
  obtain ⟨es, hf, hs⟩ := fields_of_keepWith (name := "session/wait") (views := See.sessionWait) (by exact rfl) keys_sessionWait
    (Fits.req Fits.nil) hp
  obtain ⟨e1, es1, rfl, hv1, hs⟩ := seeAll_cons_inv hs
  obtain rfl := seeAll_nil_inv hs
  exact decodeFields_of_fields hf (Reads.ap Reads.pure (req_see hv1 LawfulValue.fromValue_iff))

theorem covers_sessionWait (name : String) :
    Covers (toValue (Method.«session/wait» name)) (Value.keepWith views) :=
  ofTag_covers tags_nodup see_sessionWait (record_covers (nodup_of_increase keys_sessionWait) (CoverSlots.cons (coverEntry_some (covers_view name)) CoverSlots.nil))

theorem valid_sessionWait (name : String) : (toValue (Method.«session/wait» name)).Valid :=
  valid_ofTag (valid_record keys_sessionWait (AllValid.some (LawfulValue.toValue_valid name) AllValid.nil))

theorem fromValue_toValue (x : Method) : decodeTagged alts (toValue x) = .ok x := by
  cases x with
  | «initialize» capabilities? clientInfo protocolVersion => exact read_initialize capabilities? clientInfo protocolVersion
  | «initialized» => exact read_initialized
  | «sessions/list» names? => exact read_sessionsList names?
  | «sessions/subscribe» => exact read_sessionsSubscribe
  | «sessions/unsubscribe» subscription => exact read_sessionsUnsubscribe subscription
  | «session/screen» name => exact read_sessionScreen name
  | «session/history» name => exact read_sessionHistory name
  | «session/attach» command? name readOnly? => exact read_sessionAttach command? name readOnly?
  | «session/table» name readOnly? => exact read_sessionTable name readOnly?
  | «session/start» args? name program => exact read_sessionStart args? name program
  | «session/resume» name => exact read_sessionResume name
  | «session/send» data name => exact read_sessionSend data name
  | «session/input» data subscription => exact read_sessionInput data subscription
  | «session/keys» events subscription => exact read_sessionKeys events subscription
  | «session/detach» name? subscription? => exact read_sessionDetach name? subscription?
  | «session/kill» name => exact read_sessionKill name
  | «session/rename» name new => exact read_sessionRename name new
  | «session/capture» history? name => exact read_sessionCapture history? name
  | «session/resize» cols name? rows subscription? => exact read_sessionResize cols name? rows subscription?
  | «session/wait» name => exact read_sessionWait name

theorem altsView : AltsView (toValue (α := Method)) alts views :=
  (AltsView.cons sees_initialize (AltsView.cons sees_initialized (AltsView.cons sees_sessionAttach (AltsView.cons sees_sessionCapture (AltsView.cons sees_sessionDetach (AltsView.cons sees_sessionHistory (AltsView.cons sees_sessionInput (AltsView.cons sees_sessionKeys (AltsView.cons sees_sessionKill (AltsView.cons sees_sessionRename (AltsView.cons sees_sessionResize (AltsView.cons sees_sessionResume (AltsView.cons sees_sessionScreen (AltsView.cons sees_sessionSend (AltsView.cons sees_sessionStart (AltsView.cons sees_sessionTable (AltsView.cons sees_sessionWait (AltsView.cons sees_sessionsList (AltsView.cons sees_sessionsSubscribe (AltsView.cons sees_sessionsUnsubscribe AltsView.nil))))))))))))))))))))

theorem sound (x : Method) (w : Value) (h : decodeTagged alts w = .ok x) :
    Value.keepWith views w = toValue x :=
  decodeTagged_sound altsView x w h

theorem complete (x : Method) (w : Value) (hw : Value.keepWith views w = toValue x) :
    decodeTagged alts w = .ok x := by
  cases x with
  | «initialize» capabilities? clientInfo protocolVersion => exact reads_initialize capabilities? clientInfo protocolVersion w hw
  | «initialized» => exact reads_initialized w hw
  | «sessions/list» names? => exact reads_sessionsList names? w hw
  | «sessions/subscribe» => exact reads_sessionsSubscribe w hw
  | «sessions/unsubscribe» subscription => exact reads_sessionsUnsubscribe subscription w hw
  | «session/screen» name => exact reads_sessionScreen name w hw
  | «session/history» name => exact reads_sessionHistory name w hw
  | «session/attach» command? name readOnly? => exact reads_sessionAttach command? name readOnly? w hw
  | «session/table» name readOnly? => exact reads_sessionTable name readOnly? w hw
  | «session/start» args? name program => exact reads_sessionStart args? name program w hw
  | «session/resume» name => exact reads_sessionResume name w hw
  | «session/send» data name => exact reads_sessionSend data name w hw
  | «session/input» data subscription => exact reads_sessionInput data subscription w hw
  | «session/keys» events subscription => exact reads_sessionKeys events subscription w hw
  | «session/detach» name? subscription? => exact reads_sessionDetach name? subscription? w hw
  | «session/kill» name => exact reads_sessionKill name w hw
  | «session/rename» name new => exact reads_sessionRename name new w hw
  | «session/capture» history? name => exact reads_sessionCapture history? name w hw
  | «session/resize» cols name? rows subscription? => exact reads_sessionResize cols name? rows subscription? w hw
  | «session/wait» name => exact reads_sessionWait name w hw

theorem view_part (w : Value) : (Value.keepWith views w).Part w :=
  keepWith_partBelow (v := w) (PartsBelow.cons (fun _ hu => keepWith_partBelow (PartsBelow.mono (Nat.le_of_lt hu) (PartsBelow.cons (fun u _ => LawfulValue.view_part u) (PartsBelow.cons (fun u _ => LawfulValue.view_part u) (PartsBelow.cons (fun u _ => LawfulValue.view_part u) PartsBelow.nil))))) (PartsBelow.cons (fun _ hu => keepWith_partBelow (PartsBelow.mono (Nat.le_of_lt hu) PartsBelow.nil)) (PartsBelow.cons (fun _ hu => keepWith_partBelow (PartsBelow.mono (Nat.le_of_lt hu) (PartsBelow.cons (fun u _ => LawfulValue.view_part u) (PartsBelow.cons (fun u _ => LawfulValue.view_part u) (PartsBelow.cons (fun u _ => LawfulValue.view_part u) PartsBelow.nil))))) (PartsBelow.cons (fun _ hu => keepWith_partBelow (PartsBelow.mono (Nat.le_of_lt hu) (PartsBelow.cons (fun u _ => LawfulValue.view_part u) (PartsBelow.cons (fun u _ => LawfulValue.view_part u) PartsBelow.nil)))) (PartsBelow.cons (fun _ hu => keepWith_partBelow (PartsBelow.mono (Nat.le_of_lt hu) (PartsBelow.cons (fun u _ => LawfulValue.view_part u) (PartsBelow.cons (fun u _ => LawfulValue.view_part u) PartsBelow.nil)))) (PartsBelow.cons (fun _ hu => keepWith_partBelow (PartsBelow.mono (Nat.le_of_lt hu) (PartsBelow.cons (fun u _ => LawfulValue.view_part u) PartsBelow.nil))) (PartsBelow.cons (fun _ hu => keepWith_partBelow (PartsBelow.mono (Nat.le_of_lt hu) (PartsBelow.cons (fun u _ => LawfulValue.view_part u) (PartsBelow.cons (fun u _ => LawfulValue.view_part u) PartsBelow.nil)))) (PartsBelow.cons (fun _ hu => keepWith_partBelow (PartsBelow.mono (Nat.le_of_lt hu) (PartsBelow.cons (fun u _ => LawfulValue.view_part u) (PartsBelow.cons (fun u _ => LawfulValue.view_part u) PartsBelow.nil)))) (PartsBelow.cons (fun _ hu => keepWith_partBelow (PartsBelow.mono (Nat.le_of_lt hu) (PartsBelow.cons (fun u _ => LawfulValue.view_part u) PartsBelow.nil))) (PartsBelow.cons (fun _ hu => keepWith_partBelow (PartsBelow.mono (Nat.le_of_lt hu) (PartsBelow.cons (fun u _ => LawfulValue.view_part u) (PartsBelow.cons (fun u _ => LawfulValue.view_part u) PartsBelow.nil)))) (PartsBelow.cons (fun _ hu => keepWith_partBelow (PartsBelow.mono (Nat.le_of_lt hu) (PartsBelow.cons (fun u _ => LawfulValue.view_part u) (PartsBelow.cons (fun u _ => LawfulValue.view_part u) (PartsBelow.cons (fun u _ => LawfulValue.view_part u) (PartsBelow.cons (fun u _ => LawfulValue.view_part u) PartsBelow.nil)))))) (PartsBelow.cons (fun _ hu => keepWith_partBelow (PartsBelow.mono (Nat.le_of_lt hu) (PartsBelow.cons (fun u _ => LawfulValue.view_part u) PartsBelow.nil))) (PartsBelow.cons (fun _ hu => keepWith_partBelow (PartsBelow.mono (Nat.le_of_lt hu) (PartsBelow.cons (fun u _ => LawfulValue.view_part u) PartsBelow.nil))) (PartsBelow.cons (fun _ hu => keepWith_partBelow (PartsBelow.mono (Nat.le_of_lt hu) (PartsBelow.cons (fun u _ => LawfulValue.view_part u) (PartsBelow.cons (fun u _ => LawfulValue.view_part u) PartsBelow.nil)))) (PartsBelow.cons (fun _ hu => keepWith_partBelow (PartsBelow.mono (Nat.le_of_lt hu) (PartsBelow.cons (fun u _ => LawfulValue.view_part u) (PartsBelow.cons (fun u _ => LawfulValue.view_part u) (PartsBelow.cons (fun u _ => LawfulValue.view_part u) PartsBelow.nil))))) (PartsBelow.cons (fun _ hu => keepWith_partBelow (PartsBelow.mono (Nat.le_of_lt hu) (PartsBelow.cons (fun u _ => LawfulValue.view_part u) (PartsBelow.cons (fun u _ => LawfulValue.view_part u) PartsBelow.nil)))) (PartsBelow.cons (fun _ hu => keepWith_partBelow (PartsBelow.mono (Nat.le_of_lt hu) (PartsBelow.cons (fun u _ => LawfulValue.view_part u) PartsBelow.nil))) (PartsBelow.cons (fun _ hu => keepWith_partBelow (PartsBelow.mono (Nat.le_of_lt hu) (PartsBelow.cons (fun u _ => LawfulValue.view_part u) PartsBelow.nil))) (PartsBelow.cons (fun _ hu => keepWith_partBelow (PartsBelow.mono (Nat.le_of_lt hu) PartsBelow.nil)) (PartsBelow.cons (fun _ hu => keepWith_partBelow (PartsBelow.mono (Nat.le_of_lt hu) (PartsBelow.cons (fun u _ => LawfulValue.view_part u) PartsBelow.nil))) PartsBelow.nil))))))))))))))))))))

theorem view_max (x : Method) : Covers (toValue x) (Value.keepWith views) := by
  cases x with
  | «initialize» capabilities? clientInfo protocolVersion => exact covers_initialize capabilities? clientInfo protocolVersion
  | «initialized» => exact covers_initialized
  | «sessions/list» names? => exact covers_sessionsList names?
  | «sessions/subscribe» => exact covers_sessionsSubscribe
  | «sessions/unsubscribe» subscription => exact covers_sessionsUnsubscribe subscription
  | «session/screen» name => exact covers_sessionScreen name
  | «session/history» name => exact covers_sessionHistory name
  | «session/attach» command? name readOnly? => exact covers_sessionAttach command? name readOnly?
  | «session/table» name readOnly? => exact covers_sessionTable name readOnly?
  | «session/start» args? name program => exact covers_sessionStart args? name program
  | «session/resume» name => exact covers_sessionResume name
  | «session/send» data name => exact covers_sessionSend data name
  | «session/input» data subscription => exact covers_sessionInput data subscription
  | «session/keys» events subscription => exact covers_sessionKeys events subscription
  | «session/detach» name? subscription? => exact covers_sessionDetach name? subscription?
  | «session/kill» name => exact covers_sessionKill name
  | «session/rename» name new => exact covers_sessionRename name new
  | «session/capture» history? name => exact covers_sessionCapture history? name
  | «session/resize» cols name? rows subscription? => exact covers_sessionResize cols name? rows subscription?
  | «session/wait» name => exact covers_sessionWait name

theorem toValue_valid (x : Method) : (toValue x).Valid := by
  cases x with
  | «initialize» capabilities? clientInfo protocolVersion => exact valid_initialize capabilities? clientInfo protocolVersion
  | «initialized» => exact valid_initialized
  | «sessions/list» names? => exact valid_sessionsList names?
  | «sessions/subscribe» => exact valid_sessionsSubscribe
  | «sessions/unsubscribe» subscription => exact valid_sessionsUnsubscribe subscription
  | «session/screen» name => exact valid_sessionScreen name
  | «session/history» name => exact valid_sessionHistory name
  | «session/attach» command? name readOnly? => exact valid_sessionAttach command? name readOnly?
  | «session/table» name readOnly? => exact valid_sessionTable name readOnly?
  | «session/start» args? name program => exact valid_sessionStart args? name program
  | «session/resume» name => exact valid_sessionResume name
  | «session/send» data name => exact valid_sessionSend data name
  | «session/input» data subscription => exact valid_sessionInput data subscription
  | «session/keys» events subscription => exact valid_sessionKeys events subscription
  | «session/detach» name? subscription? => exact valid_sessionDetach name? subscription?
  | «session/kill» name => exact valid_sessionKill name
  | «session/rename» name new => exact valid_sessionRename name new
  | «session/capture» history? name => exact valid_sessionCapture history? name
  | «session/resize» cols name? rows subscription? => exact valid_sessionResize cols name? rows subscription?
  | «session/wait» name => exact valid_sessionWait name

/-- **`Method`'s codec is lawful**: it reads back every call it writes, as a valid value, and reads
a value as the call the part of it its methods' params see is written as. -/
instance lawful : LawfulValue Method where
  fromValue_iff x w := by rw [fromValue_eq, view_eq]; exact ⟨sound x w, complete x w⟩
  view_toValue x := by rw [view_eq]; exact sound x _ (fromValue_toValue x)
  view_part w := by rw [view_eq]; exact view_part w
  view_max x w h := by rw [view_eq]; exact view_max x w h
  toValue_valid := toValue_valid

theorem toValue_method (m : Method) : toValue m = m.json := by
  cases m with
  | «initialize» capabilities? clientInfo protocolVersion =>
    exact congrArg (ofTag "initialize") (toValue_initialize ⟨capabilities?, clientInfo, protocolVersion⟩)
  | «initialized» => exact congrArg (ofTag "initialized") (toValue_noParams ⟨⟩)
  | «sessions/list» names? => exact congrArg (ofTag "sessions/list") (toValue_listed ⟨names?⟩)
  | «sessions/subscribe» => exact congrArg (ofTag "sessions/subscribe") (toValue_noParams ⟨⟩)
  | «sessions/unsubscribe» subscription =>
    exact congrArg (ofTag "sessions/unsubscribe") (toValue_subscription ⟨subscription⟩)
  | «session/screen» name => exact congrArg (ofTag "session/screen") (toValue_named ⟨name⟩)
  | «session/history» name => exact congrArg (ofTag "session/history") (toValue_named ⟨name⟩)
  | «session/attach» command? name readOnly? =>
    exact congrArg (ofTag "session/attach") (toValue_attaching ⟨command?, name, readOnly?⟩)
  | «session/table» name readOnly? =>
    exact congrArg (ofTag "session/table") (toValue_tabling ⟨name, readOnly?⟩)
  | «session/start» args? name program =>
    exact congrArg (ofTag "session/start") (toValue_starting ⟨args?, name, program⟩)
  | «session/resume» name => exact congrArg (ofTag "session/resume") (toValue_named ⟨name⟩)
  | «session/send» data name => exact congrArg (ofTag "session/send") (toValue_sending ⟨data, name⟩)
  | «session/input» data subscription =>
    exact congrArg (ofTag "session/input") (toValue_keys ⟨data, subscription⟩)
  | «session/keys» events subscription =>
    exact congrArg (ofTag "session/keys") (toValue_strokes ⟨events, subscription⟩)
  | «session/detach» name? subscription? => cases name? <;> cases subscription? <;> rfl
  | «session/kill» name => exact congrArg (ofTag "session/kill") (toValue_named ⟨name⟩)
  | «session/rename» name new => exact congrArg (ofTag "session/rename") (toValue_renaming ⟨name, new⟩)
  | «session/capture» history? name =>
    exact congrArg (ofTag "session/capture") (toValue_capturing ⟨history?, name⟩)
  | «session/resize» cols name? rows subscription? => cases name? <;> cases subscription? <;> rfl
  | «session/wait» name => exact congrArg (ofTag "session/wait") (toValue_named ⟨name⟩)

/-- **How `serve` reads a call is lawful against the object a call is**: `Method.reader` reads a
value as the call whose object (`Method.json`) is the part of the value its methods' params see,
and reads back every call's object. -/
theorem reader_lawful : @LawfulValue Method ⟨Method.json⟩ Method.reader := by
  rw [show Method.json = (toValue : Method → Value) from funext fun m => (toValue_method m).symm]
  have reads : ∀ (a : Method) w,
      Method.reader.fromValue? w = .ok a ↔ (fromValue? w : Except String Method) = .ok a := by
    intro a w
    show Except.mapError (Method.refusal w) (fromValue? w : Except String Method) = .ok a ↔ _
    cases (fromValue? w : Except String Method) <;> simp [Except.mapError]
  exact
    @LawfulValue.mk Method _ Method.reader (fun a w => (reads a w).trans (lawful.fromValue_iff a w))
      lawful.view_toValue lawful.view_part lawful.view_max lawful.toValue_valid

end Linger.App.Serve.Method
