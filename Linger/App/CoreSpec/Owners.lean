module

public import Linger.App.CoreSpec

public section

/-! # Where a session's fields come from

Where a session's fields come from, as `fields_from_owners` states it over a session's parts: the
field table, the session's own fields and its record, which no event changes, and what its program
owns, which only the program's own signals change. -/

namespace Linger.App

/-- **A session's fields come from their owners** (`fields_from_owners`), given the fields of the
command line `C`, how a session boots, loads a handoff and steps, the fields it holds of its own,
those `info` reports and the metadata it holds, what it keeps of what its program owns and what it
sees of its program, its terminal, scanner, roster and connections by id, the wire's decoder, the
terminal's mediation and window title, what the operating system reports of a terminal's foreground
and echo, with what the process sees and what the program set, and what a notification socket reads
of the datagrams sent to it: the table lists each key once and every key a human row reads, marks a
field human exactly when a human row prints it, and gives each field the user owns the one command
of its operation, which writes no other field; a boot holds the start's own fields, filtered and
capped, and the record of every state a boot's trace reaches begins with its metadata, past which
its entries under the record's own keys are the session's own fields. At every state a daemon runs,
the progress the session sees, whether it sees a command run and whether it asks are what its
program owns; no event changes its own fields; what its program owns changes only by the program's
own signals: output, as the terminal's mediation hears it after the screen and scanner the state
holds, the daemon's reading of the world, a notification, or a read or a message that holds a look,
which clears what was told, as a lone look from a connection not yet attached does, and a look in a
message from one whose record answered no request; it sees unseen lines once output adds lines to
its history while nobody is attached, those looks clear them, and no other event raises them; and
the record of a reading of the world holds the foreground and the echo the operating system
reported of the terminal, as the process sees them and as the program set it. The readiness and
status every state a boot's trace reaches holds are those its program sent, read whole; and two
boots with the same metadata, which names no field of the program's, whose programs own the same,
report the same program fields. A boot holds the start's metadata, and at every state
a daemon runs the record begins with the metadata the state holds, which no event changes. -/
@[expose, reducible]
def FieldsFromOwners {V S H P : Type} (C : Cli)
    (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × H)) (step : S → Session.Event → S × List (Session.Effect P))
    (fieldList infoFields metaKv : S → List (String × String)) (owned : S → Session.Owned)
    (seen : S → Session.Seen) (terminal : S → V) (scanner : S → Terminal.Mediation.Scan)
    (roster : S → List Session.Client) (client? : S → Nat → Option Session.Client)
    (feed : Session.Wire.Decoder → List UInt8 → Session.Wire.Decoder × List Session.Wire.Msg)
    (mediate : V → Terminal.Mediation.Scan → List UInt8 → Terminal.Mediation.Result V)
    (windowTitle : V → String) (reportedFg seenFg : UInt32 → Option Session.Foreground)
    (reportedEcho setEcho : UInt32 → Option Bool)
    (received : Nat → List (List UInt8) → List (List UInt8)) : Prop :=
  (C.fields.map (·.key)).Nodup ∧
    (∀ key ∈ Display.Listing.sources, key ∈ C.fields.map (·.key)) ∧
    (∀ f ∈ C.fields, (f.kind = .human ↔ f.key ∈ Display.Listing.shown)) ∧
    (∀ f ∈ C.fields,
      ∀ op,
        f.owner = .user op → op ∈ Commands.Op.all ∧ ∀ g ∈ C.fields, g.owner = .user op → g = f) ∧
    (∀ (vt : V) (fields metadata : List (String × String)),
      fieldList (boot vt fields metadata) =
        (fields.filter (Session.recordField ·.1)).take Session.maxFields) ∧
    (∀ (vt : V) (fields metadata : List (String × String)) (evs : List Session.Event),
      ∃ rest,
        infoFields (Session.trace step (boot vt fields metadata) evs).1 = metadata ++ rest ∧
          rest.filter (Session.recordField ·.1) =
            (fieldList (Session.trace step (boot vt fields metadata) evs).1).filter
              (Session.recordField ·.1)) ∧
    (∀ (o : Session.Origin V) (pre : List Session.Event) (s : S),
      Session.reach boot load step o pre = some s →
        (seen s).progress = (owned s).progress ∧
          (seen s).running = (owned s).commands.running.isSome ∧
          (seen s).asks = (owned s).asks ∧
          (∀ (master : UInt32) (ob : Session.Observation) (fg : Session.Foreground),
            ob.foreground = reportedFg master →
              reportedFg master = some fg →
              ∃ process,
                seenFg master = some process ∧
                  ("fg", String.intercalate " " process.argv) ∈
                    infoFields (step s (.observed ob)).1 ∧
                  ("fgpid", toString process.pid) ∈ infoFields (step s (.observed ob)).1 ∧
                  ("fgdir", process.dir) ∈ infoFields (step s (.observed ob)).1) ∧
          (∀ (master : UInt32) (ob : Session.Observation) (on : Bool),
            ob.echo = reportedEcho master →
              reportedEcho master = some on →
              setEcho master = some on ∧
                ("echo", toString on) ∈ infoFields (step s (.observed ob)).1) ∧
          ∀ ev,
            fieldList (step s ev).1 = fieldList s ∧
              (∀ chunk,
                ev = .ptyOut chunk →
                  owned (step s ev).1 =
                    (owned s).hear (windowTitle (mediate (terminal s) (scanner s) chunk).vt)
                      (mediate (terminal s) (scanner s) chunk).asks
                      (mediate (terminal s) (scanner s) chunk).notice
                      (mediate (terminal s) (scanner s) chunk).progress
                      (mediate (terminal s) (scanner s) chunk).marks (Session.seenBy (roster s))) ∧
              (∀ ob, ev = .observed ob → owned (step s ev).1 = (owned s).observe ob) ∧
              (∀ d, ev = .notified d → owned (step s ev).1 = (owned s).notify d) ∧
              (∀ id chunk,
                ev = .bytes id chunk →
                  owned (step s ev).1 = owned s ∨
                    owned (step s ev).1 = (owned s).look ∧
                      ∃ c, client? s id = some c ∧ ∃ m ∈ (feed c.decoder chunk).2, m.Looks) ∧
              (∀ (id : Nat) (chunk : List UInt8) (c : Session.Client) (dec : Session.Wire.Decoder)
                (m : Session.Wire.Msg),
                ev = .bytes id chunk →
                  client? s id = some c →
                  c.attached = false →
                  feed c.decoder chunk = (dec, [m]) →
                  dec.errored = false → m.Looks → owned (step s ev).1 = (owned s).look) ∧
              (∀ id m,
                ev = .msg id m →
                  owned (step s ev).1 = owned s ∨
                    owned (step s ev).1 = (owned s).look ∧ (∃ c, client? s id = some c) ∧ m.Looks) ∧
              (∀ (id : Nat) (m : Session.Wire.Msg) (c : Session.Client),
                ev = .msg id m →
                  client? s id = some c →
                  c.attached = false →
                  c.answered = false → m.Looks → owned (step s ev).1 = (owned s).look) ∧
              ((∀ chunk, ev ≠ .ptyOut chunk) →
                (∀ ob, ev ≠ .observed ob) →
                (∀ id chunk, ev ≠ .bytes id chunk) →
                (∀ id m, ev ≠ .msg id m) →
                (∀ d, ev ≠ .notified d) → owned (step s ev).1 = owned s) ∧
              (∀ chunk,
                ev = .ptyOut chunk →
                  (seen (step s ev).1).unseen =
                    (!Session.seenBy (roster s) &&
                      ((seen s).unseen || (mediate (terminal s) (scanner s) chunk).lines))) ∧
              (∀ (id : Nat) (chunk : List UInt8) (c : Session.Client) (dec : Session.Wire.Decoder)
                (m : Session.Wire.Msg),
                ev = .bytes id chunk →
                  client? s id = some c →
                  c.attached = false →
                  feed c.decoder chunk = (dec, [m]) →
                  dec.errored = false → m.Looks → (seen (step s ev).1).unseen = false) ∧
              (∀ (id : Nat) (m : Session.Wire.Msg) (c : Session.Client),
                ev = .msg id m →
                  client? s id = some c →
                  c.attached = false →
                  c.answered = false → m.Looks → (seen (step s ev).1).unseen = false) ∧
              ((∀ chunk, ev ≠ .ptyOut chunk) →
                (seen (step s ev).1).unseen = true → (seen s).unseen = true)) ∧
    (∀ (vt : V) (fields metadata : List (String × String)) (evs : List Session.Event)
      (sent : List (List UInt8)),
      (∀ d ∈ sent, d.length ≤ Session.Notify.cap) →
        Session.Notify.heard evs = received Session.Notify.cap sent →
        (owned (Session.trace step (boot vt fields metadata) evs).1).ready =
            Session.Notify.ready sent ∧
          (owned (Session.trace step (boot vt fields metadata) evs).1).status =
            Session.Notify.status sent) ∧
    (∀ (vt vt' : V) (fields fields' metadata : List (String × String))
      (evs evs' : List Session.Event),
      (∀ kv ∈ metadata, Fields.owns C.fields .program kv.1 = false) →
        owned (Session.trace step (boot vt fields metadata) evs).1 =
          owned (Session.trace step (boot vt' fields' metadata) evs').1 →
        (infoFields (Session.trace step (boot vt fields metadata) evs).1).filter
            (fun kv => Fields.owns C.fields .program kv.1) =
          (infoFields (Session.trace step (boot vt' fields' metadata) evs').1).filter fun kv =>
            Fields.owns C.fields .program kv.1) ∧
    (∀ (vt : V) (fields metadata : List (String × String)),
      metaKv (boot vt fields metadata) = metadata) ∧
    ∀ (o : Session.Origin V) (pre : List Session.Event) (s : S),
      Session.reach boot load step o pre = some s →
        (∃ rest, infoFields s = metaKv s ++ rest) ∧ ∀ ev, metaKv (step s ev).1 = metaKv s

end Linger.App
