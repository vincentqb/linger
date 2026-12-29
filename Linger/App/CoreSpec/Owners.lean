module

public import Linger.App.CoreSpec.Commands
public import Linger.Display.CoreSpec

public section

namespace Linger.App

@[expose, reducible]
def FieldsFromOwners {V S H P : Type} (C : Cli)
    (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × H)) (step : S → Session.Event → S × List (Session.Effect P))
    (fieldList infoFields metaKv : S → List (String × String)) (owned : S → Session.Owned)
    (seen : S → Session.Seen) (terminal : S → V) (scanner : S → Terminal.Mediation.Scan)
    (peers : S → List Session.Peer) (client? : S → Nat → Option Session.Peer)
    (mediate : V → Terminal.Mediation.Scan → List UInt8 → Terminal.Mediation.Result V)
    (windowTitle : V → String) (reportedFg seenFg : UInt32 → Option Session.Foreground)
    (reportedEcho setEcho : UInt32 → Option Bool)
    (received : Nat → List (List UInt8) → List (List UInt8)) : Prop :=
  (C.fields.map (·.key)).Nodup ∧
    (∀ key ∈ Display.Listing.sources, key ∈ C.fields.map (·.key)) ∧
    (∀ f ∈ C.fields, (f.kind = .human ↔ f.key ∈ Display.Listing.shown)) ∧
    (∀ f ∈ C.fields,
      ∀ op, f.owner = .user op → f.key ∈ op.writes ∧ ∀ g ∈ C.fields, g.owner = .user op → g = f) ∧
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
              ∃ set,
                setEcho master = some set ∧
                  ("echo", toString set) ∈ infoFields (step s (.observed ob)).1) ∧
          ∀ ev,
            fieldList (step s ev).1 = fieldList s ∧
              (∀ chunk,
                ev = .ptyOut chunk →
                  owned (step s ev).1 =
                    (owned s).hear (windowTitle (mediate (terminal s) (scanner s) chunk).vt)
                      (mediate (terminal s) (scanner s) chunk).asks
                      (mediate (terminal s) (scanner s) chunk).notice
                      (mediate (terminal s) (scanner s) chunk).progress
                      (mediate (terminal s) (scanner s) chunk).marks (Session.seenBy (peers s))) ∧
              (∀ ob, ev = .observed ob → owned (step s ev).1 = (owned s).observe ob) ∧
              (∀ d, ev = .notified d → owned (step s ev).1 = (owned s).notify d) ∧
              (∀ id m,
                ev = .msg id m →
                  owned (step s ev).1 = owned s ∨
                    owned (step s ev).1 = (owned s).look ∧ (∃ c, client? s id = some c) ∧ m.Looks) ∧
              (∀ (id : Nat) (m : Session.Wire.Msg) (c : Session.Peer),
                ev = .msg id m →
                  client? s id = some c →
                  c.attached = false → m.Looks → owned (step s ev).1 = (owned s).look) ∧
              ((∀ chunk, ev ≠ .ptyOut chunk) →
                (∀ ob, ev ≠ .observed ob) →
                (∀ id m, ev ≠ .msg id m) →
                (∀ d, ev ≠ .notified d) → owned (step s ev).1 = owned s) ∧
              (∀ chunk,
                ev = .ptyOut chunk →
                  (seen (step s ev).1).unseen =
                    (!Session.seenBy (peers s) &&
                      ((seen s).unseen || (mediate (terminal s) (scanner s) chunk).lines))) ∧
              (∀ (id : Nat) (m : Session.Wire.Msg) (c : Session.Peer),
                ev = .msg id m →
                  client? s id = some c →
                  c.attached = false → m.Looks → (seen (step s ev).1).unseen = false) ∧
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
    (∀ (o : Session.Origin V) (pre : List Session.Event) (s : S),
      Session.reach boot load step o pre = some s →
        (∃ rest,
            infoFields s = metaKv s ++ rest ∧
              rest.filter (fun kv => Session.Owned.textKeys.contains kv.1) = (owned s).texts) ∧
          ∀ ev, metaKv (step s ev).1 = metaKv s) ∧
    C.fields = Fields.table

end Linger.App
