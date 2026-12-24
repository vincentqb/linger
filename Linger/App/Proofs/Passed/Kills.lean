module

public import Linger.App.CoreSpec
public import Linger.App.CoreSpec.Wrong.Serve
import all Linger.App.CoreSpec
import all Linger.App.CoreSpec.Screen
import all Linger.App.CoreSpec.Serve
import all Linger.App.CoreSpec.Wrong.Serve
import all Linger.App.CoreCode.Serve
import all Linger.App.CoreCode.Screener
import all Linger.App.CoreCode.RemoteClient
import all Linger.App.Proofs.Serve
import all Linger.App.Proofs.RemoteClient
import all Linger.App.Proofs.RemoteTable
import all Linger.App.Proofs.Request
import all Linger.App.Proofs.Subscriptions
import all Linger.App.Proofs.Passed
import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Vt.History
import all Terminal.Proofs.Vt.Pushes
import Terminal.CoreCode.Ops

/-! # What passed a table, sent exactly: the kills

The kills of `table_history` and `remote_table_joined` and their witnesses, at linger's connection
after a clean handshake and `session/table`: a table's first look and its frame, and for some a
second look and its frame, of terminals of one cell. Each wrong screener tells looks whose frames
carry what it told, which is not what passed (`Table.Sent`): an edit that drops no row a resize
took back, that keeps a pane's rows at a first look or erases only there, that counts no row it
dropped, or that keeps no clipboard write. A connection that takes no look's passed, or a remote
client that takes nothing of what passed at a host's frame, sends a frame that carries nothing of
what passed at the host's (`Table.Joined`). -/

namespace Linger.App.Serve

open ExactJSON.RPC (request notification)
open ExactJSON (Value)

/-! ## A table's looks, event by event -/

section Told

variable {S σ D : Type} {live : S → Prop} {feed : S → List UInt8 → S} {resize : S → Nat → Nat → S}
  {quiesce : S → S} {grid : S → Table.Grid} {history : Option S → S → Table.Edit}
  {clips : List (Option Terminal.Mediation.Clip) → Log (Option Terminal.Mediation.Clip)}
  {watching : σ → Id → Option (Watch D)} {step' : σ → Event → σ × List Effect} {key : Id}

/-- An event that is no look at the table tells it as the events after it do. -/
theorem Table.Told.unlooked {prev : Option S} {s : σ} {ev : Event} {evs : List Event}
    {states : List S} {told : List (List (Option Terminal.Mediation.Clip))}
    (unlooked : ev.look? key = none)
    (rest :
      Table.Told live feed resize quiesce grid history clips watching step' key prev (step' s ev).1
        evs states told) :
    Table.Told live feed resize quiesce grid history clips watching step' key prev s (ev :: evs)
      states told := by
  simp only [Table.Told, unlooked]
  exact rest

/-- A look at the table at a live terminal, with its grid, what passed since the look before and
writes serve-table 2 admits, tells it as the events after it do from that terminal. -/
theorem Table.Told.looked {prev : Option S} {s : σ} {ev : Event} {evs : List Event}
    {look : Table.Look} {parted : Bool} {v : S} {vs : List S}
    {c : List (Option Terminal.Mediation.Clip)} {cs : List (List (Option Terminal.Mediation.Clip))}
    (looked : ev.look? key = some (look, parted)) (hv : live v) (hgrid : look.grid = grid v)
    (hpassed :
      look.passed =
        {
          history :=
            history (if parted || !(watching s key).any Watch.opened then none else prev) v,
          clips := clips c })
    (steps :
      ∀ u,
        (if parted || !(watching s key).any Watch.opened then none else prev) = some u →
          Terminal.Vt.Steps feed resize quiesce u v)
    (admitted : ∀ clip, some clip ∈ c → Table.Clip.Admitted clip)
    (rest :
      Table.Told live feed resize quiesce grid history clips watching step' key (some v)
        (step' s ev).1 evs vs cs) :
    Table.Told live feed resize quiesce grid history clips watching step' key prev s (ev :: evs)
      (v :: vs) (c :: cs) := by
  simp only [Table.Told, looked]
  exact ⟨hv, hgrid, hpassed, steps, admitted, rest⟩

/-- Events that are no look at the table tell it as the events after them do, from the state they
reach. -/
theorem Table.Told.lines :
    ∀ (evs : List Event) (prev : Option S) (s : σ) (more : List Event) (states : List S)
      (told : List (List (Option Terminal.Mediation.Clip))),
      (∀ ev ∈ evs, ev.look? key = none) →
        Table.Told live feed resize quiesce grid history clips watching step' key prev
          (reach s step' evs) more states told →
        Table.Told live feed resize quiesce grid history clips watching step' key prev s
          (evs ++ more) states told
  | [], _, _, _, _, _ => fun _ h => h
  | ev :: evs, prev, s, more, states, told => fun unlooked h =>
    Table.Told.unlooked (unlooked ev (List.mem_cons_self ..))
      (Table.Told.lines evs prev (step' s ev).1 more states told
        (fun e m => unlooked e (List.mem_cons_of_mem _ m)) h)

end Told

/-! ## What a table sends, event by event -/

section Sent

variable {S σ D : Type} {scrollback : S → List Terminal.Vt.Row} {pushes takes erases : S → Nat}
  {runs : Terminal.Vt.Row → List Table.Span} {watching : σ → Id → Option (Watch D)}
  {step' : σ → Event → σ × List Effect} {key : Id} {prev : Option S} {pending : Table.Passed}
  {copy : List (Option (List Table.Span))} {read : List (Option (Option Terminal.Mediation.Clip))}
  {said : List (Option Terminal.Mediation.Clip)} {s : σ} {ev : Event} {evs : List Event}
  {states : List S} {told : List (List (Option Terminal.Mediation.Clip))}

/-- A table that sends exactly sends exactly after an event that is no look and sends none of its
frames, with what passed as it was. -/
theorem Table.Sent.quiet (unlooked : ev.look? key = none)
    (quiet : Table.changed key (step' s ev).2 = [])
    (h :
      Table.Sent scrollback pushes takes erases runs watching step' key prev pending copy read said
        s (ev :: evs) states told) :
    Table.Sent scrollback pushes takes erases runs watching step' key prev pending copy read said
      (step' s ev).1 evs states told := by
  simp only [Table.Sent, unlooked, quiet, List.isEmpty_nil, ite_true] at h
  exact h.2.2

/-- **A frame a table that sends exactly sends carries what passed**, after which only the
history's length passes, a pane holds the history that frame's edit leaves and has read the writes
it carried. -/
theorem Table.Sent.frame (unlooked : ev.look? key = none) {f : Table.Frame} {closed : Option Result}
    (sends : Table.changed key (step' s ev).2 = [Table.update key f closed])
    (h :
      Table.Sent scrollback pushes takes erases runs watching step' key prev pending copy read said
        s (ev :: evs) states told) :
    f.passed = pending ∧
      Table.Sent scrollback pushes takes erases runs watching step' key prev pending.flushed
        (Table.Edit.apply copy pending.history) (read ++ pending.clips.reads) said (step' s ev).1
        evs states told := by
  simp only [Table.Sent, unlooked, sends, List.isEmpty_cons, Bool.false_eq_true, ite_false] at h
  obtain ⟨first, -, rest⟩ := h
  refine ⟨?_, rest⟩
  rcases first with nil | ⟨f', closed', same, -, carried⟩
  · cases nil
  · exact
      (Table.passed_of_written (Table.update_writtenIn key f closed)
            (by
              rw [(List.cons.inj same).1]; exact Table.update_writtenIn key f' closed')).trans
        carried

/-- A table that sends exactly sends exactly after a look at it that sends none of its frames,
what passed then joining the look's edit and writes, none before the look when its watch is not
open. -/
theorem Table.Sent.looked {look : Table.Look} {parted : Bool} {v : S} {vs : List S}
    {c : List (Option Terminal.Mediation.Clip)} {cs : List (List (Option Terminal.Mediation.Clip))}
    (looked : ev.look? key = some (look, parted)) (quiet : Table.changed key (step' s ev).2 = [])
    (h :
      Table.Sent scrollback pushes takes erases runs watching step' key prev pending copy read said
        s (ev :: evs) (v :: vs) (c :: cs)) :
    Table.Sent scrollback pushes takes erases runs watching step' key (some v)
      ((if (watching s key).any Watch.opened then pending else {}).join
        {
          history :=
            Table.Edit.of runs scrollback pushes takes erases
              (if parted || !(watching s key).any Watch.opened then none else prev) v,
          clips := Table.clipLog c })
      (if (watching s key).any Watch.opened then copy else [])
      (if (watching s key).any Watch.opened then read else [])
      (if (watching s key).any Watch.opened then said ++ c else c) (step' s ev).1 evs vs cs := by
  simp only [Table.Sent, looked, quiet, List.isEmpty_nil, ite_true] at h
  exact h.2.2

end Sent

/-! ## Linger's connection, a table's first looks and frames -/

/-- A line sends no frame of any table. -/
theorem changed_received (s : State) (r : Except ExactJSON.ReadError Value) (key : Id) :
    Table.changed key (step s (.received r)).2 = [] :=
  changed_quiet s _ key fun _ _ _ _ _ _ _ _ _ _ =>
    ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩

/-- A clean handshake and `session/table` are lines. -/
theorem prefix_lines : ∀ ev ∈ cleanHandshake ++ [tableLine], ∃ r, ev = .received r := by
  intro ev mem
  simp only [cleanHandshake, tableLine, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl <;> exact ⟨_, rfl⟩

/-- A table that sends exactly sends exactly after lines, from the state they reach, with what
passed as it was. -/
theorem Table.Sent.lines {S : Type} {scrollback : S → List Terminal.Vt.Row}
    {pushes takes erases : S → Nat} {runs : Terminal.Vt.Row → List Table.Span} {key : Id} :
    ∀ (evs : List Event) (prev : Option S) (pending : Table.Passed)
      (copy : List (Option (List Table.Span)))
      (read : List (Option (Option Terminal.Mediation.Clip)))
      (said : List (Option Terminal.Mediation.Clip)) (s : State) (more : List Event)
      (states : List S) (told : List (List (Option Terminal.Mediation.Clip))),
      (∀ ev ∈ evs, ∃ r, ev = .received r) →
        Table.Sent scrollback pushes takes erases runs State.watching step key prev pending copy
          read said s (evs ++ more) states told →
        Table.Sent scrollback pushes takes erases runs State.watching step key prev pending copy
          read said (reach s step evs) more states told
  | [], _, _, _, _, _, _, _, _, _ => fun _ h => h
  | ev :: evs, prev, pending, copy, read, said, s, more, states, told => fun lines h => by
    obtain ⟨r, rfl⟩ := lines ev (List.mem_cons_self ..)
    exact
      Table.Sent.lines evs prev pending copy read said (step s (.received r)).1 more states told
        (fun e m => lines e (List.mem_cons_of_mem _ m))
        (Table.Sent.quiet rfl (changed_received s r key) h)

/-- A clean handshake and `session/table` are no look at any table. -/
theorem prefix_unlooked (key : Id) : ∀ ev ∈ cleanHandshake ++ [tableLine], ev.look? key = none :=
  fun ev mem => by
  obtain ⟨r, rfl⟩ := prefix_lines ev mem
  rfl

/-- The connection that heard a clean handshake and `session/table`, waiting for its table's first
look. -/
def tablingRec : State :=
  ({ stage := .ready protocolVersion, clientName := "leanvim",
     watches := [(.integer 2, .tabling false none {})] } :
    StateRec)

/-- The connection after its table's first look `look`, its turn queued. -/
def firstRec (look : Table.Look) : State :=
  ({ stage := .ready protocolVersion, clientName := "leanvim",
     watches :=
       [(.integer 2,
           .table false 0 none look.grid (Table.Passed.join {} look.passed) {} (Link.fresh none))],
     queue := [.watch (.integer 2)] } :
    StateRec)

/-- The connection after the table's first frame, of its first look `look`. -/
def toldRec (look : Table.Look) : State :=
  ({ stage := .ready protocolVersion, clientName := "leanvim",
     watches :=
       [(.integer 2,
           .table false 1 (some look.grid) look.grid (Table.Passed.join {} look.passed).flushed {}
             (Link.fresh none))] } :
    StateRec)

/-- The connection after the table's second look `look'`, its first `look`, its turn queued. -/
def secondRec (look look' : Table.Look) : State :=
  ({ stage := .ready protocolVersion, clientName := "leanvim",
     watches :=
       [(.integer 2,
           .table false 1 (some look.grid) look'.grid
             ((Table.Passed.join {} look.passed).flushed.join look'.passed) {} (Link.fresh none))],
     queue := [.watch (.integer 2)] } :
    StateRec)

/-- A clean handshake and `session/table` reach `tablingRec`. -/
theorem reach_tablingRec : reach State.init step (cleanHandshake ++ [tableLine]) = tablingRec :=
  reach_tabling

/-- A look at the table 2 is a look at it, of no parting. -/
theorem look_tabled (look : Table.Look) :
    (Event.tabled (.integer 2) look).look? (.integer 2) = some (look, false) := rfl

/-- **A table's first look answers its request** and waits with what passed at it. -/
theorem step_first (look : Table.Look) :
    step tablingRec (.tabled (.integer 2) look) =
      (firstRec look, [.answer (.integer 2) (result .done {})]) := rfl

/-- **A table's first frame carries what passed at its first look.** -/
theorem step_firstFlush (look : Table.Look) :
    step (firstRec look) (.flush (.integer 2)) =
      (toldRec look,
        [.notify "session/table/changed"
            (Table.update (.integer 2)
              { Table.changes 1 none look.grid with passed := Table.Passed.join {} look.passed }
              none)]) := rfl

/-- **A table's second look sends nothing** and joins what passed at it after what waits. -/
theorem step_second (look look' : Table.Look) :
    step (toldRec look) (.tabled (.integer 2) look') = (secondRec look look', []) := rfl

/-- **A table's second frame carries what passed since its first**, when its grids differ or
something passed. -/
theorem step_secondFlush (look look' : Table.Look)
    (sends :
      (Table.Grid.held (some look.grid) look'.grid &&
          ((Table.Passed.join {} look.passed).flushed.join look'.passed).isEmpty) =
        false) :
    (step (secondRec look look') (.flush (.integer 2))).2 =
      [.notify "session/table/changed"
          (Table.update (.integer 2)
            { Table.changes 2 (some look.grid) look'.grid with
              passed := (Table.Passed.join {} look.passed).flushed.join look'.passed }
            none)] := by
  change
    (if
            (Table.Grid.held (some look.grid) look'.grid &&
                ((Table.Passed.join {} look.passed).flushed.join look'.passed).isEmpty) =
              true then
          ((_ : State), ([] : List Effect))
        else ((_ : State), _)).2 =
      _
  rw [sends]
  rfl

/-- An update of a table is the one frame of it its effects send. -/
theorem changed_single (key : Id) (f : Table.Frame) (closed : Option Result) :
    Table.changed key [.notify "session/table/changed" (Table.update key f closed)] =
      [Table.update key f closed] := changed_update key f closed [] fun _ h => by cases h

/-- **A table that sends exactly carries what passed at its first look in its first frame**, the
look's edit of none before it and its writes, and sends exactly after it. -/
theorem sent_first {S : Type} {scrollback : S → List Terminal.Vt.Row}
    {pushes takes erases : S → Nat} {runs : Terminal.Vt.Row → List Table.Span} (look : Table.Look)
    (v : S) (vs : List S) (c : List (Option Terminal.Mediation.Clip))
    (cs : List (List (Option Terminal.Mediation.Clip))) (more : List Event)
    (h :
      Table.Sent scrollback pushes takes erases runs State.watching step (.integer 2) none {} [] []
        [] State.init
        ((cleanHandshake ++ [tableLine]) ++
          (.tabled (.integer 2) look :: .flush (.integer 2) :: more))
        (v :: vs) (c :: cs)) :
    Table.Passed.join {} look.passed =
        ({} : Table.Passed).join
          { history := Table.Edit.of runs scrollback pushes takes erases none v,
            clips := Table.clipLog c } ∧
      Table.Sent scrollback pushes takes erases runs State.watching step (.integer 2) (some v)
        (({} : Table.Passed).join
            { history := Table.Edit.of runs scrollback pushes takes erases none v,
              clips := Table.clipLog c }).flushed
        (Table.Edit.apply []
          (({} : Table.Passed).join
              { history := Table.Edit.of runs scrollback pushes takes erases none v,
                clips := Table.clipLog c }).history)
        ([] ++
          (({} : Table.Passed).join
              { history := Table.Edit.of runs scrollback pushes takes erases none v,
                clips := Table.clipLog c }).clips.reads)
        c (toldRec look) more vs cs := by
  have lined :=
    Table.Sent.lines (cleanHandshake ++ [tableLine]) none {} [] [] [] State.init _ _ _ prefix_lines
      h
  rw [reach_tablingRec] at lined
  have first :=
    Table.Sent.looked (look_tabled look)
      (by
        rw [step_first]; rfl)
      lined
  have closed : (State.watching tablingRec (.integer 2)).any Watch.opened = false := rfl
  simp only [closed, step_first, Bool.false_eq_true, ite_false, Bool.not_false, Bool.or_true,
    ite_true] at first
  obtain ⟨carried, rest⟩ :=
    Table.Sent.frame rfl
      (by
        rw [step_firstFlush]; exact changed_single _ _ _)
      first
  rw [step_firstFlush] at rest
  exact ⟨carried, rest⟩

/-- **The looks linger's connection tells of a table's first look and frame**: one at a live
terminal, with its grid, its edit of none before it and writes serve-table 2 admits. -/
theorem told_first {S : Type} {live : S → Prop} {feed : S → List UInt8 → S}
    {resize : S → Nat → Nat → S} {quiesce : S → S} {grid : S → Table.Grid}
    {history : Option S → S → Table.Edit}
    {clips : List (Option Terminal.Mediation.Clip) → Log (Option Terminal.Mediation.Clip)}
    (look : Table.Look) (v : S) (vs : List S) (c : List (Option Terminal.Mediation.Clip))
    (cs : List (List (Option Terminal.Mediation.Clip))) (more : List Event) (hv : live v)
    (hgrid : look.grid = grid v)
    (hpassed : look.passed = { history := history none v, clips := clips c })
    (admitted : ∀ clip, some clip ∈ c → Table.Clip.Admitted clip)
    (rest :
      Table.Told live feed resize quiesce grid history clips State.watching step (.integer 2)
        (some v) (toldRec look) more vs cs) :
    Table.Told live feed resize quiesce grid history clips State.watching step (.integer 2) none
      State.init
      ((cleanHandshake ++ [tableLine]) ++
        (.tabled (.integer 2) look :: .flush (.integer 2) :: more))
      (v :: vs) (c :: cs) := by
  refine Table.Told.lines _ _ _ _ _ _ (prefix_unlooked _) ?_
  rw [reach_tablingRec]
  refine
    Table.Told.looked (look_tabled look) hv hgrid
      (by
        rw [ite_self]; exact hpassed)
      (fun u h => by
        rw [ite_self] at h; cases h)
      admitted ?_
  rw [step_first]
  exact
    Table.Told.unlooked rfl
      (by
        rw [step_firstFlush]; exact rest)

/-- **The looks linger's connection tells of a table's second look and frame**: one at a live
terminal the first's steps to, with its grid, its edit since the first and writes serve-table 2
admits. -/
theorem told_second {S : Type} {live : S → Prop} {feed : S → List UInt8 → S}
    {resize : S → Nat → Nat → S} {quiesce : S → S} {grid : S → Table.Grid}
    {history : Option S → S → Table.Edit}
    {clips : List (Option Terminal.Mediation.Clip) → Log (Option Terminal.Mediation.Clip)}
    (look look' : Table.Look) (v v' : S) (c' : List (Option Terminal.Mediation.Clip))
    (hv' : live v') (hgrid' : look'.grid = grid v')
    (hpassed' : look'.passed = { history := history (some v) v', clips := clips c' })
    (steps : Terminal.Vt.Steps feed resize quiesce v v')
    (admitted' : ∀ clip, some clip ∈ c' → Table.Clip.Admitted clip) :
    Table.Told live feed resize quiesce grid history clips State.watching step (.integer 2) (some v)
      (toldRec look) [.tabled (.integer 2) look', .flush (.integer 2)] [v'] [c'] := by
  have opened : (State.watching (toldRec look) (.integer 2)).any Watch.opened = true := rfl
  refine
    Table.Told.looked (look_tabled look') hv' hgrid'
      (by
        simp only [opened, Bool.not_true, Bool.or_false, Bool.false_eq_true, ite_false]
        exact hpassed')
      (fun u h => by
        simp only [opened, Bool.not_true, Bool.or_false, Bool.false_eq_true, ite_false] at h
        cases h
        exact steps)
      admitted' ?_
  rw [step_second]
  exact Table.Told.unlooked rfl trivial

/-- **A table that sends exactly carries what passed since its first frame in its second**, when
its grids differ or something passed: what waited joined to the second look's edit since the first
and its writes. -/
theorem sent_second {S : Type} {scrollback : S → List Terminal.Vt.Row}
    {pushes takes erases : S → Nat} {runs : Terminal.Vt.Row → List Table.Span}
    (look look' : Table.Look) (v v' : S) (P : Table.Passed) (copy : List (Option (List Table.Span)))
    (read : List (Option (Option Terminal.Mediation.Clip)))
    (said c' : List (Option Terminal.Mediation.Clip))
    (sends :
      (Table.Grid.held (some look.grid) look'.grid &&
          ((Table.Passed.join {} look.passed).flushed.join look'.passed).isEmpty) =
        false)
    (h :
      Table.Sent scrollback pushes takes erases runs State.watching step (.integer 2) (some v) P
        copy read said (toldRec look) [.tabled (.integer 2) look', .flush (.integer 2)] [v'] [c']) :
    (Table.Passed.join {} look.passed).flushed.join look'.passed =
      P.join
        { history := Table.Edit.of runs scrollback pushes takes erases (some v) v',
          clips := Table.clipLog c' } := by
  have second :=
    Table.Sent.looked (look_tabled look')
      (by
        rw [step_second]; rfl)
      h
  have opened : (State.watching (toldRec look) (.integer 2)).any Watch.opened = true := rfl
  simp only [opened, step_second, ite_true, Bool.not_true, Bool.or_false, Bool.false_eq_true,
    ite_false] at second
  exact
    (Table.Sent.frame rfl
        (by
          rw [step_secondFlush look look' sends]; exact changed_single _ _ _)
        second).1

/-! ## Terminals of one cell and their looks -/

/-- A terminal of one cell. -/
def cellVt : Terminal.Vt.Vt := Terminal.ops.init 1 1

/-- `cellVt` after a line feed, which pushes its row onto its history. -/
def fedVt : Terminal.Vt.Vt := Terminal.ops.feed cellVt [0x0A]

/-- `fedVt` two rows high, which takes its history's row back onto its screen. -/
def tallVt : Terminal.Vt.Vt := Terminal.ops.resize fedVt 1 2

/-- `cellVt` after ED 3, which erases its history. -/
def erasedVt : Terminal.Vt.Vt := Terminal.ops.feed cellVt Terminal.Vt.Ref.eraseSaved

/-- `cellVt` after 1001 line feeds, whose history holds 1001 rows. -/
def fullVt : Terminal.Vt.Vt := Terminal.ops.feed cellVt (List.replicate 1001 0x0A)

/-- `cellVt` is live. -/
theorem cellVt_live :
    Terminal.Vt.Live Terminal.ops.init Terminal.ops.feed Terminal.ops.resize Terminal.ops.quiesce
      Terminal.ops.Decodable cellVt := .init 1 1

/-- `fedVt` is live. -/
theorem fedVt_live :
    Terminal.Vt.Live Terminal.ops.init Terminal.ops.feed Terminal.ops.resize Terminal.ops.quiesce
      Terminal.ops.Decodable fedVt := .feed cellVt_live [0x0A]

/-- `tallVt` is live. -/
theorem tallVt_live :
    Terminal.Vt.Live Terminal.ops.init Terminal.ops.feed Terminal.ops.resize Terminal.ops.quiesce
      Terminal.ops.Decodable tallVt := .resize fedVt_live 1 2

/-- `erasedVt` is live. -/
theorem erasedVt_live :
    Terminal.Vt.Live Terminal.ops.init Terminal.ops.feed Terminal.ops.resize Terminal.ops.quiesce
      Terminal.ops.Decodable erasedVt := .feed cellVt_live Terminal.Vt.Ref.eraseSaved

/-- `fullVt` is live. -/
theorem fullVt_live :
    Terminal.Vt.Live Terminal.ops.init Terminal.ops.feed Terminal.ops.resize Terminal.ops.quiesce
      Terminal.ops.Decodable fullVt := .feed cellVt_live (List.replicate 1001 0x0A)

/-- `fedVt` steps to `tallVt`. -/
theorem tallVt_steps :
    Terminal.Vt.Steps Terminal.ops.feed Terminal.ops.resize Terminal.ops.quiesce fedVt tallVt :=
  .resize .refl 1 2

/-- `cellVt` steps to `erasedVt`. -/
theorem erasedVt_steps :
    Terminal.Vt.Steps Terminal.ops.feed Terminal.ops.resize Terminal.ops.quiesce cellVt erasedVt :=
  .feed .refl Terminal.Vt.Ref.eraseSaved

/-- **`fullVt`'s history holds 1001 rows.** -/
theorem fullVt_length : (Terminal.ops.scrollback fullVt).length = 1001 := by
  obtain ⟨E, hE⟩ := Terminal.Vt.feed_lineFeeds_cell 1001
  have same : fullVt = (Terminal.Vt.Vt.init 1 1).feed (List.replicate 1001 0x0A) := by
    unfold fullVt cellVt
    dsimp only [Terminal.ops]
  rw [same, hE]
  dsimp only [Terminal.ops, Terminal.Vt.Vt.scrollback]
  rw [Terminal.Vt.ring_toList_length, Terminal.Vt.ring_size_pushAll _ _ (Nat.zero_le _),
    List.length_replicate]
  rfl

/-- A clipboard write of the selection `c`. -/
def clip0 : Terminal.Mediation.Clip := { selection := "c", data := "a" }

/-- serve-table 2 admits `clip0`. -/
theorem clip0_admitted : ∀ clip, some clip ∈ [some clip0] → Table.Clip.Admitted clip := by
  intro clip mem
  simp only [List.mem_singleton, Option.some.injEq] at mem
  subst mem
  unfold Table.Clip.Admitted
  decide +kernel

/-- The look a screener `Sc` gives of the terminal `v` with the writes `c`, with none before it. -/
def firstLook {V : Type} (Sc : Screener V) (v : V) (c : List (Option Terminal.Mediation.Clip)) :
    Table.Look :=
  { grid := Sc.grid v, passed := { history := Sc.history none v, clips := Sc.clips c } }

/-- The look a screener `Sc` gives of the terminal `v` with the writes `c`, the look before at the
terminal `u`. -/
def nextLook {V : Type} (Sc : Screener V) (u v : V) (c : List (Option Terminal.Mediation.Clip)) :
    Table.Look :=
  { grid := Sc.grid v, passed := { history := Sc.history (some u) v, clips := Sc.clips c } }

/-- **A first look of a dropless screener at a history of 1001 rows** carries an edit that counts
none of the rows it dropped, where the reference's counts the one it dropped. -/
theorem dropless_differs {V : Type} (T : Terminal.Ops V) (v : V)
    (length : (T.scrollback v).length = 1001) :
    (Table.Passed.join {} (firstLook (Screener.dropless T) v []).passed).history.rows.dropped ≠
      (({} : Table.Passed).join
          {
            history :=
              Table.Edit.of (Screener.dropless T).runs T.scrollback T.pushes T.takes T.erases none
                v,
            clips := Table.clipLog [] }).history.rows.dropped := by
  simp [firstLook, Screener.dropless, Screener.reference, Table.Edit.of, Table.Passed.join,
    Table.Edit.join, Table.Edit.normal, Table.Edit.between, Log.keep, length, historyCap,
    Table.lengthCap]

/-! ## The kills of `table_history` -/

/-- **A screener whose edits drop none of the rows a pane holds** tells a resize that took a row
back as an edit that drops none, which is not what passed. -/
theorem Table.Sent.rejects_backless :
    ¬∀ (evs : List Event) (key : Id) (states : List Terminal.Vt.Vt)
        (told : List (List (Option Terminal.Mediation.Clip))),
        (∃ ev ∈ evs, (ev.look? key).isSome) →
          Table.Told.of Terminal.ops (Screener.backless screen) impl key evs states told →
          Table.Sent.of Terminal.ops (Screener.backless screen) impl key evs states told := by
  intro h
  have sent :=
    h
      ((cleanHandshake ++ [tableLine]) ++
        [Event.tabled (.integer 2) (firstLook (Screener.backless screen) fedVt []),
          Event.flush (.integer 2),
          Event.tabled (.integer 2) (nextLook (Screener.backless screen) fedVt tallVt []),
          Event.flush (.integer 2)])
      (.integer 2) [fedVt, tallVt] [[], []]
      ⟨Event.tabled (.integer 2) (firstLook (Screener.backless screen) fedVt []),
        List.mem_append_right _ (List.mem_cons_self ..), rfl⟩
      (told_first _ fedVt [tallVt] [] [[]] _ fedVt_live (by rfl) (by rfl) (fun _ h => by cases h)
        (told_second _ _ fedVt tallVt [] tallVt_live (by rfl) (by rfl) tallVt_steps fun _ h => by
          cases h))
  obtain ⟨-, rest⟩ := sent_first _ _ _ _ _ _ sent
  have same := sent_second _ _ _ _ _ _ _ _ _ (by decide +kernel) rest
  exact absurd (congrArg (fun p : Table.Passed => p.history.back) same) (by decide +kernel)

/-- **A screener whose edit of a first look keeps what a pane holds** tells a table's first look
as an edit that erases nothing, which is not what passed. -/
theorem Table.Sent.rejects_eraseless :
    ¬∀ (evs : List Event) (key : Id) (states : List Terminal.Vt.Vt)
        (told : List (List (Option Terminal.Mediation.Clip))),
        (∃ ev ∈ evs, (ev.look? key).isSome) →
          Table.Told.of Terminal.ops (Screener.eraseless Terminal.ops) impl key evs states told →
          Table.Sent.of Terminal.ops (Screener.eraseless Terminal.ops) impl key evs states
            told := by
  intro h
  have sent :=
    h
      ((cleanHandshake ++ [tableLine]) ++
        [Event.tabled (.integer 2) (firstLook (Screener.eraseless Terminal.ops) cellVt []),
          Event.flush (.integer 2)])
      (.integer 2) [cellVt] [[]]
      ⟨Event.tabled (.integer 2) (firstLook (Screener.eraseless Terminal.ops) cellVt []),
        List.mem_append_right _ (List.mem_cons_self ..), rfl⟩
      (told_first _ cellVt [] [] [] [] cellVt_live (by rfl) (by rfl) (fun _ h => by cases h)
        trivial)
  have same := (sent_first _ _ _ _ _ [] sent).1
  exact absurd (congrArg (fun p : Table.Passed => p.history.erase) same) (by decide +kernel)

/-- **A screener whose edits erase exactly at a first look** tells an erasure of the history after
it as an edit that erases nothing, which is not what passed; the write the second look carries
sends its frame. -/
theorem Table.Sent.rejects_eraseOnce :
    ¬∀ (evs : List Event) (key : Id) (states : List Terminal.Vt.Vt)
        (told : List (List (Option Terminal.Mediation.Clip))),
        (∃ ev ∈ evs, (ev.look? key).isSome) →
          Table.Told.of Terminal.ops (Screener.eraseOnce Terminal.ops) impl key evs states told →
          Table.Sent.of Terminal.ops (Screener.eraseOnce Terminal.ops) impl key evs states
            told := by
  intro h
  have sent :=
    h
      ((cleanHandshake ++ [tableLine]) ++
        [Event.tabled (.integer 2) (firstLook (Screener.eraseOnce Terminal.ops) cellVt []),
          Event.flush (.integer 2),
          Event.tabled (.integer 2)
            (nextLook (Screener.eraseOnce Terminal.ops) cellVt erasedVt [some clip0]),
          Event.flush (.integer 2)])
      (.integer 2) [cellVt, erasedVt] [[], [some clip0]]
      ⟨Event.tabled (.integer 2) (firstLook (Screener.eraseOnce Terminal.ops) cellVt []),
        List.mem_append_right _ (List.mem_cons_self ..), rfl⟩
      (told_first _ cellVt [erasedVt] [] [[some clip0]] _ cellVt_live (by rfl) (by rfl)
        (fun _ h => by cases h)
        (told_second _ _ cellVt erasedVt [some clip0] erasedVt_live (by rfl) (by rfl) erasedVt_steps
          clip0_admitted))
  obtain ⟨-, rest⟩ := sent_first _ _ _ _ _ _ sent
  have same := sent_second _ _ _ _ _ _ _ _ _ (by decide +kernel) rest
  exact absurd (congrArg (fun p : Table.Passed => p.history.erase) same) (by decide +kernel)

/-- **A screener whose edits count none of the rows they drop** tells a first look at a history of
1001 rows as an edit that drops none of them, which is not what passed. -/
theorem Table.Sent.rejects_dropless :
    ¬∀ (evs : List Event) (key : Id) (states : List Terminal.Vt.Vt)
        (told : List (List (Option Terminal.Mediation.Clip))),
        (∃ ev ∈ evs, (ev.look? key).isSome) →
          Table.Told.of Terminal.ops (Screener.dropless Terminal.ops) impl key evs states told →
          Table.Sent.of Terminal.ops (Screener.dropless Terminal.ops) impl key evs states told := by
  intro h
  have sent :=
    h
      ((cleanHandshake ++ [tableLine]) ++
        [Event.tabled (.integer 2) (firstLook (Screener.dropless Terminal.ops) fullVt []),
          Event.flush (.integer 2)])
      (.integer 2) [fullVt] [[]]
      ⟨Event.tabled (.integer 2) (firstLook (Screener.dropless Terminal.ops) fullVt []),
        List.mem_append_right _ (List.mem_cons_self ..), rfl⟩
      (told_first _ fullVt [] [] [] [] fullVt_live (by rfl) (by rfl) (fun _ h => by cases h)
        trivial)
  have same := (sent_first _ _ _ _ _ [] sent).1
  exact
    absurd (congrArg (fun p : Table.Passed => p.history.rows.dropped) same)
      (dropless_differs Terminal.ops fullVt fullVt_length)

/-- **A screener that keeps none of the clipboard writes** tells a first look of a write as one of
none, which is not what passed. -/
theorem Table.Sent.rejects_clipless :
    ¬∀ (evs : List Event) (key : Id) (states : List Terminal.Vt.Vt)
        (told : List (List (Option Terminal.Mediation.Clip))),
        (∃ ev ∈ evs, (ev.look? key).isSome) →
          Table.Told.of Terminal.ops (Screener.clipless screen) impl key evs states told →
          Table.Sent.of Terminal.ops (Screener.clipless screen) impl key evs states told := by
  intro h
  have sent :=
    h
      ((cleanHandshake ++ [tableLine]) ++
        [Event.tabled (.integer 2) (firstLook (Screener.clipless screen) cellVt [some clip0]),
          Event.flush (.integer 2)])
      (.integer 2) [cellVt] [[some clip0]]
      ⟨Event.tabled (.integer 2) (firstLook (Screener.clipless screen) cellVt [some clip0]),
        List.mem_append_right _ (List.mem_cons_self ..), rfl⟩
      (told_first _ cellVt [] [some clip0] [] [] cellVt_live (by rfl) (by rfl) clip0_admitted
        trivial)
  have same := (sent_first _ _ _ _ _ [] sent).1
  exact absurd (congrArg (fun p : Table.Passed => p.clips.tail.length) same) (by decide +kernel)

/-- **Linger's connection tells a table looks**: its first look and frame, of a terminal of one
cell. -/
theorem Table.Told.applies :
    ∃ (evs : List Event) (key : Id) (states : List Terminal.Vt.Vt) (told :
      List (List (Option Terminal.Mediation.Clip))) (_ : ∃ ev ∈ evs, (ev.look? key).isSome),
      Table.Told.of Terminal.ops screen impl key evs states told :=
  ⟨(cleanHandshake ++ [tableLine]) ++
      [Event.tabled (.integer 2) (firstLook screen cellVt []), Event.flush (.integer 2)],
    .integer 2, [cellVt], [[]],
    ⟨Event.tabled (.integer 2) (firstLook screen cellVt []),
      List.mem_append_right _ (List.mem_cons_self ..), rfl⟩,
    told_first _ cellVt [] [] [] [] cellVt_live (by rfl) (by rfl) (fun _ h => by cases h) trivial⟩

/-! ## A remote table, event by event -/

section Remote

variable {σ D : Type}
  {tableRelay : Id → Option Table.Grid → Value → Option Table.Look × List Session.Wire.Msg}
  {watching : σ → Id → Option (Watch D)} {step' : σ → Event → σ × List Effect} {key : Id}
  {held : Option Table.Grid} {pending : Table.Passed} {s : σ} {ev : Event} {evs : List Event}
  {frames : List Table.Frame}

/-- An event that is no look at the table tells it as the events after it do. -/
theorem Table.Relayed.unlooked (unlooked : ev.look? key = none)
    (rest : Table.Relayed tableRelay step' key held (step' s ev).1 evs frames) :
    Table.Relayed tableRelay step' key held s (ev :: evs) frames := by
  simp only [Table.Relayed, unlooked]
  exact rest

/-- A look at the table that is the one linger takes of its host's frame tells it as the events
after it do, of the frames after it. -/
theorem Table.Relayed.looked {look : Table.Look} {parted : Bool} {f : Table.Frame}
    {fs : List Table.Frame} (looked : ev.look? key = some (look, parted))
    (relay :
      (tableRelay (.integer 2) held
            (notification "session/table/changed" (Table.update (.integer 2) f none))).1 =
        some look)
    (rest : Table.Relayed tableRelay step' key (some look.grid) (step' s ev).1 evs fs) :
    Table.Relayed tableRelay step' key held s (ev :: evs) (f :: fs) := by
  simp only [Table.Relayed, looked]
  exact ⟨relay, rest⟩

/-- Events that are no look at the table tell it as the events after them do, from the state they
reach. -/
theorem Table.Relayed.lines :
    ∀ (evs : List Event) (held : Option Table.Grid) (s : σ) (more : List Event)
      (frames : List Table.Frame),
      (∀ ev ∈ evs, ev.look? key = none) →
        Table.Relayed tableRelay step' key held (reach s step' evs) more frames →
        Table.Relayed tableRelay step' key held s (evs ++ more) frames
  | [], _, _, _, _ => fun _ h => h
  | ev :: evs, held, s, more, frames => fun unlooked h =>
    Table.Relayed.unlooked (unlooked ev (List.mem_cons_self ..))
      (Table.Relayed.lines evs held (step' s ev).1 more frames
        (fun e m => unlooked e (List.mem_cons_of_mem _ m)) h)

/-- A remote table that sends its host's frames joined sends them so after an event that is no
look and sends none of its frames, with what passed as it was. -/
theorem Table.Joined.quiet (unlooked : ev.look? key = none)
    (quiet : Table.changed key (step' s ev).2 = [])
    (h : Table.Joined watching step' key pending s (ev :: evs) frames) :
    Table.Joined watching step' key pending (step' s ev).1 evs frames := by
  simp only [Table.Joined, unlooked, quiet, List.isEmpty_nil, ite_true] at h
  exact h.2

/-- **A frame a remote table that sends its host's frames joined sends carries what passed**,
after which only the history's length passes. -/
theorem Table.Joined.frame (unlooked : ev.look? key = none) {f : Table.Frame}
    {closed : Option Result}
    (sends : Table.changed key (step' s ev).2 = [Table.update key f closed])
    (h : Table.Joined watching step' key pending s (ev :: evs) frames) :
    f.passed = pending ∧
      Table.Joined watching step' key pending.flushed (step' s ev).1 evs frames := by
  simp only [Table.Joined, unlooked, sends, List.isEmpty_cons, Bool.false_eq_true, ite_false] at h
  obtain ⟨first, rest⟩ := h
  refine ⟨?_, rest⟩
  rcases first with nil | ⟨f', closed', same, carried⟩
  · cases nil
  · exact
      (Table.passed_of_written (Table.update_writtenIn key f closed)
            (by
              rw [(List.cons.inj same).1]; exact Table.update_writtenIn key f' closed')).trans
        carried

/-- A remote table that sends its host's frames joined sends them so after a look at it that sends
none of its frames, what passed then joining what passed at the host's frame, none before the look
when its watch is not open. -/
theorem Table.Joined.looked {look : Table.Look} {parted : Bool} {f : Table.Frame}
    {fs : List Table.Frame} (looked : ev.look? key = some (look, parted))
    (quiet : Table.changed key (step' s ev).2 = [])
    (h : Table.Joined watching step' key pending s (ev :: evs) (f :: fs)) :
    Table.Joined watching step' key
      ((if (watching s key).any Watch.opened then pending else {}).join f.passed) (step' s ev).1 evs
      fs := by
  simp only [Table.Joined, looked, quiet, List.isEmpty_nil, ite_true] at h
  exact h.2

end Remote

/-- A remote table that sends its host's frames joined sends them so after lines, from the state
they reach, at a connection that steps each line as linger's does. -/
theorem Table.Joined.lines {step' : State → Event → State × List Effect} {key : Id}
    (agree : ∀ s r, step' s (.received r) = step s (.received r)) :
    ∀ (evs : List Event) (pending : Table.Passed) (s : State) (more : List Event)
      (frames : List Table.Frame),
      (∀ ev ∈ evs, ∃ r, ev = .received r) →
        Table.Joined State.watching step' key pending s (evs ++ more) frames →
        Table.Joined State.watching step' key pending (reach s step' evs) more frames
  | [], _, _, _, _ => fun _ h => h
  | ev :: evs, pending, s, more, frames => fun lines h => by
    obtain ⟨r, rfl⟩ := lines ev (List.mem_cons_self ..)
    exact
      Table.Joined.lines agree evs pending (step' s (.received r)).1 more frames
        (fun e m => lines e (List.mem_cons_of_mem _ m))
        (Table.Joined.quiet rfl
          (by
            rw [agree]; exact changed_received s r key)
          h)

/-- A connection that steps each line as linger's does reaches the state linger's reaches after
lines. -/
theorem reach_lines {step' : State → Event → State × List Effect}
    (agree : ∀ s r, step' s (.received r) = step s (.received r)) :
    ∀ (evs : List Event) (s : State),
      (∀ ev ∈ evs, ∃ r, ev = .received r) → reach s step' evs = reach s step evs
  | [], _, _ => rfl
  | ev :: evs, s, lines => by
    obtain ⟨r, rfl⟩ := lines ev (List.mem_cons_self ..)
    show reach (step' s (.received r)).1 step' evs = reach (step s (.received r)).1 step evs
    rw [agree]
    exact reach_lines agree evs _ fun e m => lines e (List.mem_cons_of_mem _ m)

/-- **A remote table that sends its host's frames joined carries what passed at the host's first
frame in its first**, at a connection that steps each line and a free writer as linger's does, and
a first look as linger's steps another. -/
theorem joined_first {step' : State → Event → State × List Effect}
    (agree : ∀ s r, step' s (.received r) = step s (.received r)) (look look' : Table.Look)
    (hstep :
      step' tablingRec (Event.tabled (.integer 2) look) =
        step tablingRec (Event.tabled (.integer 2) look'))
    (hflush : ∀ s, step' s (Event.flush (.integer 2)) = step s (Event.flush (.integer 2)))
    (f : Table.Frame) (fs : List Table.Frame) (more : List Event)
    (h :
      Table.Joined State.watching step' (.integer 2) {} State.init
        ((cleanHandshake ++ [tableLine]) ++
          (Event.tabled (.integer 2) look :: Event.flush (.integer 2) :: more))
        (f :: fs)) :
    Table.Passed.join {} look'.passed = ({} : Table.Passed).join f.passed := by
  have lined := Table.Joined.lines agree _ {} State.init _ _ prefix_lines h
  rw [reach_lines agree _ _ prefix_lines, reach_tablingRec] at lined
  have first :=
    Table.Joined.looked (look_tabled look)
      (by
        rw [hstep, step_first]; rfl)
      lined
  have closed : (State.watching tablingRec (.integer 2)).any Watch.opened = false := rfl
  simp only [hstep, step_first, closed, Bool.false_eq_true, ite_false] at first
  exact
    (Table.Joined.frame rfl
        (by
          rw [hflush, step_firstFlush]; exact changed_single _ _ _)
        first).1

/-- A host's first frame of a blank cell at which the history was erased. -/
def erasingFrame : Table.Frame :=
  ⟨1, 1, 1, [], ⟨0, 0, false⟩, "", {}, { history := { erase := true } }⟩

/-- serve-table 2 admits `erasingFrame`. -/
theorem erasingFrame_admitted : Table.Admits erasingFrame := by
  unfold Table.Admits erasingFrame
  simp [Terminal.Vt.Ref.Tracking]

/-- The look linger takes of `erasingFrame`. -/
def erasingLook : Table.Look :=
  { grid := Table.Grid.apply none erasingFrame, passed := erasingFrame.passed }

/-- `erasingLook` as if nothing passed. -/
def bareLook : Table.Look := { grid := Table.Grid.apply none erasingFrame }

/-- **Linger takes `erasingFrame` as `erasingLook`**, of a subscriber that holds no grid. -/
theorem relay_erasing :
    (remote.tableRelay (.integer 2) none
          (notification "session/table/changed" (Table.update (.integer 2) erasingFrame none))).1 =
      some erasingLook := by
  rw [remote_tableRelay,
    (Remote.tables (.integer 2)).1 none _ _ erasingFrame (Table.update_notification _ _ none)
      (Table.update_subscription _ _ none) erasingFrame_admitted (Table.update_writtenIn _ _ none)]
  rfl

/-- A remote client that takes nothing of what passed at a host's frame takes `erasingFrame` as
`bareLook`. -/
theorem relay_bare :
    ((RemoteClient.passless remote).tableRelay (.integer 2) none
          (notification "session/table/changed" (Table.update (.integer 2) erasingFrame none))).1 =
      some bareLook := by
  show
    ((remote.tableRelay (.integer 2) none
            (notification "session/table/changed"
              (Table.update (.integer 2) erasingFrame none))).1.map
        fun look => { look with passed := {} }) =
      _
  rw [relay_erasing]
  rfl

/-- **The looks a connection that steps each line as linger's does tells a remote table** of
`erasingFrame`: the look a client takes of it, then a free writer. -/
theorem relayed_one {step' : State → Event → State × List Effect}
    (agree : ∀ s r, step' s (.received r) = step s (.received r))
    {tableRelay : Id → Option Table.Grid → Value → Option Table.Look × List Session.Wire.Msg}
    (look : Table.Look)
    (relay :
      (tableRelay (.integer 2) none
            (notification "session/table/changed"
              (Table.update (.integer 2) erasingFrame none))).1 =
        some look) :
    Table.Relayed tableRelay step' (.integer 2) none State.init
      ((cleanHandshake ++ [tableLine]) ++
        [Event.tabled (.integer 2) look, Event.flush (.integer 2)])
      [erasingFrame] := by
  refine Table.Relayed.lines _ _ _ _ _ (prefix_unlooked _) ?_
  rw [reach_lines agree _ _ prefix_lines, reach_tablingRec]
  exact Table.Relayed.looked (look_tabled look) relay (Table.Relayed.unlooked rfl trivial)

/-! ## The kills of `remote_table_joined` -/

/-- **A connection that takes each look as one at which nothing passed** sends a remote table's
first frame of a host's erasure as one that erases nothing. -/
theorem Table.Joined.rejects_passless :
    ¬∀ (evs : List Event) (key : Id) (frames : List Table.Frame),
        (∃ ev ∈ evs, (ev.look? key).isSome) →
          Table.Relayed.of remote (Machine.passless impl) key evs frames →
          Table.Joined.of (Machine.passless impl) key evs frames := by
  intro h
  have joined :=
    h
      ((cleanHandshake ++ [tableLine]) ++
        [Event.tabled (.integer 2) erasingLook, Event.flush (.integer 2)])
      (.integer 2) [erasingFrame]
      ⟨Event.tabled (.integer 2) erasingLook, List.mem_append_right _ (List.mem_cons_self ..), rfl⟩
      (relayed_one (step' := passless step) (fun _ _ => rfl) erasingLook relay_erasing)
  have same :=
    joined_first (step' := passless step) (fun _ _ => rfl) erasingLook bareLook rfl (fun _ => rfl)
      erasingFrame [] [] joined
  exact absurd (congrArg (fun p : Table.Passed => p.history.erase) same) (by decide +kernel)

/-- **A remote client that takes nothing of what passed at a host's frame** has a remote table's
first frame of a host's erasure sent as one that erases nothing. -/
theorem Table.Joined.rejects_remotePassless :
    ¬∀ (evs : List Event) (key : Id) (frames : List Table.Frame),
        (∃ ev ∈ evs, (ev.look? key).isSome) →
          Table.Relayed.of (RemoteClient.passless remote) impl key evs frames →
          Table.Joined.of impl key evs frames := by
  intro h
  have joined :=
    h
      ((cleanHandshake ++ [tableLine]) ++
        [Event.tabled (.integer 2) bareLook, Event.flush (.integer 2)])
      (.integer 2) [erasingFrame]
      ⟨Event.tabled (.integer 2) bareLook, List.mem_append_right _ (List.mem_cons_self ..), rfl⟩
      (relayed_one (step' := step) (fun _ _ => rfl) bareLook relay_bare)
  have same :=
    joined_first (step' := step) (fun _ _ => rfl) bareLook bareLook rfl (fun _ => rfl) erasingFrame
      [] [] joined
  exact absurd (congrArg (fun p : Table.Passed => p.history.erase) same) (by decide +kernel)

/-- **Linger's connection tells a remote table looks**: the look it takes of a host's first frame,
then a free writer. -/
theorem Table.Relayed.applies :
    ∃ (evs : List Event) (key : Id) (frames : List Table.Frame) (_ :
      ∃ ev ∈ evs, (ev.look? key).isSome), Table.Relayed.of remote impl key evs frames :=
  ⟨(cleanHandshake ++ [tableLine]) ++
      [Event.tabled (.integer 2) erasingLook, Event.flush (.integer 2)],
    .integer 2, [erasingFrame],
    ⟨Event.tabled (.integer 2) erasingLook, List.mem_append_right _ (List.mem_cons_self ..), rfl⟩,
    relayed_one (step' := step) (fun _ _ => rfl) erasingLook relay_erasing⟩

end Linger.App.Serve
