module

public import Linger.App.CoreSpec.Serve
import all Linger.App.CoreSpec
import all Linger.App.CoreCode.Serve
import all Linger.App.CoreCode.RemoteClient
import all Linger.App.Proofs.Serve
import Linger.App.Proofs.Readers
import all Linger.Session.CoreCode.Wire

/-! # A remote table shows exactly the frames its host's `serve` sends

linger reads a frame of a host's table back exactly: `Table.Frame.read?` reads params as a frame
just when serve-table 1 admits the frame and its members, as `Table.Frame.json` writes them, are the
params', whatever other members they hold, each part read back as the integer, the array or the
scalar its JSON is. So what linger takes of a host's table (`Remote.tableRelay`) meets
`Remote.Tables`, and of a given relay no other table relay does (`Remote.Tables.unique`). -/

namespace Linger.App.Serve

open ExactJSON (Value)

namespace Table

/-! ## The parts of a frame, read back -/

/-- A count reads back as the integer it is, and nothing else does. -/
theorem count?_eq_some (v : Value) (n : Nat) : count? v = some n ↔ v = .integer n := by
  cases v with
  | integer i =>
    simp only [count?, Value.integer.injEq]
    split
    · simp only [Option.some.injEq]
      omega
    · simp only [reduceCtorEq, false_iff]
      omega
  | _ => simp [count?]

/-- A count's integer reads back as the count. -/
theorem count?_integer (n : Nat) : count? (.integer n) = some n := (count?_eq_some _ _).mpr rfl

/-- A byte reads back as the integer it is, and nothing else does. -/
theorem byte?_eq_some (v : Value) (b : UInt8) : byte? v = some b ↔ v = .integer b.toNat := by
  unfold byte?
  constructor
  · intro h
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨n, hn, hb⟩ := h
    rw [count?_eq_some] at hn
    subst hn
    split at hb
    · cases hb
      simp only [Value.integer.injEq]
      simp [Nat.toUInt8]
      omega
    · cases hb
  · intro h
    subst h
    rw [count?_integer]
    simp [UInt8.toNat_lt_size b]

/-- A scalar reads back as the integer its number is, and nothing else does. -/
theorem scalar?_eq_some (v : Value) (c : Char) : scalar? v = some c ↔ v = .integer c.toNat := by
  unfold scalar?
  constructor
  · intro h
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨n, hn, hc⟩ := h
    rw [count?_eq_some] at hn
    subst hn
    split at hc
    · cases hc
      simp [Char.ofNatAux, Char.toNat]
    · cases hc
  · intro h
    subst h
    rw [count?_integer]
    simp only [Option.bind_some]
    split
    · exact congrArg some (Char.ext rfl)
    · rename_i invalid
      exact absurd c.valid invalid

/-- A list read item by item, by a reader that reads exactly what `j` writes of the items `P` holds
of, reads back as exactly the items whose writing it is and of which `P` holds. -/
theorem mapM_eq_some {α β : Type} {r : α → Option β} {j : β → α} {P : β → Prop}
    (h : ∀ v x, r v = some x ↔ v = j x ∧ P x) :
    ∀ (l : List α) (xs : List β), l.mapM r = some xs ↔ l = xs.map j ∧ ∀ x ∈ xs, P x
  | [], [] => by simp
  | [], _ :: _ => by simp
  | v :: l, [] => by simp [List.mapM_cons, Option.bind_eq_some_iff]
  | v :: l, x :: xs => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, List.cons.injEq, List.map_cons, List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨y, hy, ys, hys, rfl, rfl⟩
      have := (h v y).mp hy
      have := (mapM_eq_some h l ys).mp hys
      grind
    · rintro ⟨⟨rfl, rfl⟩, px, pxs⟩
      exact ⟨x, (h _ _).mpr ⟨rfl, px⟩, xs, (mapM_eq_some h _ _).mpr ⟨rfl, pxs⟩, rfl, rfl⟩

/-- Scalars read back as exactly the characters whose numbers they are. -/
theorem scalars?_eq_some (l : List Value) (cs : List Char) :
    l.mapM scalar? = some cs ↔ l = cs.map fun ch => Value.integer ch.toNat := by
  rw [mapM_eq_some (P := fun _ => True) (j := fun ch => Value.integer ch.toNat)
      (fun v x => by
        rw [scalar?_eq_some]; simp)]
  simp

/-- A colour reads back as exactly the colour whose JSON it is. -/
theorem Color.read?_eq_some (v : Value) (c : Color) : Color.read? v = some c ↔ v = c.json := by
  constructor
  · intro h
    unfold Color.read? at h
    split at h
    · cases h
      rfl
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, byte?_eq_some,
        Option.some.injEq] at h
      obtain ⟨r, rfl, g, rfl, b, rfl, rfl⟩ := h
      rfl
    · rw [Option.map_eq_some_iff] at h
      obtain ⟨b, hb, rfl⟩ := h
      exact (byte?_eq_some _ _).mp hb
  · rintro rfl
    cases c with
    | own => rfl
    | index i =>
      unfold Color.json Color.read?
      simp [(byte?_eq_some _ i).mpr rfl]
    | rgb r g b =>
      simp [Color.json, Color.read?, (byte?_eq_some _ r).mpr rfl, (byte?_eq_some _ g).mpr rfl,
        (byte?_eq_some _ b).mpr rfl]

/-- A pen reads back as exactly the pen whose JSON it is, of attributes at most 63. -/
theorem Pen.read?_eq_some (v : Value) (p : Pen) :
    Pen.read? v = some p ↔ v = p.json ∧ p.attrs ≤ 63 := by
  constructor
  · intro h
    unfold Pen.read? at h
    split at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Color.read?_eq_some,
        count?_eq_some] at h
      obtain ⟨fg, rfl, bg, rfl, a, rfl, h⟩ := h
      split at h
      · cases h
        exact ⟨rfl, ‹_›⟩
      · cases h
    · cases h
  · rintro ⟨rfl, le⟩
    simp [Pen.json, Pen.read?, (Color.read?_eq_some _ _).mpr rfl, count?_integer, le]

/-- A cell reads back as exactly the cell whose JSON it is, one serve-table 1 admits. -/
theorem Cell.read?_eq_some (v : Value) (c : Cell) :
    Cell.read? v = some c ↔ v = c.json ∧ Cell.Admitted c := by
  constructor
  · intro h
    unfold Cell.read? at h
    split at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, count?_eq_some,
        scalars?_eq_some] at h
      obtain ⟨w, rfl, cs, rfl, h⟩ := h
      split at h
      · cases h
        exact ⟨rfl, ‹_›⟩
      · cases h
    · cases h
  · rintro ⟨rfl, admitted⟩
    simp only [Cell.json, Cell.read?, List.toArray, Option.bind_eq_bind, count?_integer,
      (scalars?_eq_some _ _).mpr rfl, Option.bind_some]
    split
    · rfl
    · contradiction

/-- A run reads back as exactly the run whose JSON it is, its pen's attributes at most 63 and each
of its cells admitted. -/
theorem Span.read?_eq_some (v : Value) (s : Span) :
    Span.read? v = some s ↔ v = s.json ∧ s.pen.attrs ≤ 63 ∧ ∀ c ∈ s.cells, Cell.Admitted c := by
  have cells := mapM_eq_some Cell.read?_eq_some
  constructor
  · intro h
    unfold Span.read? at h
    split at h
    · rename_i cs
      obtain ⟨cs⟩ := cs
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Pen.read?_eq_some, cells,
        Option.some.injEq] at h
      obtain ⟨p, ⟨rfl, le⟩, xs, ⟨rfl, adm⟩, rfl⟩ := h
      exact ⟨rfl, le, adm⟩
    · cases h
  · rintro ⟨rfl, le, adm⟩
    simp [Span.json, Span.read?, (Pen.read?_eq_some _ _).mpr ⟨rfl, le⟩, (cells _ _).mpr ⟨rfl, adm⟩]

/-- A row a frame carries reads back as exactly the row whose JSON it is, each of its runs' pens'
attributes at most 63 and each of their cells admitted. -/
theorem rowRead?_eq_some (v : Value) (r : Nat × List Span) :
    rowRead? v = some r ↔
      v = rowJson r ∧ ∀ s ∈ r.2, s.pen.attrs ≤ 63 ∧ ∀ c ∈ s.cells, Cell.Admitted c := by
  have spans := mapM_eq_some Span.read?_eq_some
  constructor
  · intro h
    unfold rowRead? at h
    split at h
    · rename_i ss
      obtain ⟨ss⟩ := ss
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, count?_eq_some, spans,
        Option.some.injEq] at h
      obtain ⟨i, rfl, xs, ⟨rfl, adm⟩, rfl⟩ := h
      exact ⟨rfl, adm⟩
    · cases h
  · obtain ⟨i, ss⟩ := r
    rintro ⟨rfl, adm⟩
    simp [rowJson, rowRead?, count?_integer, (spans _ _).mpr ⟨rfl, adm⟩]

/-! ## A frame, read back -/

/-- A frame is written in params just when each of its five members, as `Frame.json` writes them, is
the params'. -/
theorem Frame.writtenIn_iff (f : Frame) (params : Value) :
    f.WrittenIn params ↔
      member? "cursor" params =
          some (.array #[.integer f.cursor.y, .integer f.cursor.x, .boolean f.cursor.visible]) ∧
        member? "rows" params = some (.array (f.changed.map rowJson).toArray) ∧
        member? "size" params = some (.array #[.integer f.rows, .integer f.cols]) ∧
        member? "title" params =
          some (.array (f.title.toList.map fun ch => Value.integer ch.toNat).toArray) ∧
        member? "version" params = some (.integer f.version) := by
  simp [Frame.WrittenIn, Frame.head, Frame.tail]

/-- What linger reads as a frame is one serve-table 1 admits, written in the params it read. -/
theorem Frame.read?_sound {params : Value} {f : Frame} (h : Frame.read? params = some f) :
    Admits f ∧ f.WrittenIn params := by
  unfold Frame.read? at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨version, ⟨vv, hv, hcv⟩, h⟩ := h
  rw [count?_eq_some] at hcv
  subst hcv
  split at h
  · rename_i rowsV colsV hsize
    simp only [Option.bind_eq_some_iff, Option.bind_some] at h
    obtain ⟨r, hr, c, hc, h⟩ := h
    rw [count?_eq_some] at hr hc
    subst hr hc
    split at h
    · rename_i lines hrows
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨changed, hchanged, h⟩ := h
      split at h
      · rename_i yV xV visible hcursor
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨y, hy, x, hx, h⟩ := h
        rw [count?_eq_some] at hy hx
        subst hy hx
        split at h
        · rename_i scalars htitle
          simp only [Option.bind_eq_some_iff, Option.map_eq_map, Option.map_eq_some_iff] at h
          obtain ⟨title, ⟨cs, hcs, rfl⟩, h⟩ := h
          split at h
          · rename_i ok
            cases h
            have rowsOk := (mapM_eq_some rowRead?_eq_some _ _).mp hchanged
            have titleOk := (scalars?_eq_some _ _).mp hcs
            obtain ⟨rle, cle, all⟩ := ok
            rw [List.all_eq_true] at all
            refine ⟨⟨rle, cle, fun row mem => ⟨by simpa using all row mem, rowsOk.2 row mem⟩⟩, ?_⟩
            rw [Frame.writtenIn_iff]
            refine ⟨hcursor, ?_, hsize, ?_, hv⟩
            · rw [hrows]
              obtain ⟨lines⟩ := lines
              simp only at rowsOk
              simp [rowsOk.1]
            · rw [htitle]
              obtain ⟨scalars⟩ := scalars
              simp only at titleOk
              simp [titleOk]
          · cases h
        · simp at h
      · simp at h
    · simp at h
  · simp at h

/-- linger reads a frame serve-table 1 admits back from any params it is written in. -/
theorem Frame.read?_complete {params : Value} {f : Frame} (admits : Admits f)
    (written : f.WrittenIn params) : Frame.read? params = some f := by
  rw [Frame.writtenIn_iff] at written
  obtain ⟨hcursor, hrows, hsize, htitle, hversion⟩ := written
  obtain ⟨rle, cle, rowsOk⟩ := admits
  have changed : (f.changed.map rowJson).toArray.toList.mapM rowRead? = some f.changed :=
    (mapM_eq_some rowRead?_eq_some _ _).mpr ⟨by simp, fun r mem => (rowsOk r mem).2⟩
  have title :
    (f.title.toList.map fun ch => Value.integer ch.toNat).toArray.toList.mapM scalar? =
      some f.title.toList :=
    (scalars?_eq_some _ _).mpr (by simp)
  have cond :
    f.rows ≤ 1000 ∧ f.cols ≤ 1000 ∧ (f.changed.all fun r => decide (r.1 < f.rows)) = true :=
    ⟨rle, cle, List.all_eq_true.mpr fun r mem => by simpa using (rowsOk r mem).1⟩
  unfold Frame.read?
  simp only [hversion, hsize, hrows, hcursor, htitle, Option.bind_eq_bind, Option.bind_some,
    count?_integer, changed, title, Option.map_eq_map, Option.map_some, String.ofList_toList]
  split
  · rfl
  · contradiction

/-- **linger reads params as a frame exactly when serve-table 1 admits the frame and it is
written in them.** -/
theorem Frame.read?_eq_some (params : Value) (f : Frame) :
    Frame.read? params = some f ↔ Admits f ∧ f.WrittenIn params :=
  ⟨Frame.read?_sound, fun ⟨admits, written⟩ => Frame.read?_complete admits written⟩

/-! ## An update of a table -/

/-- An update of a table is `session/table/changed`. -/
theorem update_method (id : Id) (f : Frame) (closed : Option Result) :
    member? "method" (notification "session/table/changed" (update id f closed)) =
      some (.string "session/table/changed") := by
  simp [notification, member?, List.lookup]

/-- An update of a table is the notification `session/table/changed`, which carries its
params. -/
theorem update_notification (id : Id) (f : Frame) (closed : Option Result) :
    notification? (notification "session/table/changed" (update id f closed)) =
      some ("session/table/changed", update id f closed) := notification?_table _ _

/-- An update's params name its subscription. -/
theorem update_subscription (id : Id) (f : Frame) (closed : Option Result) :
    member? "subscription" (update id f closed) = some id.value := by
  cases closed <;> simp [update, optional, Frame.head, Frame.tail, member?, List.lookup]

/-- An update's params carry how the table ended, on its last update. -/
theorem update_closed (id : Id) (f : Frame) (closed : Option Result) :
    member? "closed" (update id f closed) = closed.map Result.json := by
  cases closed <;> simp [update, optional, Frame.head, Frame.tail, member?, List.lookup]

/-- An update's frame is written in its params. -/
theorem update_writtenIn (id : Id) (f : Frame) (closed : Option Result) :
    f.WrittenIn (update id f closed) := by
  intro m mem
  simp only [Frame.head, Frame.tail, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl <;> cases closed <;>
    simp [update, optional, Frame.head, Frame.tail, member?, List.lookup]

end Table

/-! ## What linger takes of a host's table -/

/-- A line's subscription reads as `id` exactly when its value is `id`'s. -/
theorem subscription_of (params : Value) (id : Id) :
    (member? "subscription" params).bind ExactJSON.RPC.RequestId.of? = some id ↔
      member? "subscription" params = some id.value := by
  constructor
  · intro h
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨v, hv, read⟩ := h
    rw [hv]
    cases v <;> simp only [ExactJSON.RPC.RequestId.of?, reduceCtorEq, Option.some.injEq] at read <;>
      (subst read; rfl)
  · intro h
    rw [h, Option.bind_some, Id.of_value]

/-- What ends a remote table as an update says is, of linger's relay, the message that ends an
attach as the update's `closed` says, when it carries one, and nothing when it does not. -/
theorem Remote.tableEnd_relay (id : Id) (params : Value) :
    Remote.tableEnd Remote.relay id params =
      match member? "closed" params with
      | some closed => [Remote.ending closed]
      | none => [] := by
  unfold Remote.tableEnd
  cases member? "closed" params with
  | none => rfl
  | some
    closed =>
    have read :
      notification? (Remote.output (.table #[("closed", closed), ("subscription", id.value)])) =
        some ("session/output", .table #[("closed", closed), ("subscription", id.value)]) :=
      notification?_table _ _
    simp only [Remote.relay, read]
    cases id <;>
      simp (config := { decide := true }) [member?, List.lookup, Remote.outputFrames,
        Linger.Session.Wire.inputChunks, ExactJSON.RPC.RequestId.of?, ExactJSON.RPC.RequestId.value]

/-- **A remote table shows exactly the frames its host's `serve` sends.** -/
theorem Remote.tables (id : Id) : Remote.Tables Remote.tableRelay Remote.relay id := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro grid message params f update named admits written
    have named' := (subscription_of params id).mpr named
    simp only [Remote.tableRelay, update, named', ↓reduceIte,
      Table.Frame.read?_complete admits written, Remote.tableEnd_relay]
    rfl
  · intro grid message params update named none_written
    have named' := (subscription_of params id).mpr named
    have unread : Table.Frame.read? params = none := by
      cases read : Table.Frame.read? params with
      | none => rfl
      | some f =>
        obtain ⟨admits, written⟩ := Table.Frame.read?_sound read
        exact absurd written (none_written f admits)
    simp only [Remote.tableRelay, update, named', ↓reduceIte, unread]
  · intro grid message params update other
    have other' : (member? "subscription" params).bind ExactJSON.RPC.RequestId.of? ≠ some id :=
      fun same => other ((subscription_of params id).mp same)
    simp only [Remote.tableRelay, update, other', ↓reduceIte]
  · intro grid message notUpdate
    unfold Remote.tableRelay
    split
    · rename_i params update
      exact absurd update (notUpdate params)
    · rfl

/-- **Of a given relay, at most one table relay meets `Remote.Tables` at `id`**: its four cases
cover every line, so that they state what it takes of each as an equation. -/
theorem Remote.Tables.unique {relay : Id → Value → List Session.Wire.Msg} {id : Id}
    {t t' : Id → Option Table.Grid → Value → Option Table.Grid × List Session.Wire.Msg}
    (h : Remote.Tables t relay id) (h' : Remote.Tables t' relay id) : t id = t' id := by
  funext grid message
  by_cases update : ∃ params, notification? message = some ("session/table/changed", params)
  · obtain ⟨params, given⟩ := update
    by_cases named : member? "subscription" params = some id.value
    · by_cases framed : ∃ f : Table.Frame, Table.Admits f ∧ f.WrittenIn params
      · obtain ⟨f, admits, written⟩ := framed
        rw [h.1 grid message params f given named admits written,
          h'.1 grid message params f given named admits written]
      · have none_written : ∀ f : Table.Frame, Table.Admits f → ¬f.WrittenIn params :=
          fun f admits written => framed ⟨f, admits, written⟩
        rw [h.2.1 grid message params given named none_written,
          h'.2.1 grid message params given named none_written]
    · rw [h.2.2.1 grid message params given named, h'.2.2.1 grid message params given named]
  · have other : ∀ params, notification? message ≠ some ("session/table/changed", params) :=
      fun params given => update ⟨params, given⟩
    rw [h.2.2.2 grid message other, h'.2.2.2 grid message other]

end Linger.App.Serve
