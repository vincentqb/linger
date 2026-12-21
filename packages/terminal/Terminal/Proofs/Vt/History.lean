module

public import Terminal.CoreSpec
import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Vt
import all Terminal.Proofs.Vt.State
import all Terminal.Proofs.Vt.Renderable
import all Terminal.Proofs.Render.Keeps

/-! # History is the record of what left the screen

Output only adds rows to a terminal's history, at its end, keeping its newest `sbCap` rows, until
it asks to erase it. `Grows` is that relation between two states, and every step of the emulator
but the erase of `CSI 3 J` and the reset of `ESC c` moves along it. A scan of the
output (`EraseScan`) keeps up with the parser: whenever the parser could be completing `CSI 3 J`,
the scan has seen a `[` and a `3` since, and whenever the parser waits after an ESC, so does the
scan, so output in which the scan finds no such `J` and no such `c` (`mayErase`) keeps the
history (`history_feed`). A resize keeps it but for the rows a grow takes back onto the screen,
adding the rows that leave the main screen's top (`resized_resize`); `CSI 3 J` empties it
(`history_erase`), and so does a reset (`ESC c`), as xterm's does (`history_reset`). -/

namespace Terminal.Vt

/-! ## Lists that keep their newest rows -/

/-- Keeping the newest `n` of a list, adding `m` and keeping the newest `n` again keeps the newest
`n` of the list followed by `m`. -/
theorem newest_append {α : Type} (l m : List α) (n : Nat) :
    newest n (newest n l ++ m) = newest n (l ++ m) := by
  unfold newest
  by_cases hl : l.length ≤ n
  · have : l.length - n = 0 := by omega
    simp [this]
  · have hd : l.length - n ≤ l.length := by omega
    have hlen : (l.drop (l.length - n)).length = n := by
      simp; omega
    simp only [List.length_append, hlen]
    have h1 : n + m.length - n = m.length := by omega
    have h2 : l.length + m.length - n = (l.length - n) + m.length := by omega
    rw [h1, h2, ← List.drop_drop, List.drop_append_of_le_length hd]

/-- A list of at most `n` entries is its own newest `n`. -/
theorem newest_of_le {α : Type} {l : List α} {n : Nat} (h : l.length ≤ n) : newest n l = l := by
  unfold newest
  rw [Nat.sub_eq_zero_of_le h, List.drop_zero]

/-- A ring's history has one row per stored row. -/
theorem ring_toList_length (r : Ring) : r.toList.length = r.data.size := by
  simp only [Ring.toList, List.length_append, List.length_drop, List.length_take,
    Array.length_toList]
  omega

/-- Adding a row to a ring of at most `sbCap` rows adds it to the end of its history, of which
the newest `sbCap` rows stay, however it ends. -/
theorem ring_toList_push (r : Ring) (row : Row) (e : End) (h : r.data.size ≤ sbCap) :
    (r.push row e).toList = newest sbCap (r.toList ++ [row]) := by
  unfold newest
  have hlen := ring_toList_length r
  unfold Ring.push
  split
  · rename_i hlt
    have hk : (r.toList ++ [row]).length - sbCap = 0 := by
      simp [hlen]; omega
    rw [hk, List.drop_zero]
    split
    · rename_i h0
      simp [Ring.toList, h0]
    · simp [Ring.toList]
  · rename_i hge
    have hsize : r.data.size = sbCap := by omega
    have hk : (r.toList ++ [row]).length - sbCap = 1 := by
      simp [hlen]; omega
    rw [hk]
    have heff :
      r.toList =
        r.data.toList.drop (if r.start < r.data.size then r.start else 0) ++
          r.data.toList.take (if r.start < r.data.size then r.start else 0) := by
      split
      · rfl
      · rename_i hs
        simp only [Ring.toList, List.drop_zero, List.take_zero, List.append_nil]
        rw [List.drop_eq_nil_of_le
            (by
              simp; omega),
          List.take_of_length_le
            (by
              simp; omega)]
        simp
    generalize hsdef : (if r.start < r.data.size then r.start else 0) = s at heff ⊢
    have hcap0 : 0 < sbCap := by decide
    have hs : s < r.data.size := by
      rw [← hsdef]; split <;> omega
    rw [heff]
    simp only [Ring.toList, Array.toList_setIfInBounds]
    rw [List.set_eq_take_append_cons_drop,
      ite_eq_left
        (by
          simp; omega)]
    have hdrop :
      r.data.toList.drop s =
        r.data.toList[s]'(by
              simp; omega) ::
          r.data.toList.drop (s + 1) := by
      rw [List.drop_eq_getElem_cons]
    have htake : (r.data.toList.take s).length = s := by
      simp; omega
    rw [hdrop, List.cons_append, List.cons_append, List.drop_one, List.tail_cons]
    by_cases hlast : s + 1 < sbCap
    · rw [Nat.mod_eq_of_lt hlast, List.drop_append, List.take_append, htake,
        List.drop_of_length_le (by omega), List.take_of_length_le (by omega)]
      simp
    · have hs1 : s + 1 = sbCap := by omega
      rw [hs1, Nat.mod_self, List.drop_zero, List.take_zero, List.append_nil,
        List.drop_eq_nil_of_le
          (by
            simp; omega)]
      simp

/-- Pushing no rows keeps the ring. -/
@[simp]
theorem Ring.pushAll_nil (r : Ring) : r.pushAll [] = r := rfl

/-- Pushing rows pushes the first, then the rest. -/
theorem Ring.pushAll_cons (r : Ring) (p : Row × End) (rows : List (Row × End)) :
    r.pushAll (p :: rows) = (r.push p.1 p.2).pushAll rows := rfl

/-- Pushing two runs of rows pushes the first run, then the second. -/
theorem Ring.pushAll_append (r : Ring) (a b : List (Row × End)) :
    r.pushAll (a ++ b) = (r.pushAll a).pushAll b := List.foldl_append

/-- Adding rows one by one adds them all to the end, and the newest `sbCap` stay. -/
theorem ring_toList_pushAll (r : Ring) (rows : List (Row × End)) (h : r.data.size ≤ sbCap) :
    (r.pushAll rows).toList = newest sbCap (r.toList ++ rows.map Prod.fst) := by
  induction rows generalizing r with
  | nil =>
    simp [newest_of_le
          (by
            rw [ring_toList_length]; omega : r.toList.length ≤ sbCap)]
  | cons p rows
    ih =>
    rw [Ring.pushAll_cons, ih (r.push p.1 p.2) (ring_push_le p.1 p.2 h),
      ring_toList_push r p.1 p.2 h, newest_append]
    simp

/-- Adding rows one by one to a ring of at most `sbCap` rows adds them while the ring has room and
then keeps it full. -/
theorem ring_size_pushAll (r : Ring) (rows : List (Row × End)) (h : r.data.size ≤ sbCap) :
    (r.pushAll rows).data.size = min (r.data.size + rows.length) sbCap := by
  induction rows generalizing r with
  | nil =>
    simp; omega
  | cons p rows ih =>
    rw [Ring.pushAll_cons, List.length_cons]
    have hpush : (r.push p.1 p.2).data.size = min (r.data.size + 1) sbCap := by
      unfold Ring.push
      split
      · split
        · simp only [Array.size_push]; omega
        · simp only [Array.size_push, List.size_toArray, ring_toList_length]; omega
      · simp only [Array.size_setIfInBounds]; omega
    rw [ih (r.push p.1 p.2) (ring_push_le p.1 p.2 h), hpush]
    omega

/-- The same rows pushed onto rings alike leave them alike. -/
theorem Ring.Like.pushAll {a b : Ring} (h : a.Like b) (rows : List (Row × End)) :
    (a.pushAll rows).Like (b.pushAll rows) := by
  induction rows generalizing a b with
  | nil => exact h
  | cons p rows ih =>
    rw [Ring.pushAll_cons, Ring.pushAll_cons]
    exact ih (h.push p.1 p.2 p.2)

/-! ## How a ring's rows end -/

/-- A ring holds one end for each of its rows. -/
theorem Ring.endsArr_size (r : Ring) : r.endsArr.size = r.data.size := by
  unfold Ring.endsArr
  split
  · assumption
  · simp

/-- A ring that stores one end for each row reads its ends as stored. -/
theorem Ring.endsArr_mk (d : Array Row) (s : Nat) (es : Array End) (h : es.size = d.size) :
    Ring.endsArr { data := d, start := s, ends := es } = es := by
  unfold Ring.endsArr
  exact ite_eq_left h

/-- A ring that stores one end for each row reads them from its start, as `toList` reads its
rows. -/
theorem Ring.endsList_mk (d : Array Row) (s : Nat) (es : Array End) (h : es.size = d.size) :
    Ring.endsList { data := d, start := s, ends := es } = es.toList.drop s ++ es.toList.take s := by
  unfold Ring.endsList
  rw [Ring.endsArr_mk d s es h]

/-- A ring's history has one end for each row. -/
theorem ring_endsList_length (r : Ring) : r.endsList.length = r.data.size := by
  simp only [Ring.endsList, List.length_append, List.length_drop, List.length_take,
    Array.length_toList, Ring.endsArr_size]
  omega

/-- Overwriting the oldest of a full ring's entries, read from `s`, drops it and adds the new one
at the end. -/
theorem rotate_set {α : Type} (l : List α) (s : Nat) (x : α) (hl : l.length = sbCap)
    (hs : s < l.length) :
    (l.set s x).drop ((s + 1) % sbCap) ++ (l.set s x).take ((s + 1) % sbCap) =
      (l.drop s ++ l.take s ++ [x]).drop 1 := by
  rw [List.set_eq_take_append_cons_drop, ite_eq_left hs]
  have hdrop : l.drop s = l[s] :: l.drop (s + 1) := List.drop_eq_getElem_cons hs
  have htake : (l.take s).length = s := by
    simp; omega
  rw [hdrop, List.cons_append, List.cons_append, List.drop_one, List.tail_cons]
  by_cases hlast : s + 1 < sbCap
  · rw [Nat.mod_eq_of_lt hlast, List.drop_append, List.take_append, htake,
      List.drop_of_length_le (by omega), List.take_of_length_le (by omega)]
    simp
  · have hs1 : s + 1 = sbCap := by omega
    rw [hs1, Nat.mod_self, List.drop_zero, List.take_zero, List.append_nil,
      List.drop_eq_nil_of_le (show l.length ≤ sbCap by omega)]
    simp

/-- Adding a row to a ring of at most `sbCap` rows adds how it ends to the end of the ring's ends,
of which the newest `sbCap` stay. -/
theorem ring_endsList_push (r : Ring) (row : Row) (e : End) (h : r.data.size ≤ sbCap) :
    (r.push row e).endsList = newest sbCap (r.endsList ++ [e]) := by
  unfold newest
  have hlen := ring_endsList_length r
  have hA := Ring.endsArr_size r
  unfold Ring.push
  split
  · rename_i hlt
    have hk : (r.endsList ++ [e]).length - sbCap = 0 := by
      simp [hlen]; omega
    rw [hk, List.drop_zero]
    split
    · rename_i h0
      have hsz : (r.endsArr.push e).size = (r.data.push row).size := by simp [hA]
      rw [Ring.endsList_mk _ _ _ hsz]
      simp [Ring.endsList, h0]
    · have hsz : (r.endsList ++ [e]).toArray.size = (r.toList.toArray.push row).size := by
        simp [hlen, ring_toList_length]
      rw [Ring.endsList_mk _ _ _ hsz]
      simp
  · rename_i hge
    have hsize : r.data.size = sbCap := by omega
    have hk : (r.endsList ++ [e]).length - sbCap = 1 := by
      simp [hlen]; omega
    rw [hk]
    have heff :
      r.endsList =
        r.endsArr.toList.drop (if r.start < r.data.size then r.start else 0) ++
          r.endsArr.toList.take (if r.start < r.data.size then r.start else 0) := by
      split
      · rfl
      · rename_i hs
        simp only [Ring.endsList, List.drop_zero, List.take_zero, List.append_nil]
        rw [List.drop_eq_nil_of_le
            (by
              simp [hA]; omega),
          List.take_of_length_le
            (by
              simp [hA]; omega)]
        simp
    generalize hsdef : (if r.start < r.data.size then r.start else 0) = s at heff ⊢
    have hcap0 : 0 < sbCap := by decide
    have hs : s < r.data.size := by
      rw [← hsdef]; split <;> omega
    have hsz : (r.endsArr.setIfInBounds s e).size = (r.data.setIfInBounds s row).size := by
      simp [hA]
    rw [Ring.endsList_mk _ _ _ hsz, heff, Array.toList_setIfInBounds]
    exact
      rotate_set _ s e
        (by
          simp [hA]; omega)
        (by
          simp [hA]; omega)

/-- Ending a ring's newest row as `x` ends the last of its ends as `x`. -/
theorem ring_endsList_setNewest (r : Ring) (x : End) :
    Ring.endsList
        { data := r.data, start := r.start, ends := r.endsArr.setIfInBounds r.newestAt x } =
      r.endsList.set (r.data.size - 1) x := by
  have hA := Ring.endsArr_size r
  have hsz : (r.endsArr.setIfInBounds r.newestAt x).size = r.data.size := by simp [hA]
  rw [Ring.endsList_mk _ _ _ hsz, Array.toList_setIfInBounds]
  unfold Ring.endsList
  have hl : r.endsArr.toList.length = r.data.size := by simp [hA]
  unfold Ring.newestAt
  generalize r.endsArr.toList = l at hl ⊢
  split
  · rename_i hs
    rw [List.drop_set_of_lt (by omega), List.take_set,
      List.set_append_right _ _
        (by
          simp; omega)]
    congr 2
    simp; omega
  · rename_i hs
    by_cases h0 : r.start = 0
    · simp [h0]
    · have hge : r.data.size ≤ r.start := by omega
      rw [List.drop_eq_nil_of_le
          (by
            simp; omega),
        List.take_of_length_le
          (by
            simp; omega),
        List.drop_eq_nil_of_le (by omega), List.take_of_length_le (by omega)]
      simp

/-- Ending a ring's newest row hard ends the last of its ends hard. -/
theorem ring_endsList_hardenNewest (r : Ring) :
    r.hardenNewest.endsList = r.endsList.set (r.data.size - 1) .hard :=
  ring_endsList_setNewest r .hard

/-- The last of a ring's ends, its newest row's, is the one stored at `newestAt`. -/
theorem ring_endsList_getLast? (r : Ring) (h : r.data.size ≠ 0) :
    r.endsList.getLast? = some (r.endsArr.getD r.newestAt .hard) := by
  have hA := Ring.endsArr_size r
  have hfix : r.endsArr.setIfInBounds r.newestAt (r.endsArr.getD r.newestAt .hard) = r.endsArr := by
    by_cases hi : r.newestAt < r.endsArr.size
    · simp only [Array.getD, hi, dite_true, Array.setIfInBounds]
      exact Array.set_getElem_self hi
    · exact Array.setIfInBounds_eq_of_size_le (by omega)
  have hset := ring_endsList_setNewest r (r.endsArr.getD r.newestAt .hard)
  rw [hfix, Ring.endsList_mk _ _ _ hA] at hset
  have hl : r.endsList = r.endsList.set (r.data.size - 1) (r.endsArr.getD r.newestAt .hard) := hset
  have hlt : r.data.size - 1 < r.endsList.length := by
    rw [ring_endsList_length]; omega
  rw [List.getLast?_eq_getElem?, ring_endsList_length, hl, List.getElem?_set_self hlt]

/-! ## A ring's history, each row with how it ends -/

/-- A ring's history, oldest first, each row with how it ends. -/
def historyOf (r : Ring) : List (Row × End) := r.toList.zip r.endsList

/-- The rows of a ring's history are its rows. -/
theorem historyOf_fst (r : Ring) : (historyOf r).map Prod.fst = r.toList :=
  List.map_fst_zip
    (by
      rw [ring_toList_length, ring_endsList_length]; exact Nat.le_refl _)

/-- How the rows of a ring's history end is how its rows end. -/
theorem historyOf_snd (r : Ring) : (historyOf r).map Prod.snd = r.endsList :=
  List.map_snd_zip
    (by
      rw [ring_toList_length, ring_endsList_length]; exact Nat.le_refl _)

/-- A ring's history has one entry for each row. -/
theorem historyOf_length (r : Ring) : (historyOf r).length = r.data.size := by
  simp [historyOf, ring_toList_length, ring_endsList_length]

/-- An empty ring has no history. -/
theorem historyOf_empty : historyOf {} = [] := rfl

/-- Keeping the newest `n` of two lists of one length, then pairing them, keeps the newest `n`
pairs. -/
theorem newest_zip {α β : Type} (l : List α) (m : List β) (n : Nat) (h : l.length = m.length) :
    (newest n l).zip (newest n m) = newest n (l.zip m) := by
  simp only [newest, List.length_zipWith, h, Nat.min_self, List.zip_eq_zipWith, List.drop_zipWith]

/-- Adding a row to a ring of at most `sbCap` rows adds it, with how it ends, to the end of its
history, of which the newest `sbCap` stay. -/
theorem historyOf_push (r : Ring) (row : Row) (e : End) (h : r.data.size ≤ sbCap) :
    historyOf (r.push row e) = newest sbCap (historyOf r ++ [(row, e)]) := by
  unfold historyOf
  rw [ring_toList_push r row e h, ring_endsList_push r row e h,
    newest_zip _ _ _ (by simp [ring_toList_length, ring_endsList_length]),
    List.zip_append (by rw [ring_toList_length, ring_endsList_length])]
  rfl

/-- Adding rows one by one adds them, with how they end, to the end of the history, and the
newest `sbCap` stay. -/
theorem historyOf_pushAll (r : Ring) (rows : List (Row × End)) (h : r.data.size ≤ sbCap) :
    historyOf (r.pushAll rows) = newest sbCap (historyOf r ++ rows) := by
  induction rows generalizing r with
  | nil =>
    rw [Ring.pushAll_nil, List.append_nil,
      newest_of_le
        (by
          rw [historyOf_length]; exact h)]
  | cons p rows
    ih =>
    rw [Ring.pushAll_cons, ih (r.push p.1 p.2) (ring_push_le p.1 p.2 h), historyOf_push r p.1 p.2 h,
      newest_append]
    simp

/-- Pairing a list with another whose last entry is replaced pairs the last entry anew. -/
theorem zip_set_last {α β : Type} (l : List α) (m : List β) (x : β) (h : l.length = m.length) :
    l.zip (m.set (m.length - 1) x) =
      (l.zip m).dropLast ++ (l.zip m).getLast?.toList.map fun p => (p.1, x) := by
  rcases List.eq_nil_or_concat m with hm | ⟨m', b, hm⟩
  · subst hm; simp
  · rcases List.eq_nil_or_concat l with hl | ⟨l', a, hl⟩
    · subst hl; subst hm; simp at h
    · subst hl; subst hm
      simp only [List.concat_eq_append, List.length_append, List.length_singleton] at h ⊢
      have h' : l'.length = m'.length := by omega
      rw [Nat.add_sub_cancel, List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self,
        List.zip_append h', List.zip_append h']
      simp

/-- Ending a ring's newest row as `x` ends its history's newest row as `x`. -/
theorem historyOf_setNewest (r : Ring) (x : End) :
    historyOf { data := r.data, start := r.start, ends := r.endsArr.setIfInBounds r.newestAt x } =
      (historyOf r).dropLast ++ (historyOf r).getLast?.toList.map fun p => (p.1, x) := by
  unfold historyOf
  rw [show
      Ring.toList
          { data := r.data, start := r.start, ends := r.endsArr.setIfInBounds r.newestAt x } =
        r.toList
      from rfl,
    ring_endsList_setNewest, ← ring_endsList_length r]
  exact zip_set_last _ _ _ (by rw [ring_toList_length, ring_endsList_length])

/-- Ending a ring's newest row hard ends its history's newest row hard. -/
theorem historyOf_hardenNewest (r : Ring) :
    historyOf r.hardenNewest =
      (historyOf r).dropLast ++ (historyOf r).getLast?.toList.map fun p => (p.1, End.hard) :=
  historyOf_setNewest r .hard

/-- The newest row of a ring's history ends as stored at `newestAt`. -/
theorem historyOf_getLast?_snd (r : Ring) :
    ∀ p ∈ (historyOf r).getLast?, p.2 = r.endsArr.getD r.newestAt .hard := by
  intro p hp
  have hsome : (historyOf r).getLast? = some p := hp
  have h0 : r.data.size ≠ 0 := by
    intro h0
    have hnil : historyOf r = [] := List.eq_nil_of_length_eq_zero (by rw [historyOf_length, h0])
    rw [hnil] at hsome
    exact absurd hsome (by simp)
  have hm := congrArg (Option.map Prod.snd) hsome
  rw [← List.getLast?_map, historyOf_snd, ring_endsList_getLast? r h0] at hm
  simpa using hm.symm

/-- Unpadding a history whose newest row does not end padded leaves it as it is. -/
theorem unpadNewest_of_not_padded (h : List (Row × End)) (hl : ∀ p ∈ h.getLast?, p.2 ≠ .padded) :
    Ref.unpadNewest h = h := by
  unfold Ref.unpadNewest
  rcases List.eq_nil_or_concat h with hh | ⟨h', q, hh⟩
  · subst hh; rfl
  · subst hh
    obtain ⟨row, e⟩ := q
    have he : e ≠ .padded := hl (row, e) (by simp)
    cases e <;> simp_all [Ref.unpadded]

/-- Softening a ring's newest row when it ends padded (`Ring.newestPadded`) unpads its history's
newest row (`Ref.unpadNewest`). -/
theorem historyOf_softenNewest (r : Ring) :
    historyOf (r.softenNewest r.newestPadded) = Ref.unpadNewest (historyOf r) := by
  have hlast := historyOf_getLast?_snd r
  cases hp : r.newestPadded
  · rw [Ring.softenNewest_false]
    refine (unpadNewest_of_not_padded _ fun p hpm => ?_).symm
    rw [hlast p hpm]
    unfold Ring.newestPadded at hp
    unfold Ring.endsArr
    split
    · rename_i hsz
      simpa [hsz] using hp
    · simp [Array.getD]
  · unfold Ring.newestPadded at hp
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨hsz, hpad⟩ := hp
    have hE : r.endsArr = r.ends := ite_eq_left hsz
    have hs :
      r.softenNewest true =
        { data := r.data, start := r.start, ends := r.endsArr.setIfInBounds r.newestAt .soft } := by
      rw [hE]; rfl
    rw [hs, historyOf_setNewest]
    unfold Ref.unpadNewest
    congr 1
    apply List.map_congr_left
    intro p hpm
    rw [hlast p (Option.mem_toList.mp hpm), hE, hpad]
    rfl

/-! ## The relation every operation but an erase moves along -/

/-- `w`'s history is `v`'s ring with rows pushed onto it, one by one, each with how it ends, alike
it but for how the rows end: an operation may change how the history's newest row ends. -/
def Grows (v w : Vt) : Prop := ∃ added : List (Row × End), w.sb.Like (v.sb.pushAll added)

/-- An operation that keeps the history's rows moves along `Grows`. -/
theorem Grows.of_like {v w : Vt} (hsb : w.sb.Like v.sb) : Grows v w := ⟨[], hsb⟩

/-- An operation that keeps the history moves along `Grows`. -/
theorem Grows.of_eq {v w : Vt} (hsb : w.sb = v.sb) : Grows v w := .of_like (.of_eq hsb)

/-- `Grows` is reflexive. -/
theorem Grows.refl {v : Vt} : Grows v v := .of_eq rfl

/-- `Grows` composes. -/
theorem Grows.trans {u v w : Vt} (h₁ : Grows u v) (h₂ : Grows v w) : Grows u w := by
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  exact
    ⟨a ++ b, by
      rw [Ring.pushAll_append]; exact hb.trans (ha.pushAll b)⟩

/-- Adding one row moves along `Grows`. -/
theorem Grows.push {v w : Vt} (row : Row) (e : End) (hsb : w.sb = v.sb.push row e) : Grows v w :=
  ⟨[(row, e)], .of_eq hsb⟩

/-- REP's character is no part of the history. -/
theorem Grows.withLast {v w : Vt} (h : Grows v w) (l : Option Char) :
    Grows v { w with last := l } := h

/-- What `Grows` says of the history: rows added at its end, of which the newest `sbCap` stay. -/
theorem Grows.toList {v w : Vt} (h : v.sb.data.size ≤ sbCap) (hg : Grows v w) :
    ∃ added : List Row, w.sb.toList = newest sbCap (v.sb.toList ++ added) := by
  obtain ⟨added, he⟩ := hg
  exact ⟨added.map Prod.fst, by rw [he.toList, ring_toList_pushAll v.sb added h]⟩

/-! ## The scrolls keep the history's rows, but for the row a scroll up pushes -/

/-- The history a scroll up leaves: the evicted row pushed, ending `e`, at the main screen's top
when it may, and the history's rows otherwise. -/
theorem like_scrollUpPush (v : Vt) (t b : Nat) (a : Bool) (e : End) :
    (v.scrollUpPush t b a e).sb.Like
      (if (t == 0 && v.altGrid.isNone && a) = true then v.sb.push (v.getRow t) e else v.sb) :=
  ⟨rfl, rfl⟩

/-- A scroll that pushes nothing (DL) keeps the history's rows. -/
theorem like_scrollUpIn_false (v : Vt) (t b : Nat) : (v.scrollUpIn t b false).sb.Like v.sb := by
  rw [frame_scrollUpIn_false]
  exact Ring.like_ends v.sb _

/-- A scroll down keeps the history's rows. -/
theorem like_scrollDownIn (v : Vt) (t b : Nat) : (v.scrollDownIn t b).sb.Like v.sb := by
  rw [frame_scrollDownIn]
  exact Ring.like_ends v.sb _

/-- RI keeps the history's rows. -/
theorem like_reverseIndex (v : Vt) : v.reverseIndex.sb.Like v.sb := by
  rw [frame_reverseIndex]
  exact Ring.like_ends v.sb _

/-- IL keeps the history's rows. -/
theorem like_insertLines (v : Vt) (n : Nat) : (v.insertLines n).sb.Like v.sb := by
  rw [frame_insertLines]
  exact Ring.like_ends v.sb _

/-- DL keeps the history's rows. -/
theorem like_deleteLines (v : Vt) (n : Nat) : (v.deleteLines n).sb.Like v.sb := by
  rw [frame_deleteLines]
  exact Ring.like_ends v.sb _

/-! ## Each operation moves along it -/

/-- A sequence with an intermediate byte keeps the history: DECSTR resets no history. -/
theorem sb_csiInterEnd (v : Vt) (s : CsiState) (b : UInt8) : (v.csiInterEnd s b).sb = v.sb := by
  unfold Vt.csiInterEnd Vt.softReset
  dsimp only
  split <;> rfl

/-- A sequence with an intermediate byte ends in ground. -/
theorem ps_csiInterEnd (v : Vt) (s : CsiState) (b : UInt8) :
    (v.csiInterEnd s b).pstate = .ground := by
  unfold Vt.csiInterEnd Vt.softReset
  dsimp only
  split <;> rfl

/-- Whether a parser state waits for the byte after an ESC: an escape sequence's, or a string's,
an OSC's or another's, whose ESC can begin an escape sequence of its own. -/
def escAt : PState → Bool
  | .esc => true
  | .osc _ e => e
  | .str _ e => e
  | _ => false

/-- Whether a parser state is after an ESC (`escAt`), or holds a C1 byte met there, whose next
byte from 21 to 7F that state reads. -/
def escaped : PState → Bool
  | .c1 q => escAt q
  | p => escAt p

/-- The collector of a parser state inside a control sequence. -/
def csiAt : PState → Option CsiState
  | .csi s => some s
  | _ => none

/-- The collector of a parser state inside a control sequence (`csiAt`), or holding a C1 byte met
there, whose next byte from 21 to 7F that sequence reads. -/
def csiOf : PState → Option CsiState
  | .c1 q => csiAt q
  | p => csiAt p

/-- The state a byte is read in after `Vt.resume`, unless ground: the one the parser held, or the
one a C1 byte was held in. -/
theorem resume_in (v : Vt) (b : UInt8) :
    ∀ p, (v.resume b).pstate = p → p ≠ .ground → v.pstate = p ∨ v.pstate = .c1 p := by
  intro p hp hg
  unfold Vt.resume at hp
  split at hp
  · next inner heq =>
      dsimp only at hp
      split at hp
      · exact .inr (heq.trans (congrArg _ hp))
      · exact absurd hp.symm hg
  · exact .inl hp

namespace Grows

/-- An operation that keeps the history, from a state the emulator can reach. -/
theorem frame {v w : Vt} (_ : Good v) (hsb : w.sb = v.sb) : Grows v w := .of_eq hsb

/-- An operation that keeps the history's rows, from a state the emulator can reach. -/
theorem frameLike {v w : Vt} (_ : Good v) (hsb : w.sb.Like v.sb) : Grows v w := .of_like hsb

theorem clearPending {v : Vt} (h : Good v) : Grows v v.clearPending :=
  frame h (by rw [frame_clearPending])

theorem carriageReturn {v : Vt} (h : Good v) : Grows v v.carriageReturn :=
  frame h (by rw [frame_carriageReturn])

theorem moveTo {v : Vt} (h : Good v) (x y : Nat) : Grows v (v.moveTo x y) :=
  frame h (by rw [frame_moveTo])

theorem moveRel {v : Vt} (h : Good v) (dx dy : Int) : Grows v (v.moveRel dx dy) := frame h rfl

theorem setCol {v : Vt} (h : Good v) (x : Nat) : Grows v (v.setCol x) :=
  frame h (by rw [frame_setCol])

theorem backspace {v : Vt} (h : Good v) : Grows v v.backspace := frame h (by rw [frame_backspace])

theorem tab {v : Vt} (h : Good v) : Grows v v.tab := frame h (by rw [frame_tab])

theorem backTab {v : Vt} (h : Good v) : Grows v v.backTab := frame h (by rw [frame_backTab])

/-- A scroll up pushes the evicted row, or keeps the history's rows. -/
theorem scrollUpPush {v : Vt} (_ : Good v) (t b : Nat) (a : Bool) (e : End) :
    Grows v (v.scrollUpPush t b a e) := by
  have hl := like_scrollUpPush v t b a e
  by_cases hc : (t == 0 && v.altGrid.isNone && a) = true
  · rw [ite_eq_left hc] at hl
    exact ⟨[(v.getRow t, e)], hl⟩
  · rw [ite_eq_right hc] at hl
    exact .of_like hl

theorem scrollUpIn {v : Vt} (h : Good v) (t b : Nat) (a : Bool) : Grows v (v.scrollUpIn t b a) :=
  scrollUpPush h t b a _

theorem scrollUp {v : Vt} (h : Good v) : Grows v v.scrollUp := scrollUpIn h _ _ _

theorem scrollDownIn {v : Vt} (h : Good v) (t b : Nat) : Grows v (v.scrollDownIn t b) :=
  frameLike h (like_scrollDownIn v t b)

theorem scrollDown {v : Vt} (h : Good v) : Grows v v.scrollDown := scrollDownIn h _ _

theorem lineFeed {v : Vt} (h : Good v) : Grows v v.lineFeed := by
  have hc := Good.clearPending h
  unfold Vt.lineFeed
  dsimp only
  refine (clearPending h).trans ?_
  split
  · exact scrollUp hc
  · split
    · exact frame hc rfl
    · exact refl

theorem reverseIndex {v : Vt} (h : Good v) : Grows v v.reverseIndex :=
  frameLike h (like_reverseIndex v)

theorem eraseLine {v : Vt} (h : Good v) (m : Nat) : Grows v (v.eraseLine m) :=
  frameLike h
    (by
      rw [frame_eraseLine]; exact Ring.like_ends v.sb _)

/-- Every erase of the screen but `ED 3` keeps the history's rows. -/
theorem eraseScreen {v : Vt} (h : Good v) (m : Nat) (hm : m ≠ 3) : Grows v (v.eraseScreen m) :=
  frameLike h
    (by
      rw [frame_eraseScreen, ite_eq_right hm]; exact Ring.like_ends v.sb _)

theorem insertLines {v : Vt} (h : Good v) (n : Nat) : Grows v (v.insertLines n) :=
  frameLike h (like_insertLines v n)

theorem deleteLines {v : Vt} (h : Good v) (n : Nat) : Grows v (v.deleteLines n) :=
  frameLike h (like_deleteLines v n)

theorem deleteChars {v : Vt} (h : Good v) (n : Nat) : Grows v (v.deleteChars n) :=
  frameLike h ⟨rfl, rfl⟩

theorem insertChars {v : Vt} (h : Good v) (n : Nat) : Grows v (v.insertChars n) :=
  frameLike h ⟨rfl, rfl⟩

theorem eraseChars {v : Vt} (h : Good v) (n : Nat) : Grows v (v.eraseChars n) :=
  frameLike h ⟨rfl, rfl⟩

/-- Rule A keeps the history's rows. -/
theorem unpadAbove (v : Vt) (y : Nat) (on : Bool) : Grows v (v.unpadAbove y on) :=
  .of_like (like_unpadAbove v y on)

theorem applySgr {v : Vt} (h : Good v) (ps : List (Nat × Bool)) : Grows v (v.applySgr ps) :=
  frame h (by rw [frame_applySgr])

theorem toAlt {v : Vt} (h : Good v) : Grows v v.toAlt := frame h (by rw [frame_toAlt])

theorem toMain {v : Vt} (h : Good v) : Grows v v.toMain := frame h (by rw [frame_toMain])

theorem enterAlt {v : Vt} (h : Good v) : Grows v v.enterAlt := frame h (by rw [frame_enterAlt])

theorem leaveAltClear {v : Vt} (h : Good v) : Grows v v.leaveAltClear :=
  frame h (by rw [frame_leaveAltClear])

theorem setMode {v : Vt} (h : Good v) (priv : Bool) (n : Nat) (on : Bool) :
    Grows v (v.setMode priv n on) := by
  unfold Vt.setMode
  repeat' split
  all_goals
    first
    | exact frame h rfl
    | exact moveTo (Good.set_modes _ h) _ _ |> (frame h rfl).trans
    | exact toAlt h
    | exact toMain h
    | exact enterAlt h
    | exact leaveAltClear h

theorem setModes {v : Vt} (h : Good v) (priv : Bool) (ps : List (Nat × Bool)) (on : Bool) :
    Grows v (v.setModes priv ps on) := by
  induction ps generalizing v with
  | nil =>
    rw [setModes_nil]; exact refl
  | cons p ps ih =>
    rw [setModes_cons]
    exact (setMode h priv p.1 on).trans (ih (Good.setMode priv p.1 on h))

theorem foldl {α : Type} {f : Vt → α → Vt} (hf : ∀ w a, Good w → Grows w (f w a))
    (hg : ∀ w a, Good w → Good (f w a)) (l : List α) {v : Vt} (h : Good v) :
    Grows v (l.foldl f v) := by
  induction l generalizing v with
  | nil => exact refl
  | cons a l ih => exact (hf v a h).trans (ih (hg v a h))

/-- XTRESTORE of one mode sets it, or the mouse or its encoding, and keeps the history. -/
theorem restoreMode {v : Vt} (h : Good v) (n : Nat) : Grows v (v.restoreMode n) := by
  unfold Vt.restoreMode
  split
  all_goals
    first
    | exact setMode h _ _ _
    | exact frame h rfl

/-- XTSAVE of one mode writes only its slot. -/
theorem saveMode {v : Vt} (h : Good v) (n : Nat) : Grows v (v.saveMode n) := frame h rfl

theorem repeatAtMost {v : Vt} (h : Good v) (cap count : Nat) {f : Vt → Vt}
    (hf : ∀ w, Good w → Grows w (f w)) (hg : ∀ w, Good w → Good (f w)) :
    Grows v (v.repeatAtMost cap count f) :=
  foldl (fun w _ hw => hf w hw) (fun w _ hw => hg w hw) _ h

/-- `CNL` and `CPL`: a relative move, then a carriage return. -/
theorem moveRelReturn {v : Vt} (h : Good v) (dx dy : Int) :
    Grows v (v.moveRel dx dy).carriageReturn :=
  (moveRel h dx dy).trans (carriageReturn (Good.moveRel dx dy h))

theorem putCell {v : Vt} (h : Good v) (x y : Nat) (c : Cell) : Grows v (v.putCell x y c) :=
  frame h (by rw [frame_putCell])

theorem mendRow {v : Vt} (h : Good v) (x y : Nat) : Grows v (v.mendRow x y) :=
  frame h (by rw [frame_mendRow])

theorem setEnd {v : Vt} (h : Good v) (y : Nat) (e : End) : Grows v (v.setEnd y e) := frame h rfl

/-- A wrap moves to the next row, scrolling at the region's bottom, and ends the row it leaves
`e`. -/
theorem wrapEnding {v : Vt} (h : Good v) (e : End) : Grows v (v.wrapEnding e) := by
  have hc := Good.carriageReturn h
  have hl := Good.lineFeed hc
  unfold Vt.wrapEnding
  split
  · split
    · exact ((carriageReturn h).trans (lineFeed hc)).trans (setEnd hl _ _)
    · exact (carriageReturn h).trans (scrollUpPush hc _ _ _ _)
  · split
    · exact ((carriageReturn h).trans (lineFeed hc)).trans (setEnd hl _ _)
    · exact (carriageReturn h).trans (lineFeed hc)

theorem printWrap {v : Vt} (h : Good v) : Grows v v.printWrap := by
  unfold Vt.printWrap
  split
  · split
    · exact wrapEnding h _
    · exact refl
  · exact clearPending h

theorem printWideWrap {v : Vt} (h : Good v) (w : Nat) : Grows v (v.printWideWrap w) := by
  unfold Vt.printWideWrap
  split
  · have h1 := Good.putCell v.cursor.x v.cursor.y (Cell.erased v.pen) h
    have h2 := Good.mendRow v.cursor.x v.cursor.y h1
    exact
      (putCell h _ _ _).trans
        ((mendRow h1 _ _).trans
          ((unpadAbove _ _ _).trans (wrapEnding (Good.unpadAbove v.cursor.y true h2) _)))
  · exact refl

theorem printShift {v : Vt} (h : Good v) (w : Nat) : Grows v (v.printShift w) :=
  frame h (by rw [frame_printShift])

theorem printPut {v : Vt} (h : Good v) (ch : Char) (w : Nat) : Grows v (v.printPut ch w) :=
  frame h (by rw [frame_printPut])

theorem printMark {v : Vt} (h : Good v) (ch : Char) : Grows v (v.printMark ch) :=
  frame h (by rw [frame_printMark])

theorem printAdvance {v : Vt} (h : Good v) (w : Nat) : Grows v (v.printAdvance w) :=
  frame h (by rw [frame_printAdvance])

/-- An early wrap from the cursor's cell adds what the wrap scrolls off. -/
theorem wrapEarly {v : Vt} (h : Good v) (p : Pen) : Grows v (v.wrapEarly p) := by
  have h1 := Good.putCell v.cursor.x v.cursor.y (Cell.erased p) h
  have h2 := Good.mendRow v.cursor.x v.cursor.y h1
  exact
    (putCell h _ _ _).trans
      ((mendRow h1 _ _).trans
        ((unpadAbove _ _ _).trans (wrapEnding (Good.unpadAbove v.cursor.y true h2) _)))

/-- Laying a glyph of two columns adds nothing. -/
theorem layWide {v : Vt} (h : Good v) (g : Cell) : Grows v (v.layWide g) := by
  unfold Vt.layWide
  dsimp only
  split
  all_goals
    refine Grows.trans ?_ (unpadAbove _ _ _)
    exact frame h rfl

/-- A mark that widens its glyph adds what an early wrap scrolls off. -/
theorem printWiden {v : Vt} (h : Good v) (c : Char) : Grows v (v.printWiden c) := by
  have hw :
    Good
      { v with
        cursor :=
          { v.cursor with
            x := v.markCol, pending := false, armed := false } } :=
    Good.set_cursor v _ (Good.markCol_lt h) h.curY h.originIn (Good.pend_of_false rfl)
      (Good.arm_of_false rfl) h
  have hf :
    Grows v
      { v with
        cursor :=
          { v.cursor with
            x := v.markCol, pending := false, armed := false } } :=
    frame h rfl
  unfold Vt.printWiden
  dsimp only
  split
  · exact hf.trans (layWide hw _)
  · split
    · exact (hf.trans (wrapEarly hw _)).trans (layWide (Good.wrapEarly _ hw) _)
    · exact refl

theorem print {v : Vt} (h : Good v) (ch : Char) : Grows v (v.print ch) := by
  have hm :
    Grows v
      (if v.widens (v.printChar ch) = true then v.printWiden (v.printChar ch)
      else v.printMark (v.printChar ch)) := by
    split
    · exact printWiden h _
    · exact printMark h _
  unfold Vt.print
  dsimp only
  split
  · split
    · exact hm.withLast _
    · exact hm
  · have h1 := Good.printWrap h
    have h2 := Good.printWideWrap (charWidth (v.printChar ch)) h1
    have h3 := Good.printShift (charWidth (v.printChar ch)) h2
    have h4 := Good.printPut (v.printChar ch) (charWidth (v.printChar ch)) h3
    exact
      Grows.withLast
        ((printWrap h).trans
          ((printWideWrap h1 _).trans
            ((printShift h2 _).trans
              ((printPut h3 _ _).trans ((printAdvance h4 _).trans (unpadAbove _ _ _))))))
        _

theorem acceptChar {v : Vt} (h : Good v) (n : Nat) : Grows v (v.acceptChar n) := by
  unfold Vt.acceptChar
  split
  · exact refl
  · split <;> exact print h _

/-- A dispatch keeps the history unless it is an `ED` whose first parameter is 3. -/
theorem csiDispatch {v : Vt} (h : Good v) (s : CsiState) (final : UInt8)
    (hsafe : final = 0x4A → s.ignore = false → s.arg 0 0 ≠ 3) :
    Grows v (v.csiDispatch s final) := by
  unfold Vt.csiDispatch
  split
  · exact refl
  · next hi =>
      have hi' : s.ignore = false := (CsiState.of_gate hi).1
      dsimp only
      split
      -- `ED`, the eleventh final, is the one dispatch that may erase the history
      case h_11 =>
        split
        · exact (eraseScreen h _ (hsafe rfl hi')).trans (clearPending (Good.eraseScreen _ h))
        · exact eraseScreen h _ (hsafe rfl hi')
      -- ICH, DCH and ECH, the first, fifteenth and eighteenth, drop a pending wrap
      case h_1 => exact (insertChars h _).trans (clearPending (Good.insertChars _ h))
      case h_15 => exact (deleteChars h _).trans (clearPending (Good.deleteChars _ h))
      case h_18 => exact (eraseChars h _).trans (clearPending (Good.eraseChars _ h))
      all_goals
        repeat' split
        all_goals
          with_reducible
            first
            | exact insertChars h _
            | exact moveRel h _ _
            | exact moveRelReturn h _ _
            | exact setCol h _
            | exact moveTo h _ _
            | exact repeatAtMost h _ _ (fun _ hw => tab hw) (fun _ hw => Good.tab hw)
            | exact repeatAtMost h _ _ (fun _ hw => backTab hw) (fun _ hw => Good.backTab hw)
            | exact repeatAtMost h _ _ (fun _ hw => scrollUp hw) (fun _ hw => Good.scrollUp hw)
            | exact repeatAtMost h _ _ (fun _ hw => scrollDown hw) (fun _ hw => Good.scrollDown hw)
            | exact eraseLine h _
            | exact insertLines h _
            | exact deleteLines h _
            | exact deleteChars h _
            | exact eraseChars h _
            | exact (eraseLine h _).trans (clearPending (Good.eraseLine _ h))
            | exact setModes h _ _ _
            | exact applySgr h _
            | exact repeatAtMost h _ _ (fun _ hw => print hw _) (fun _ hw => Good.print _ hw)
            | exact frame h (by rw [frame_moveTo])
            | exact frame h rfl
            |
              exact
                foldl (fun w (p : Nat × Bool) hw => restoreMode hw p.1)
                  (fun w (p : Nat × Bool) hw => Good.restoreMode p.1 hw) _ h
            |
              exact
                foldl (fun w (p : Nat × Bool) hw => saveMode hw p.1)
                  (fun w (p : Nat × Bool) hw => Good.saveMode p.1 hw) _ h

theorem ctl {v : Vt} (h : Good v) (b : UInt8) : Grows v (v.ctl b) := by
  unfold Vt.ctl
  split
  all_goals
    with_reducible
      first
      | exact backspace h
      | exact tab h
      | exact lineFeed h
      | exact carriageReturn h
      | exact print h _
      | exact frame h rfl

theorem oscFinish {v : Vt} (h : Good v) (acc : Array UInt8) : Grows v (v.oscFinish acc) :=
  frame h (by rw [frame_oscFinish])

/-- A collector whose first parameter may yet be 3: its first closed parameter is 3, or the one
being read is. -/
def Dangerous (s : CsiState) : Prop := (s.params.getD 0 (0, false)).1 = 3 ∨ s.cur = 3

/-- An `ED` asks for mode 3 only when its first parameter is 3. -/
theorem arg_three {s : CsiState} (h : s.arg 0 0 = 3) : (s.params.getD 0 (0, false)).1 = 3 := by
  unfold CsiState.arg at h
  split at h <;> omega

/-- The first entry of an array after a push: the pushed one when the array was empty. -/
theorem getD_push_zero (a : Array (Nat × Bool)) (x : Nat × Bool) :
    ((a.push x).getD 0 (0, false)).1 = 3 → (a.getD 0 (0, false)).1 = 3 ∨ x.1 = 3 := by
  intro h
  by_cases ha : a.size = 0
  · right
    rw [Array.eq_empty_of_size_eq_zero ha] at h
    simpa using h
  · left
    have hpos : 0 < a.size := Nat.pos_of_ne_zero ha
    simpa [Array.getD, hpos, Array.getElem_push_lt hpos] using h

/-- A parameter byte after an intermediate byte asks for no mode 3 that the collector did not
already hold. -/
theorem dangerous_late {s : CsiState} (h : Dangerous s.late) : Dangerous s := by
  unfold Dangerous at h ⊢
  rwa [CsiState.late_params, CsiState.late_cur] at h

/-- A private marker asks for no mode 3 that the collector did not already hold. -/
theorem dangerous_mark {s : CsiState} {b : UInt8} (h : Dangerous (s.mark b)) : Dangerous s := by
  unfold Dangerous at h ⊢
  rwa [CsiState.mark_params, CsiState.mark_cur] at h

/-- Closing the parameter being read keeps a collector whose first parameter is 3 dangerous. -/
theorem dangerous_csiPush {s : CsiState} (sub : Bool) (h : Dangerous (csiPush s sub)) :
    Dangerous s := by
  unfold csiPush at h
  unfold Dangerous at h ⊢
  split at h
  · simp only at h
    omega
  · simp only at h
    rcases h with h | h
    · rcases getD_push_zero _ _ h with h | h
      · exact Or.inl h
      · exact
          Or.inr
            (by
              simp at h; omega)
    · omega

/-- A final byte dispatches the first parameter its collector held. -/
theorem csiFinish {v : Vt} (h : Good v) (s : CsiState) (final : UInt8)
    (hsafe : final = 0x4A → ¬Dangerous s) : Grows v (v.csiFinish s final) := by
  unfold Vt.csiFinish
  dsimp only
  refine (csiDispatch h _ _ fun hf hi h3 => hsafe hf ?_).trans (frame (Good.csiDispatch _ _ h) rfl)
  have h3' := arg_three h3
  revert hi h3'
  split
  · split
    · intro hi; simp at hi
    · intro _ h3'
      unfold Dangerous
      rcases getD_push_zero _ _ h3' with h | h
      · exact Or.inl h
      · exact
          Or.inr
            (by
              simp at h; omega)
  · split
    · next hnil =>
        intro _ h3'
        have : s.params = #[] := by
          rw [← Array.toList_inj]; simpa using hnil
        simp [this] at h3'
    · intro _ h3'
      exact dangerous_csiPush false (Or.inl h3')

theorem stepGround {v : Vt} (h : Good v) (b : UInt8) : Grows v (v.stepGround b) := by
  -- Follow the dispatch, as `Good.stepGround` does: a mismatched alternative unfolds `print`.
  unfold Vt.stepGround
  split
  · exact frame h rfl
  split
  · exact ctl h _
  split
  · exact refl
  split
  · exact acceptChar h _
  split
  · split
    · exact
        (frame (w :=
              { v with
                u8need := 0, u8acc := 0 })
              h rfl).trans
          (acceptChar (Good.set_u8 0 0 (by omega) h) _)
    · exact frame h rfl
  split
  · exact print h _
  split
  · exact frame h rfl
  split
  · exact frame h rfl
  split
  · exact frame h rfl
  · exact print h _

/-- CAN and SUB cancel the sequence, back in ground, where SUB prints `␦`. -/
theorem cancel {v : Vt} (h : Good v) (b : UInt8) : Grows v (v.cancel b) :=
  (frame (w := { v with pstate := .ground }) h rfl).trans (ctl (Good.set_ground h) b)

/-- A byte from 0x80 that a sequence does not fold keeps the history. -/
theorem high {v : Vt} (h : Good v) (p : PState) (b : UInt8) : Grows v (v.high p b) := frame h rfl

/-- After ESC, a byte keeps the history unless it reads as the `c` of RIS. -/
theorem stepEsc {v : Vt} (h : Good v) (b : UInt8) (hb : fold b ≠ 0x63) : Grows v (v.stepEsc b) := by
  unfold Vt.stepEsc
  dsimp only
  generalize fold b = c at hb ⊢
  split
  · exact cancel h _
  split
  · exact high h _ _
  repeat' split
  all_goals
    with_reducible
      first
      | exact absurd rfl hb
      | exact (lineFeed h).trans (frame (Good.lineFeed h) rfl)
      |
        exact
          (carriageReturn h).trans
            ((lineFeed (Good.carriageReturn h)).trans
              (frame (Good.lineFeed (Good.carriageReturn h)) rfl))
      | exact (reverseIndex h).trans (frame (Good.reverseIndex h) rfl)
      | exact ctl h _
      | exact frame h rfl

theorem stepEscInter {v : Vt} (h : Good v) (i b : UInt8) : Grows v (v.stepEscInter i b) := by
  unfold Vt.stepEscInter
  dsimp only
  generalize fold b = c
  repeat' split
  all_goals
    with_reducible
      first
      | exact cancel h _
      | exact high h _ _
      | exact ctl h _
      | exact frame h rfl

theorem stepCsi {v : Vt} (h : Good v) (s : CsiState) (b : UInt8)
    (hsafe : fold b = 0x4A → ¬Dangerous s) : Grows v (v.stepCsi s b) := by
  unfold Vt.stepCsi
  dsimp only
  generalize fold b = c at hsafe ⊢
  by_cases h1 : (c == 0x18 || c == 0x1A) = true
  · rw [ite_eq_left h1]
    exact cancel h _
  rw [ite_eq_right h1]
  by_cases h2 : 0x80 ≤ c
  · rw [ite_eq_left h2]
    exact high h _ _
  rw [ite_eq_right h2]
  repeat' split
  all_goals
    with_reducible
      first
      | exact csiFinish h _ _ hsafe
      | exact .of_eq (sb_csiInterEnd _ _ _)
      | exact ctl h _
      | exact refl
      | exact frame h rfl

/-- An OSC's ESC meets a byte: it keeps the history unless the byte reads as the `c` of RIS. -/
theorem oscEscape {v : Vt} (h : Good v) (acc : Array UInt8) (b : UInt8) (hb : fold b ≠ 0x63) :
    Grows v (v.oscEscape acc b) := by
  unfold Vt.oscEscape
  split
  · exact high h _ _
  split
  · exact oscFinish h _
  split
  · exact refl
  split
  · exact ctl h _
  · exact
      (frame (w := { v with pstate := .esc }) h rfl).trans (stepEsc (Good.set_pstate_esc h) b hb)

theorem stepOsc {v : Vt} (h : Good v) (acc : Array UInt8) (e : Bool) (b : UInt8)
    (hb : e = true → fold b ≠ 0x63) : Grows v (v.stepOsc acc e b) := by
  unfold Vt.stepOsc
  split
  · exact cancel h _
  split
  · next he =>
      exact
        oscEscape h acc _
          (by
            rw [fold_fold]; exact hb he)
  repeat' split
  all_goals
    first
    | exact oscFinish h _
    | exact frame h rfl

/-- A string's ESC meets a byte: it keeps the history unless the byte reads as the `c` of RIS. -/
theorem strEscape {v : Vt} (h : Good v) (sos : Bool) (b : UInt8) (hb : fold b ≠ 0x63) :
    Grows v (v.strEscape sos b) := by
  unfold Vt.strEscape
  split
  · exact high h _ _
  split
  · exact frame h rfl
  split
  · exact refl
  split
  · exact ctl h _
  · exact
      (frame (w := { v with pstate := .esc }) h rfl).trans (stepEsc (Good.set_pstate_esc h) b hb)

theorem stepStr {v : Vt} (h : Good v) (sos e : Bool) (b : UInt8) (hb : e = true → fold b ≠ 0x63) :
    Grows v (v.stepStr sos e b) := by
  unfold Vt.stepStr
  split
  · exact cancel h _
  split
  · next he =>
      exact
        strEscape h sos _
          (by
            rw [fold_fold]; exact hb he)
  split
  · exact frame h rfl
  split
  · exact ctl h _
  · exact frame h rfl

/-- A byte that does not continue the character the decoder holds prints U+FFFD. -/
theorem abortUtf8 {v : Vt} (h : Good v) (b : UInt8) : Grows v (v.abortUtf8 b) := by
  unfold Vt.abortUtf8
  split
  · exact
      (frame (w :=
            { v with
              u8need := 0, u8acc := 0 })
            h rfl).trans
        (print (Good.set_u8 0 0 (by omega) h) _)
  · exact refl

/-- A held C1 byte meets the byte after it, which keeps the history. -/
theorem resume {v : Vt} (h : Good v) (b : UInt8) : Grows v (v.resume b) := by
  unfold Vt.resume
  split <;> exact frame h rfl

/-- REP's character, the one field a step settles after its arm, is no part of the history. -/
theorem settle {v w : Vt} (p : Bool) (h : Grows v w) : Grows v (Vt.settle p w) := h

/-- **One byte moves along `Grows`** unless it reads as the `J` of a collector whose first
parameter may be 3, or as the `c` of an `ESC c`, the ESC a string's or with a C1 byte held after
it. -/
theorem step {v : Vt} (h : Good v) (b : UInt8)
    (hsafe : ∀ s, csiOf v.pstate = some s → fold b = 0x4A → ¬Dangerous s)
    (hris : escaped v.pstate = true → fold b ≠ 0x63) : Grows v (v.step b) := by
  have hr := Good.resume b h
  have ha := Good.abortUtf8 b hr
  have hin := resume_in v b
  unfold Vt.step
  dsimp only
  refine settle _ ((resume h b).trans ((abortUtf8 hr b).trans ?_))
  split
  · exact stepGround ha b
  · next heq =>
      refine stepEsc ha b (hris ?_)
      rcases hin _ ((ps_abortUtf8 _ _).symm.trans heq) nofun with e | e <;> rw [e] <;> rfl
  · exact stepEscInter ha _ b
  · next s heq =>
      refine stepCsi ha s b (hsafe s ?_)
      rcases hin _ ((ps_abortUtf8 _ _).symm.trans heq) nofun with e | e <;> rw [e] <;> rfl
  · next acc e heq =>
      refine stepOsc ha acc e b fun he => hris ?_
      subst he
      rcases hin _ ((ps_abortUtf8 _ _).symm.trans heq) nofun with e | e <;> rw [e] <;> rfl
  · next sos e heq =>
      refine stepStr ha sos e b fun he => hris ?_
      subst he
      rcases hin _ ((ps_abortUtf8 _ _).symm.trans heq) nofun with e | e <;> rw [e] <;> rfl
  · exact frame ha rfl

end Grows

/-! ## The scan keeps up with the parser -/

/-- The scan keeps up with the parser `v`: inside a control sequence, or with a C1 byte held in
one (`csiOf`), the scan is inside one too, and has seen a `3` whenever the sequence's first
parameter may be 3; after an ESC (`escaped`), the scan is after one too. -/
def Tracks (scan : EraseScan) (v : Vt) : Prop :=
  (∀ s,
      csiOf v.pstate = some s →
        ∃ three, scan = .inside three ∧ (Grows.Dangerous s → three = true)) ∧
    (escaped v.pstate = true → scan = .escape)

/-- Between sequences the parser collects nothing, so any scan keeps up with it. -/
theorem tracks_ground {v : Vt} (hg : v.pstate = .ground) (scan : EraseScan) : Tracks scan v := by
  refine ⟨fun s hs => ?_, fun hs => ?_⟩
  · rw [hg] at hs
    simp [csiOf, csiAt] at hs
  · rw [hg] at hs
    simp [escaped, escAt] at hs

/-- CAN and SUB leave the parser in ground. -/
theorem ps_cancel (v : Vt) (b : UInt8) : (v.cancel b).pstate = .ground := by
  unfold Vt.cancel
  exact ps_ctl _ b

/-- A byte from 0x80 that a sequence does not fold holds it behind a C1 byte, or drops it. -/
theorem ps_high (v : Vt) (p : PState) (b : UInt8) :
    (v.high p b).pstate = if b < 0xA0 then .c1 p else .ground := rfl

/-- A byte below SP is its fold's only source. -/
theorem fold_eq_low {b c : UInt8} (h : fold b = c) (hc : c < 0x20) : b = c := by
  unfold fold at h
  split at h
  · next hr =>
      exfalso
      obtain ⟨h1, h2⟩ := hr
      subst h
      simp only [UInt8.lt_iff_toNat_lt, UInt8.le_iff_toNat_le, UInt8.reduceToNat] at h1 h2 hc
      rw [UInt8.toNat_sub_of_le _ _
          (by
            simp only [UInt8.le_iff_toNat_le, UInt8.reduceToNat]; omega)] at hc
      simp only [UInt8.reduceToNat] at hc
      omega
  · exact h

/-- From ground, only ESC leaves it, for the state after an ESC. -/
theorem stepGround_ps (w : Vt) (b : UInt8) :
    (w.stepGround b).pstate = .esc ∨ (w.stepGround b).pstate = w.pstate := by
  by_cases hb : b = 0x1B
  · subst hb
    left
    unfold Vt.stepGround
    rw [ite_eq_left (by decide)]
  · exact .inr (ps_stepGround w b hb)

/-- The step's parser state is its arm's, the arm of the state the byte is read in. -/
theorem ps_step (v : Vt) (b : UInt8) :
    (v.step b).pstate =
      (match (v.resume b).pstate with
        | .ground => ((v.resume b).abortUtf8 b).stepGround b
        | .esc => ((v.resume b).abortUtf8 b).stepEsc b
        | .escInter i => ((v.resume b).abortUtf8 b).stepEscInter i b
        | .csi s => ((v.resume b).abortUtf8 b).stepCsi s b
        | .osc acc esc => ((v.resume b).abortUtf8 b).stepOsc acc esc b
        | .str sos esc => ((v.resume b).abortUtf8 b).stepStr sos esc b
        | .c1 _ => { (v.resume b).abortUtf8 b with pstate := .ground }).pstate := by
  unfold Vt.step
  dsimp only
  rw [ps_abortUtf8]
  rfl

/-- After ESC, the parser stays after one only on a byte that reads as ESC, a control or DEL, or
holds a C1 byte. -/
theorem stepEsc_escaped {w : Vt} {b : UInt8} (h : escaped (w.stepEsc b).pstate = true) :
    (fold b < 0x20 ∨ fold b = 0x7F ∨ 0x80 ≤ fold b) ∧ fold b ≠ 0x18 ∧ fold b ≠ 0x1A := by
  unfold Vt.stepEsc at h
  dsimp only at h
  generalize fold b = c at h ⊢
  split at h
  · rw [ps_cancel] at h
    simp [escaped, escAt] at h
  next
    hc =>
    have hc' : c ≠ 0x18 ∧ c ≠ 0x1A := by
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hc
      exact hc
    split at h
    · next h80 => exact ⟨.inr (.inr h80), hc'⟩
    next h80 =>
      split at h
      all_goals
        first
        | (simp [escaped, escAt, Vt.init] at h; done)
        | decide
        | ( split at h
            · simp [escaped, escAt] at h
            · split at h
              · simp [escaped, escAt] at h
              · rename_i h1 h2
                refine ⟨?_, hc'⟩
                simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt8.le_iff_toNat_le,
                  UInt8.lt_iff_toNat_lt, UInt8.reduceToNat, ← UInt8.toNat_inj, not_and,
                  Nat.not_le] at *
                omega)

/-- After ESC only a byte that reads as `[` begins a control sequence, with nothing collected. -/
theorem stepEsc_csi {w : Vt} (hp : w.pstate = .esc) {b : UInt8} {s : CsiState}
    (h : csiOf (w.stepEsc b).pstate = some s) : fold b = 0x5B ∧ s = {} := by
  unfold Vt.stepEsc at h
  dsimp only at h
  generalize fold b = c at h ⊢
  split at h
  · rw [ps_cancel] at h
    simp [csiOf, csiAt] at h
  split at h
  · rw [ps_high] at h
    split at h <;> simp [csiOf, csiAt] at h
  split at h
  all_goals
    first
    | exact ⟨rfl, (Option.some.inj h).symm⟩
    | (simp [csiOf, csiAt, Vt.init] at h; done)
    | (rw [hp] at h; simp [csiOf, csiAt] at h; done)
    | ( split at h
        · simp [csiOf, csiAt] at h
        · split at h
          · simp [csiOf, csiAt] at h
          · rw [ps_ctl, hp] at h
            simp [csiOf, csiAt] at h)

/-- After an intermediate byte only a byte that reads as ESC returns the parser to after an
ESC, -/
theorem stepEscInter_escaped {w : Vt} {i : UInt8} (hp : w.pstate = .escInter i) {b : UInt8}
    (h : escaped (w.stepEscInter i b).pstate = true) : fold b = 0x1B := by
  unfold Vt.stepEscInter at h
  dsimp only at h
  generalize fold b = c at h ⊢
  repeat' split at h
  all_goals
    first
    | (rw [ps_cancel] at h; simp [escaped, escAt] at h; done)
    | (rw [ps_high] at h; split at h <;> simp [escaped, escAt] at h; done)
    | (rw [ps_ctl, hp] at h; simp [escaped, escAt] at h; done)
    | (simp [escaped, escAt] at h; done)
    | (rename_i he; simpa using he)

/-- …and none begins a control sequence. -/
theorem stepEscInter_csi {w : Vt} {i : UInt8} (hp : w.pstate = .escInter i) (b : UInt8)
    (s : CsiState) : csiOf (w.stepEscInter i b).pstate ≠ some s := by
  intro h
  unfold Vt.stepEscInter at h
  dsimp only at h
  generalize fold b = c at h
  repeat' split at h
  all_goals
    first
    | (rw [ps_cancel] at h; simp [csiOf, csiAt] at h; done)
    | (rw [ps_high] at h; split at h <;> simp [csiOf, csiAt] at h; done)
    | (rw [ps_ctl, hp] at h; simp [csiOf, csiAt] at h; done)
    | (simp [csiOf, csiAt] at h; done)

/-- Inside a control sequence only a byte that reads as ESC leaves the parser after an ESC. -/
theorem stepCsi_escaped {w : Vt} {s : CsiState} (hp : w.pstate = .csi s) {b : UInt8}
    (h : escaped (w.stepCsi s b).pstate = true) : fold b = 0x1B := by
  unfold Vt.stepCsi at h
  dsimp only at h
  generalize fold b = c at h ⊢
  by_cases h1 : (c == 0x18 || c == 0x1A) = true
  · rw [ite_eq_left h1, ps_cancel] at h
    simp [escaped, escAt] at h
  rw [ite_eq_right h1] at h
  by_cases h2 : 0x80 ≤ c
  · rw [ite_eq_left h2, ps_high] at h
    split at h <;> simp [escaped, escAt] at h
  rw [ite_eq_right h2] at h
  repeat' split at h
  all_goals
    first
    | (rw [ps_csiInterEnd] at h; simp [escaped, escAt] at h; done)
    | (simp [Vt.csiFinish, escaped, escAt] at h; done)
    | (rw [ps_ctl, hp] at h; simp [escaped, escAt] at h; done)
    | (rw [hp] at h; simp [escaped, escAt] at h; done)
    | (simp [escaped, escAt] at h; done)
    | (rename_i he; simpa using he)

/-- A byte's value, compared in `Nat`. -/
theorem u8_le {a b : UInt8} : a ≤ b ↔ a.toNat ≤ b.toNat := UInt8.le_iff_toNat_le

/-- Inside a control sequence, the parser stays inside one, a C1 byte held in it included, only on
a byte that reads below `@`, as DEL or from 0x80, other than `[`, ESC, CAN and SUB, and a first
parameter of 3 appears only on a byte that reads as `3`. -/
theorem stepCsi_csi {w : Vt} {s s' : CsiState} (hp : w.pstate = .csi s) {b : UInt8}
    (h : csiOf (w.stepCsi s b).pstate = some s') :
    (fold b < 0x40 ∨ fold b = 0x7F ∨ 0x80 ≤ fold b) ∧
      fold b ≠ 0x5B ∧
      fold b ≠ 0x1B ∧
      fold b ≠ 0x18 ∧ fold b ≠ 0x1A ∧ (Grows.Dangerous s' → Grows.Dangerous s ∨ fold b = 0x33) := by
  unfold Vt.stepCsi at h
  dsimp only at h
  generalize fold b = c at h ⊢
  by_cases hc : (c == 0x18 || c == 0x1A) = true
  · rw [ite_eq_left hc, ps_cancel] at h
    simp [csiOf, csiAt] at h
  rw [ite_eq_right hc] at h
  have hc' : c ≠ 0x18 ∧ c ≠ 0x1A := by
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hc
    exact hc
  by_cases h80 : 0x80 ≤ c
  · rw [ite_eq_left h80, ps_high] at h
    split at h
    · have hs : s = s' := Option.some.inj h
      subst hs
      refine ⟨.inr (.inr h80), ?_, ?_, hc'.1, hc'.2, fun hd => .inl hd⟩ <;>
        (rintro rfl; revert h80; decide)
    · simp [csiOf, csiAt] at h
  rw [ite_eq_right h80] at h
  have h80' : c.toNat < 0x80 := by
    simp only [UInt8.le_iff_toNat_le, UInt8.reduceToNat] at h80
    omega
  have low : c.toNat < 0x40 → 0x20 ≤ c.toNat → c < 0x40 ∧ c ≠ 0x5B ∧ c ≠ 0x1B := fun hb h20 =>
    ⟨UInt8.lt_iff_toNat_lt.mpr (by simpa using hb), by
      rintro rfl; simp at hb, by
      rintro rfl; simp at h20⟩
  split at h
  · rename_i hd
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, u8_le, UInt8.reduceToNat] at hd
    have hs := Option.some.inj h
    subst hs
    obtain ⟨hlt, hne, hne'⟩ := low (by omega) (by omega)
    refine ⟨Or.inl hlt, hne, hne', hc'.1, hc'.2, fun hd' => ?_⟩
    replace hd' := Grows.dangerous_late hd'
    unfold Grows.Dangerous at hd' ⊢
    rcases hd' with hd' | hd'
    · exact Or.inl (Or.inl hd')
    · right
      simp only at hd'
      apply UInt8.toNat_inj.mp
      simp only [UInt8.reduceToNat]
      omega
  split at h
  · rename_i hsemi
    have hs := Option.some.inj h
    subst hs
    simp only [beq_iff_eq] at hsemi
    subst hsemi
    exact
      ⟨Or.inl (by decide), by decide, by decide, by decide, by decide, fun hd =>
        Or.inl (Grows.dangerous_csiPush false (Grows.dangerous_late hd))⟩
  split at h
  · rename_i hcolon
    have hs := Option.some.inj h
    subst hs
    simp only [beq_iff_eq] at hcolon
    subst hcolon
    exact
      ⟨Or.inl (by decide), by decide, by decide, by decide, by decide, fun hd =>
        Or.inl (Grows.dangerous_csiPush true (Grows.dangerous_late hd))⟩
  split at h
  · rename_i hpriv
    have hs := Option.some.inj h
    subst hs
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, u8_le, UInt8.reduceToNat] at hpriv
    obtain ⟨hlt, hne, hne'⟩ := low (by omega) (by omega)
    exact ⟨Or.inl hlt, hne, hne', hc'.1, hc'.2, fun hd => Or.inl (Grows.dangerous_mark hd)⟩
  split at h
  · rename_i hinter
    have hs := Option.some.inj h
    subst hs
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, u8_le, UInt8.reduceToNat] at hinter
    obtain ⟨hlt, hne, hne'⟩ := low (by omega) (by omega)
    exact ⟨Or.inl hlt, hne, hne', hc'.1, hc'.2, fun hd => Or.inl hd⟩
  split at h
  · split at h
    · rw [ps_csiInterEnd] at h
      simp [csiOf, csiAt] at h
    · simp [Vt.csiFinish, csiOf, csiAt] at h
  split at h
  · simp [csiOf, csiAt] at h
  split at h
  · rename_i hdel
    rw [hp] at h
    have hs := Option.some.inj h
    subst hs
    simp only [beq_iff_eq] at hdel
    subst hdel
    exact ⟨Or.inr (Or.inl rfl), by decide, by decide, by decide, by decide, fun hd => Or.inl hd⟩
  split at h
  · rename_i hesc _ hc0
    rw [ps_ctl, hp] at h
    have hs := Option.some.inj h
    subst hs
    have hc0' : c.toNat < 0x20 := by
      rw [UInt8.lt_iff_toNat_lt] at hc0
      simpa using hc0
    exact
      ⟨Or.inl
          (UInt8.lt_iff_toNat_lt.mpr
            (by
              simp; omega)),
        by
        rintro rfl; simp at hc0', by simpa using hesc, hc'.1, hc'.2, fun hd => Or.inl hd⟩
  · simp [csiOf, csiAt] at h

/-- An OSC's ESC stays one only on a byte that reads as ESC, a control or DEL, or holds a C1
byte; -/
theorem oscEscape_escaped {w : Vt} {acc : Array UInt8} {c : UInt8} (hc : fold c = c)
    (h : escaped (w.oscEscape acc c).pstate = true) : c < 0x20 ∨ c = 0x7F ∨ 0x80 ≤ c := by
  unfold Vt.oscEscape at h
  split at h
  · next h80 => exact .inr (.inr h80)
  split at h
  · rw [Render.ps_oscFinish] at h
    simp [escaped, escAt] at h
  split at h
  · next he =>
      simp only [Bool.or_eq_true, beq_iff_eq] at he
      rcases he with rfl | rfl
      · exact .inl (by decide)
      · exact .inr (.inl rfl)
  split at h
  · next hl => exact .inl hl
  · have := (stepEsc_escaped h).1
    rw [hc] at this
    exact this

/-- …it begins a control sequence only on `[`, with nothing collected. -/
theorem oscEscape_csi {w : Vt} {acc : Array UInt8} (hp : w.pstate = .osc acc true) {c : UInt8}
    (hc : fold c = c) {s : CsiState} (h : csiOf (w.oscEscape acc c).pstate = some s) :
    c = 0x5B ∧ s = {} := by
  unfold Vt.oscEscape at h
  split at h
  · rw [ps_high] at h
    split at h <;> simp [csiOf, csiAt] at h
  split at h
  · rw [Render.ps_oscFinish] at h
    simp [csiOf, csiAt] at h
  split at h
  · rw [hp] at h
    simp [csiOf, csiAt] at h
  split at h
  · rw [ps_ctl, hp] at h
    simp [csiOf, csiAt] at h
  · have := stepEsc_csi (w := { w with pstate := .esc }) rfl h
    rw [hc] at this
    exact this

/-- In an OSC, the parser is after an ESC only on its ESC, or after one, on a byte that reads as
a control or DEL, or holds a C1 byte; CAN and SUB cancel it. -/
theorem stepOsc_escaped {w : Vt} {acc : Array UInt8} {e : Bool} {b : UInt8}
    (h : escaped (w.stepOsc acc e b).pstate = true) :
    b ≠ 0x18 ∧
      b ≠ 0x1A ∧
      ((e = false ∧ b = 0x1B) ∨ (e = true ∧ (fold b < 0x20 ∨ fold b = 0x7F ∨ 0x80 ≤ fold b))) := by
  unfold Vt.stepOsc at h
  split at h
  · rw [ps_cancel] at h
    simp [escaped, escAt] at h
  next
    hc =>
    have hc' : b ≠ 0x18 ∧ b ≠ 0x1A := by
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hc
      exact hc
    refine ⟨hc'.1, hc'.2, ?_⟩
    split at h
    · next he => exact .inr ⟨he, oscEscape_escaped (fold_fold b) h⟩
    next he =>
      left
      refine ⟨by simpa using he, ?_⟩
      split at h
      · rw [Render.ps_oscFinish] at h
        simp [escaped, escAt] at h
      split at h
      · next h1b => simpa using h1b
      split at h <;> simp [escaped, escAt] at h

/-- In an OSC, only its ESC, then `[`, begins a control sequence. -/
theorem stepOsc_csi {w : Vt} {acc : Array UInt8} {e : Bool} (hp : w.pstate = .osc acc e) {b : UInt8}
    {s : CsiState} (h : csiOf (w.stepOsc acc e b).pstate = some s) :
    e = true ∧ fold b = 0x5B ∧ s = {} := by
  unfold Vt.stepOsc at h
  split at h
  · rw [ps_cancel] at h
    simp [csiOf, csiAt] at h
  split at h
  · next he => exact ⟨he, oscEscape_csi (he ▸ hp) (fold_fold b) h⟩
  repeat' split at h
  all_goals
    first
    | (rw [Render.ps_oscFinish] at h; simp [csiOf, csiAt] at h; done)
    | (simp [csiOf, csiAt] at h; done)

/-- A string's ESC stays one only on a byte that reads as ESC, a control or DEL, or holds a C1
byte; -/
theorem strEscape_escaped {w : Vt} {sos : Bool} {c : UInt8} (hc : fold c = c)
    (h : escaped (w.strEscape sos c).pstate = true) : c < 0x20 ∨ c = 0x7F ∨ 0x80 ≤ c := by
  unfold Vt.strEscape at h
  split at h
  · next h80 => exact .inr (.inr h80)
  split at h
  · simp [escaped, escAt] at h
  split at h
  · next he =>
      simp only [Bool.or_eq_true, beq_iff_eq] at he
      rcases he with rfl | rfl
      · exact .inl (by decide)
      · exact .inr (.inl rfl)
  split at h
  · next hl => exact .inl hl
  · have := (stepEsc_escaped h).1
    rw [hc] at this
    exact this

/-- …it begins a control sequence only on `[`, with nothing collected. -/
theorem strEscape_csi {w : Vt} {sos : Bool} (hp : w.pstate = .str sos true) {c : UInt8}
    (hc : fold c = c) {s : CsiState} (h : csiOf (w.strEscape sos c).pstate = some s) :
    c = 0x5B ∧ s = {} := by
  unfold Vt.strEscape at h
  split at h
  · rw [ps_high] at h
    split at h <;> simp [csiOf, csiAt] at h
  split at h
  · simp [csiOf, csiAt] at h
  split at h
  · rw [hp] at h
    simp [csiOf, csiAt] at h
  split at h
  · rw [ps_ctl, hp] at h
    simp [csiOf, csiAt] at h
  · have := stepEsc_csi (w := { w with pstate := .esc }) rfl h
    rw [hc] at this
    exact this

/-- In another string, the parser is after an ESC only on its ESC, or after one, on a byte that
reads as a control or DEL, or holds a C1 byte; CAN and SUB cancel it. -/
theorem stepStr_escaped {w : Vt} {sos e : Bool} (hp : w.pstate = .str sos e) {b : UInt8}
    (h : escaped (w.stepStr sos e b).pstate = true) :
    b ≠ 0x18 ∧
      b ≠ 0x1A ∧
      ((e = false ∧ b = 0x1B) ∨ (e = true ∧ (fold b < 0x20 ∨ fold b = 0x7F ∨ 0x80 ≤ fold b))) := by
  unfold Vt.stepStr at h
  split at h
  · rw [ps_cancel] at h
    simp [escaped, escAt] at h
  next
    hc =>
    have hc' : b ≠ 0x18 ∧ b ≠ 0x1A := by
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hc
      exact hc
    refine ⟨hc'.1, hc'.2, ?_⟩
    split at h
    · next he => exact .inr ⟨he, strEscape_escaped (fold_fold b) h⟩
    next he =>
      left
      refine ⟨by simpa using he, ?_⟩
      split at h
      · next h1b => simpa using h1b
      split at h
      · rw [ps_ctl, hp] at h
        simp [escaped, escAt] at h
        exact absurd h he
      · simp [escaped, escAt] at h

/-- In another string, only its ESC, then `[`, begins a control sequence. -/
theorem stepStr_csi {w : Vt} {sos e : Bool} (hp : w.pstate = .str sos e) {b : UInt8} {s : CsiState}
    (h : csiOf (w.stepStr sos e b).pstate = some s) : e = true ∧ fold b = 0x5B ∧ s = {} := by
  unfold Vt.stepStr at h
  split at h
  · rw [ps_cancel] at h
    simp [csiOf, csiAt] at h
  split at h
  · next he => exact ⟨he, strEscape_csi (he ▸ hp) (fold_fold b) h⟩
  split at h
  · simp [csiOf, csiAt] at h
  split at h
  · rw [ps_ctl, hp] at h
    simp [csiOf, csiAt] at h
  · simp [csiOf, csiAt] at h

/-- A byte that is not CAN or SUB does not read as one. -/
theorem ne_of_fold_ne {b c : UInt8} (h : fold b ≠ c) (hc : c < 0xA0) : b ≠ c := by
  rintro rfl
  exact h (fold_of_lt hc)

/-- After a byte the parser is after an ESC (`escaped`) only on that ESC, or, after one, on a
byte that reads as a control, DEL or a byte from 0x80, CAN and SUB excepted. -/
theorem escaped_of_step {v : Vt} {b : UInt8} (h : escaped (v.step b).pstate = true) :
    b = 0x1B ∨
      (escaped v.pstate = true ∧
        (fold b < 0x20 ∨ fold b = 0x7F ∨ 0x80 ≤ fold b) ∧ b ≠ 0x18 ∧ b ≠ 0x1A) := by
  by_cases hb : b = 0x1B
  · exact .inl hb
  right
  have hin := resume_in v b
  have hw : ∀ p, (v.resume b).pstate = p → ((v.resume b).abortUtf8 b).pstate = p := fun p hp =>
    (ps_abortUtf8 _ _).trans hp
  rw [ps_step] at h
  split at h
  · next hr =>
      rw [ps_stepGround _ b hb, hw _ hr] at h
      simp [escaped, escAt] at h
  · next hr =>
      obtain ⟨hf, h18, h1a⟩ := stepEsc_escaped h
      refine ⟨?_, hf, ne_of_fold_ne h18 (by decide), ne_of_fold_ne h1a (by decide)⟩
      rcases hin _ hr nofun with e | e <;> rw [e] <;> rfl
  · next i hr => exact absurd (fold_eq_low (stepEscInter_escaped (hw _ hr) h) (by decide)) hb
  · next s hr => exact absurd (fold_eq_low (stepCsi_escaped (hw _ hr) h) (by decide)) hb
  · next acc e hr =>
      obtain ⟨h18, h1a, ⟨-, h1b⟩ | ⟨he, hf⟩⟩ := stepOsc_escaped h
      · exact absurd h1b hb
      · subst he
        refine ⟨?_, hf, h18, h1a⟩
        rcases hin _ hr nofun with e | e <;> rw [e] <;> rfl
  · next sos e hr =>
      obtain ⟨h18, h1a, ⟨-, h1b⟩ | ⟨he, hf⟩⟩ := stepStr_escaped (hw _ hr) h
      · exact absurd h1b hb
      · subst he
        refine ⟨?_, hf, h18, h1a⟩
        rcases hin _ hr nofun with e | e <;> rw [e] <;> rfl
  · simp [escaped, escAt] at h

/-- After a byte the parser is inside a control sequence only after an ESC, on a byte that reads
as `[`, with nothing collected, or inside one, on a byte that reads below `@`, as DEL or from
0x80, other than `[`, ESC, CAN and SUB, and a first parameter of 3 appears only on a byte that
reads as `3`. -/
theorem csi_of_step {v : Vt} {b : UInt8} {s' : CsiState} (h : csiOf (v.step b).pstate = some s') :
    (escaped v.pstate = true ∧ fold b = 0x5B ∧ s' = {}) ∨
      ∃ s,
        csiOf v.pstate = some s ∧
          (fold b < 0x40 ∨ fold b = 0x7F ∨ 0x80 ≤ fold b) ∧
          fold b ≠ 0x5B ∧
          b ≠ 0x1B ∧
          b ≠ 0x18 ∧ b ≠ 0x1A ∧ (Grows.Dangerous s' → Grows.Dangerous s ∨ fold b = 0x33) := by
  have hin := resume_in v b
  have hw : ∀ p, (v.resume b).pstate = p → ((v.resume b).abortUtf8 b).pstate = p := fun p hp =>
    (ps_abortUtf8 _ _).trans hp
  rw [ps_step] at h
  split at h
  · next hr =>
      rcases stepGround_ps ((v.resume b).abortUtf8 b) b with e | e
      · rw [e] at h
        simp [csiOf, csiAt] at h
      · rw [e, hw _ hr] at h
        simp [csiOf, csiAt] at h
  · next hr =>
      left
      obtain ⟨hf, hs⟩ := stepEsc_csi (hw _ hr) h
      refine ⟨?_, hf, hs⟩
      rcases hin _ hr nofun with e | e <;> rw [e] <;> rfl
  · next i hr => exact absurd h (stepEscInter_csi (hw _ hr) b s')
  · next s hr =>
      right
      obtain ⟨hl, h5b, h1b, h18, h1a, hd⟩ := stepCsi_csi (hw _ hr) h
      refine
        ⟨s, ?_, hl, h5b, ne_of_fold_ne h1b (by decide), ne_of_fold_ne h18 (by decide),
          ne_of_fold_ne h1a (by decide), hd⟩
      rcases hin _ hr nofun with e | e <;> rw [e] <;> rfl
  · next acc e hr =>
      left
      obtain ⟨he, hf, hs⟩ := stepOsc_csi (hw _ hr) h
      subst he
      refine ⟨?_, hf, hs⟩
      rcases hin _ hr nofun with e | e <;> rw [e] <;> rfl
  · next sos e hr =>
      left
      obtain ⟨he, hf, hs⟩ := stepStr_csi (hw _ hr) h
      subst he
      refine ⟨?_, hf, hs⟩
      rcases hin _ hr nofun with e | e <;> rw [e] <;> rfl
  · simp [csiOf, csiAt] at h

/-- **The scan keeps up with the parser** across one byte. -/
theorem tracks_step {v : Vt} {scan : EraseScan} (ht : Tracks scan v) (b : UInt8) :
    Tracks (scan.next b) (v.step b) := by
  refine ⟨fun s' hs' => ?_, fun hs' => ?_⟩
  · rcases csi_of_step hs' with ⟨he, hf, rfl⟩ | ⟨s, hs, hl, h5b, h1b, h18, h1a, hd⟩
    · refine ⟨false, ?_, fun hd => ?_⟩
      · rw [ht.2 he]
        have h1b : b ≠ 0x1B := by
          rintro rfl
          exact absurd hf (by decide)
        have hcs : ¬(b = 0x18 ∨ b = 0x1A) := by rintro (rfl | rfl) <;> exact absurd hf (by decide)
        unfold EraseScan.next
        rw [ite_eq_right h1b, ite_eq_right hcs, ite_eq_left hf]
      · simp [Grows.Dangerous] at hd
    · obtain ⟨three, hscan, hthree⟩ := ht.1 s hs
      refine ⟨three || fold b == 0x33, ?_, fun hd' => ?_⟩
      · rw [hscan]
        have hcs : ¬(b = 0x18 ∨ b = 0x1A) := by rintro (e | e) <;> contradiction
        unfold EraseScan.next
        rw [ite_eq_right h1b, ite_eq_right hcs, ite_eq_right h5b]
        dsimp only
        rw [ite_eq_left hl]
      · rcases hd hd' with hd | h3
        · simp [hthree hd]
        · simp [h3]
  · by_cases hb : b = 0x1B
    · unfold EraseScan.next
      rw [ite_eq_left hb]
    rcases escaped_of_step hs' with hb' | ⟨he, hl, h18, h1a⟩
    · exact absurd hb' hb
    have h5b : fold b ≠ 0x5B := by
      intro e
      rw [e] at hl
      revert hl
      decide
    have hcs : ¬(b = 0x18 ∨ b = 0x1A) := by rintro (e | e) <;> contradiction
    rw [ht.2 he]
    unfold EraseScan.next
    rw [ite_eq_right hb, ite_eq_right hcs, ite_eq_right h5b]
    dsimp only
    rw [ite_eq_left hl]

/-- **Output in which the scan finds no erase request keeps the history.** -/
theorem feed_grows {v : Vt} (h : Good v) {scan : EraseScan} (ht : Tracks scan v)
    (bytes : List UInt8) (hb : scan.finds bytes = false) : Grows v (v.feed bytes) := by
  induction bytes generalizing v scan with
  | nil => exact Grows.refl
  | cons b bs
    ih =>
    simp only [EraseScan.finds, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hb
    obtain ⟨⟨hnot, hnot'⟩, hrest⟩ := hb
    rw [feed_cons]
    refine
      (Grows.step h b (fun s hs hJ hd => hnot ?_) fun he hc => hnot' ⟨ht.2 he, hc⟩).trans
        (ih (Good.step b h) (tracks_step ht b) hrest)
    obtain ⟨three, hscan, hthree⟩ := ht.1 s hs
    exact ⟨by rw [hscan, hthree hd], hJ⟩

/-! ## What a terminal's history does -/

/-- **Output only adds to history, unless it may ask to erase it.** Output fed between control
sequences and characters, in which no byte that reads as `J` (`fold`) follows a `[` and bytes that
read below `@`, as DEL or from 0x80, among which one that reads as `3`, and no byte that reads as
`c` follows an ESC and bytes that read as controls, DEL or from 0x80, keeps the history of a
terminal the emulator can reach: its history is then the newest `sbCap` rows of the old one
followed by rows added at its end. -/
theorem history_feed {v : Vt} (h : Good v) (hb : v.atBoundary = true) (bytes : List UInt8)
    (he : mayErase bytes = false) :
    ∃ added : List Row, (v.feed bytes).scrollback = newest sbCap (v.scrollback ++ added) :=
  (feed_grows h (tracks_ground ((atBoundary_iff v).mp hb).1 .outside) bytes he).toList h.sbLe

/-- **A reset erases history**: `ESC c` between control sequences and characters leaves none, as
xterm's reset does. -/
theorem history_reset {v : Vt} (hb : v.atBoundary = true) :
    (v.feed [0x1B, 0x63]).scrollback = [] := by
  obtain ⟨hg, hu⟩ := (atBoundary_iff v).mp hb
  rw [show v.feed [(0x1B : UInt8), 0x63] = (v.step 0x1B).step 0x63 from rfl,
    Render.esc_step_eq hg hu, step_of_esc (v := { v with pstate := .esc }) 0x63 rfl,
    Render.abortUtf8_of_uz (v := { v with pstate := .esc }) 0x63 hu]
  rfl

/-- **An erase request empties history**: `CSI 3 J` between control sequences and characters
leaves none. -/
theorem history_erase {v : Vt} (hb : v.atBoundary = true) :
    (v.feed [0x1B, 0x5B, 0x33, 0x4A]).scrollback = [] := by
  obtain ⟨hg, hu⟩ := (atBoundary_iff v).mp hb
  rw [show ([0x1B, 0x5B, 0x33, 0x4A] : List UInt8) = [0x1B, 0x5B] ++ (Render.digits 3 ++ [0x4A])
      from by simp [Render.digits],
    feed_append, Render.keeps_csi_open hg hu,
    Render.csi_digits_tail_eq 3 0x4A (by decide) (by decide) (v := { v with pstate := .csi {} }) rfl
      hu rfl rfl (by decide)]
  rfl

end Terminal.Vt
