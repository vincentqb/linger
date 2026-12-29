module

public import Terminal.CoreSpec.Keys
public import Terminal.CoreSpec
import all Terminal.CoreSpec.Keys
import all Terminal.CoreSpec
import all Terminal.Proofs.Conform.Parse

namespace Terminal.Keys

open Terminal.Render

theorem run_append (k : State) (sc : Scan) (a b : List UInt8) :
    run k sc (a ++ b) = run (run k sc a).1 (run k sc a).2 b := by simp only [run, List.foldl_append]

def Acts (f : State → State) (bytes : List UInt8) : Prop :=
  ∀ k, run k .ground bytes = (f k, .ground)

theorem Acts.nil : Acts id [] := fun _ => rfl

theorem Acts.append {f g : State → State} {a b : List UInt8} (ha : Acts f a) (hb : Acts g b) :
    Acts (fun k => g (f k)) (a ++ b) := by
  intro k
  rw [run_append, ha k]
  exact hb (f k)

theorem Acts.congr {f g : State → State} {bytes : List UInt8} (h : Acts f bytes)
    (e : ∀ k, f k = g k) : Acts g bytes := by
  intro k
  rw [h k, e k]

theorem Acts.after_eq {f : State → State} {bytes : List UInt8} (h : Acts f bytes) (k : State) :
    after k bytes = f k := by simp only [after, h k]

theorem step_esc (p : State × Scan) : step p 0x1B = (p.1, .esc) := by
  obtain ⟨k, sc⟩ := p
  simp [step]

theorem step_body (k : State) (acc : List UInt8) (b : UInt8) (h1 : 0x20 ≤ b) (h2 : b ≤ 0x3F) :
    step (k, .csi acc) b = (k, .csi (acc ++ [b])) := by
  have e1 : b ≠ 0x1B := by
    intro h
    subst h
    contradiction
  have e2 : ¬(b = 0x18 ∨ b = 0x1A) := by rintro (h | h) <;> (subst h; contradiction)
  simp [step, e1, e2, h1, h2]

theorem step_final (k : State) (acc : List UInt8) (b : UInt8) (h1 : 0x40 ≤ b) (h2 : b ≤ 0x7E) :
    step (k, .csi acc) b = (csi acc b k, .ground) := by
  have e1 : b ≠ 0x1B := by
    intro h
    subst h
    contradiction
  have e2 : ¬(b = 0x18 ∨ b = 0x1A) := by rintro (h | h) <;> (subst h; contradiction)
  have e3 : ¬(0x20 ≤ b ∧ b ≤ 0x3F) := by
    rintro ⟨-, h⟩
    have := UInt8.le_trans h1 h
    contradiction
  simp [step, e1, e2, e3, h1, h2]

theorem run_body (k : State) (acc body : List UInt8) (hb : ∀ b ∈ body, 0x20 ≤ b ∧ b ≤ 0x3F) :
    run k (.csi acc) body = (k, .csi (acc ++ body)) := by
  induction body generalizing acc with
  | nil => simp [run]
  | cons b bs ih =>
    have hb1 := hb b (by simp)
    simp only [run, List.foldl_cons, step_body k acc b hb1.1 hb1.2]
    have := ih (acc ++ [b]) (fun x hx => hb x (by simp [hx]))
    simpa [run, List.append_assoc] using this

theorem acts_csi {body : List UInt8} {final : UInt8} (hb : ∀ b ∈ body, 0x20 ≤ b ∧ b ≤ 0x3F)
    (h1 : 0x40 ≤ final) (h2 : final ≤ 0x7E) :
    Acts (csi body final) (0x1B :: 0x5B :: (body ++ [final])) := by
  intro k
  have hl :
    run k .ground (0x1B :: 0x5B :: (body ++ [final])) = run k (.csi []) (body ++ [final]) := by
    simp [run, step]
  rw [hl, run_append, run_body k [] body hb]
  simp [run, step_final k body final h1 h2]

theorem dec_digit (n : Nat) : ∀ b ∈ Vt.Ref.dec n, 0x30 ≤ b ∧ b ≤ 0x39 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [Vt.Conform.dec_unfold]
    split
    · rename_i h
      intro b hb
      simp only [List.mem_singleton] at hb
      subst hb
      constructor
      · rw [UInt8.le_iff_toNat_le]
        simp
        omega
      · rw [UInt8.le_iff_toNat_le]
        simp
        omega
    · rename_i h
      intro b hb
      simp only [List.mem_append, List.mem_singleton] at hb
      rcases hb with hb | hb
      · exact ih (n / 10) (by omega) b hb
      · subst hb
        have : n % 10 < 10 := Nat.mod_lt _ (by omega)
        constructor
        · rw [UInt8.le_iff_toNat_le]
          simp
          omega
        · rw [UInt8.le_iff_toNat_le]
          simp
          omega

theorem dec_ne_nil (n : Nat) : Vt.Ref.dec n ≠ [] := by
  rw [Vt.Conform.dec_unfold]
  split <;> simp

theorem number_append_digit (ds : List UInt8) (d : UInt8) :
    number (ds ++ [d]) = number ds * 10 + (d.toNat - 0x30) := by simp [number, List.foldl_append]

theorem number_dec (n : Nat) : number (Vt.Ref.dec n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [Vt.Conform.dec_unfold]
    split
    · rename_i h
      simp only [number, List.foldl_cons, List.foldl_nil]
      rw [UInt8.toNat_ofNat_of_lt'
          (by
            simp [UInt8.size]; omega)]
      omega
    · rename_i h
      rw [number_append_digit, ih (n / 10) (by omega)]
      have := Nat.mod_lt n (show 10 > 0 by omega)
      rw [UInt8.toNat_ofNat_of_lt'
          (by
            simp [UInt8.size]; omega)]
      omega

theorem fields_one {ds : List UInt8} (h : ∀ b ∈ ds, b ≠ 0x3B) : fields ds = [ds] := by
  induction ds with
  | nil => rfl
  | cons b bs ih =>
    have hb : b ≠ 0x3B := h b (by simp)
    rw [fields, ite_eq_right hb, ih fun x hx => h x (by simp [hx])]

theorem fields_semi {ds : List UInt8} (h : ∀ b ∈ ds, b ≠ 0x3B) (rest : List UInt8) :
    fields (ds ++ 0x3B :: rest) = ds :: fields rest := by
  induction ds with
  | nil => simp [fields]
  | cons b bs ih =>
    have hb : b ≠ 0x3B := h b (by simp)
    rw [List.cons_append, fields, ite_eq_right hb, ih fun x hx => h x (by simp [hx])]

theorem dec_no_semi (n : Nat) : ∀ b ∈ Vt.Ref.dec n, b ≠ 0x3B := by
  intro b hb h
  subst h
  have := (dec_digit n _ hb).2
  contradiction

theorem fields_params :
    ∀ (n : Nat) (ns : List Nat), fields (Vt.Ref.params (n :: ns)) = (n :: ns).map Vt.Ref.dec
  | n, [] => by simp [Vt.Ref.params, fields_one (dec_no_semi n)]
  | n, m :: ms => by
    rw [Vt.Ref.params.eq_3 n (m :: ms) (by simp), List.append_assoc, List.singleton_append,
      fields_semi (dec_no_semi n), fields_params m ms]
    rfl

theorem params_all (ns : List Nat) :
    (Vt.Ref.params ns).all (fun b => 0x30 ≤ b && b ≤ 0x39 || b == 0x3B) = true := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    cases ns with
    | nil =>
      simp only [Vt.Ref.params, List.all_eq_true]
      intro b hb
      have := dec_digit n b hb
      simp [this.1, this.2]
    | cons m
      ms =>
      have hd : (Vt.Ref.dec n).all (fun b => 0x30 ≤ b && b ≤ 0x39 || b == 0x3B) = true := by
        rw [List.all_eq_true]
        intro b hb
        have := dec_digit n b hb
        simp [this.1, this.2]
      rw [Vt.Ref.params.eq_3 n (m :: ms) (by simp), List.all_append, List.all_append, ih, hd]
      rfl

theorem params_ref (ns : List Nat) : params (Vt.Ref.params ns) = some (ns.map some) := by
  unfold params
  rw [ite_eq_left (params_all ns)]
  cases ns with
  | nil => rfl
  | cons n
    ns =>
    have hne : Vt.Ref.params (n :: ns) ≠ [] := by
      cases ns with
      | nil => exact dec_ne_nil n
      | cons m ms =>
        rw [Vt.Ref.params.eq_3 n (m :: ms) (by simp)]
        simp
    rw [ite_eq_right hne, fields_params, List.map_map]
    congr 1
    apply List.map_congr_left
    intro m _
    simp [dec_ne_nil, number_dec]

def effect : Render.Write → State → State
  | .csi priv params inter final =>
    csi ((if priv then [0x3F] else []) ++ Vt.Ref.params params ++ inter) final
  | .marked marker params final => csi (marker :: Vt.Ref.params params) final
  | .esc inter final => if inter = [] ∧ final = 0x63 then State.reset true else id
  | _ => id

def Readable : Render.Write → Prop
  | .title text => ∀ b ∈ text.flatMap String.utf8EncodeChar, 0x20 ≤ b
  | .csi _ _ inter final => (∀ b ∈ inter, 0x20 ≤ b ∧ b ≤ 0x2F) ∧ 0x40 ≤ final ∧ final ≤ 0x7E
  | .esc inter final =>
    (∀ b ∈ inter, 0x20 ≤ b ∧ b ≤ 0x2F) ∧
      0x30 ≤ final ∧
      final ≤ 0x7E ∧
      (inter = [] →
        final ≠ 0x5B ∧ final ≠ 0x5D ∧ final ≠ 0x50 ∧ final ≠ 0x58 ∧ final ≠ 0x5E ∧ final ≠ 0x5F)
  | .control b => b ≠ 0x1B
  | .unlink => True
  | .colourReset _ => True
  | .marked marker _ final => 0x3C ≤ marker ∧ marker ≤ 0x3F ∧ 0x40 ≤ final ∧ final ≤ 0x7E

instance (w : Render.Write) : Decidable (Readable w) := by
  cases w <;> unfold Readable <;> infer_instance

theorem effect_title (text : List Char) : effect (.title text) = id := rfl

theorem effect_control (b : UInt8) : effect (.control b) = id := rfl

theorem effect_unlink : effect .unlink = id := rfl

theorem effect_colourReset (code : Nat) : effect (.colourReset code) = id := rfl

theorem params_body (ns : List Nat) : ∀ b ∈ Vt.Ref.params ns, 0x20 ≤ b ∧ b ≤ 0x3F := by
  intro b hb
  have h := List.all_eq_true.mp (params_all ns) b hb
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨h1, h2⟩ | h
  · exact ⟨UInt8.le_trans (by decide) h1, UInt8.le_trans h2 (by decide)⟩
  · subst h
    exact ⟨by decide, by decide⟩

theorem run_str (k : State) (text : List UInt8) (h : ∀ b ∈ text, 0x20 ≤ b) :
    run k .str text = (k, .str) := by
  induction text with
  | nil => rfl
  | cons b bs ih =>
    have hb := h b (by simp)
    have e1 : b ≠ 0x1B := by
      intro e
      subst e
      contradiction
    have e2 : ¬(b = 0x18 ∨ b = 0x1A) := by rintro (e | e) <;> (subst e; contradiction)
    have e3 : b ≠ 0x07 := by
      intro e
      subst e
      contradiction
    have hs : step (k, .str) b = (k, .str) := by simp [step, e1, e2, e3]
    simp only [run, List.foldl_cons, hs]
    exact ih fun x hx => h x (by simp [hx])

theorem run_inter (k : State) (inter : List UInt8) (h : ∀ b ∈ inter, 0x20 ≤ b ∧ b ≤ 0x2F) :
    run k .inter inter = (k, .inter) := by
  induction inter with
  | nil => rfl
  | cons b bs ih =>
    have hb := h b (by simp)
    have e1 : b ≠ 0x1B := by
      intro e
      subst e
      have := hb.1
      contradiction
    have e2 : ¬(b = 0x18 ∨ b = 0x1A) := by rintro (e | e) <;> (subst e; have := hb.1; contradiction)
    have hs : step (k, .inter) b = (k, .inter) := by simp [step, e1, e2, hb.2]
    simp only [run, List.foldl_cons, hs]
    exact ih fun x hx => h x (by simp [hx])

theorem acts_write {w : Render.Write} (h : Readable w) : Acts (effect w) w.bytes := by
  cases w with
  | title text =>
    intro k
    simp only [Render.Write.bytes, effect, id]
    rw [show
        [(0x1B : UInt8), 0x5D, 0x32, 0x3B] ++ text.flatMap String.utf8EncodeChar ++ [0x07] =
          [0x1B, 0x5D, 0x32, 0x3B] ++ (text.flatMap String.utf8EncodeChar ++ [0x07])
        by simp,
      run_append]
    have h1 : run k .ground [0x1B, 0x5D, 0x32, 0x3B] = (k, .str) := by simp [run, step]
    rw [h1, run_append, run_str k _ h]
    simp [run, step]
  | csi priv params inter final =>
    obtain ⟨hi, h1, h2⟩ := h
    have hb :
      ∀ b ∈ (if priv then [0x3F] else []) ++ Vt.Ref.params params ++ inter,
        0x20 ≤ b ∧ b ≤ 0x3F := by
      intro b hb
      simp only [List.mem_append] at hb
      rcases hb with (hb | hb) | hb
      · split at hb
        · simp only [List.mem_singleton] at hb
          subst hb
          exact ⟨by decide, by decide⟩
        · simp at hb
      · exact params_body params b hb
      · exact ⟨(hi b hb).1, UInt8.le_trans (hi b hb).2 (by decide)⟩
    have e := acts_csi hb h1 h2
    simp only [Render.Write.bytes, effect]
    simpa [List.append_assoc] using e
  | esc inter final =>
    obtain ⟨hi, h1, h2, h3⟩ := h
    intro k
    simp only [Render.Write.bytes, effect]
    cases inter with
    | nil =>
      obtain ⟨n1, n2, n3, n4, n5, n6⟩ := h3 rfl
      have e1 : final ≠ 0x1B := by
        intro e
        subst e
        contradiction
      have e2 : ¬(final = 0x18 ∨ final = 0x1A) := by rintro (e | e) <;> (subst e; contradiction)
      have e4 : ¬(0x20 ≤ final ∧ final ≤ 0x2F) := by
        rintro ⟨-, e⟩
        have := UInt8.le_trans h1 e
        contradiction
      have e5 : ¬(final < 0x20 ∨ final = 0x7F) := by
        rintro (e | e)
        · have := UInt8.lt_of_le_of_lt h1 e
          contradiction
        · subst e
          contradiction
      by_cases hc : final = 0x63
      · subst hc
        simp [run, step]
      · simp [run, step, e1, e2, n1, n2, n3, n4, n5, n6, hc, e4, e5]
    | cons b bs =>
      have hb := hi b (by simp)
      have hk : run k .ground (0x1B :: b :: bs ++ [final]) = run k .inter (bs ++ [final]) := by
        have e1 : b ≠ 0x1B := by
          intro e
          subst e
          have := hb.1
          contradiction
        have e2 : ¬(b = 0x18 ∨ b = 0x1A) := by
          rintro (e | e) <;> (subst e; have := hb.1; contradiction)
        have n1 : b ≠ 0x5B := by
          intro e
          subst e
          have := hb.2
          contradiction
        have n2 : ¬(b = 0x5D ∨ b = 0x50 ∨ b = 0x58 ∨ b = 0x5E ∨ b = 0x5F) := by
          rintro (e | e | e | e | e) <;> (subst e; have := hb.2; contradiction)
        have n3 : b ≠ 0x63 := by
          intro e
          subst e
          have := hb.2
          contradiction
        simp [run, step, e1, e2, n1, n2, n3, hb.1, hb.2]
      rw [hk, run_append, run_inter k bs fun x hx => hi x (by simp [hx])]
      have e1 : final ≠ 0x1B := by
        intro e
        subst e
        contradiction
      have e2 : ¬(final = 0x18 ∨ final = 0x1A) := by rintro (e | e) <;> (subst e; contradiction)
      have e3 : ¬(final ≤ 0x2F ∨ final = 0x7F) := by
        rintro (e | e)
        · have := UInt8.le_trans h1 e
          contradiction
        · subst e
          contradiction
      simp [run, step, e1, e2, e3]
  | control b =>
    intro k
    simp only [Render.Write.bytes, effect, id]
    have hb : b ≠ 0x1B := h
    by_cases hc : b = 0x18 ∨ b = 0x1A
    · simp [run, step, hb, hc]
    · simp [run, step, hb, hc]
  | unlink =>
    intro k
    simp [Render.Write.bytes, effect, run, step]
  | colourReset code =>
    intro k
    simp only [Render.Write.bytes, effect, id]
    rw [show
        [(0x1B : UInt8), 0x5D] ++ Vt.Ref.dec code ++ [0x1B, 0x5C] =
          [0x1B, 0x5D] ++ (Vt.Ref.dec code ++ [0x1B, 0x5C])
        by simp,
      run_append]
    have h1 : run k .ground [0x1B, 0x5D] = (k, .str) := by simp [run, step]
    rw [h1, run_append, run_str k _ fun b hb => UInt8.le_trans (by decide) (dec_digit code b hb).1]
    simp [run, step]
  | marked marker params final =>
    obtain ⟨m1, m2, h1, h2⟩ := h
    have hb : ∀ b ∈ marker :: Vt.Ref.params params, 0x20 ≤ b ∧ b ≤ 0x3F := by
      intro b hb
      simp only [List.mem_cons] at hb
      rcases hb with hb | hb
      · subst hb
        exact ⟨UInt8.le_trans (by decide) m1, m2⟩
      · exact params_body params b hb
    have e := acts_csi hb h1 h2
    simp only [Render.Write.bytes, effect]
    simpa [List.append_assoc] using e

theorem acts_writes {ws : List Render.Write} (h : ∀ w ∈ ws, Readable w) :
    Acts (fun k => ws.foldl (fun k w => effect w k) k) (ws.flatMap Render.Write.bytes) := by
  induction ws with
  | nil => exact Acts.nil
  | cons w ws ih =>
    have hw := acts_write (h w (by simp))
    have hs := ih fun x hx => h x (by simp [hx])
    rw [List.flatMap_cons]
    exact (hw.append hs).congr fun k => by simp

theorem csi_private (rest : List UInt8) (final : UInt8) (k : State) :
    csi (0x3F :: rest) final k =
      if final = 0x68 ∨ final = 0x6C then
        match params rest with
        | some ps => if ps.any screenMode then { k with onAlt := final = 0x68 } else k
        | none => k
      else k := rfl

theorem csi_greater (rest : List UInt8) (final : UInt8) (k : State) :
    csi (0x3E :: rest) final k =
      match params rest with
      | some ps =>
        if final = 0x75 then
          match kitty ps with
          | [] => k.onShown (Stack.push 0)
          | [f] => k.onShown (Stack.push f)
          | _ => k
        else
          if final = 0x6D then modify ps k
          else
            if final = 0x6E then
              match ps with
              | some 4 :: _ => { k with level := 0 }
              | _ => k
            else k
      | none => k := rfl

theorem csi_less (rest : List UInt8) (final : UInt8) (k : State) :
    csi (0x3C :: rest) final k =
      if final = 0x75 then
        match (params rest).map kitty with
        | some [] => k.onShown (Stack.pop 1)
        | some [n] => k.onShown (Stack.pop n)
        | _ => k
      else k := rfl

theorem effect_mode (ns : List Nat) (final : UInt8) (h : (ns.map some).any screenMode = false) :
    effect (.csi true ns [] final) = id := by
  funext k
  simp only [effect, List.append_nil, ite_true, List.singleton_append, csi_private, params_ref, h]
  split <;> rfl

theorem effect_screen (on : Bool) :
    effect (.csi true [1049] [] (if on then 0x68 else 0x6C)) = fun k => { k with onAlt := on } := by
  funext k
  cases on <;> simp [effect, csi_private, params_ref, screenMode]

theorem effect_mainScreen :
    effect (.csi true [1049] [] 0x6C) = fun k => { k with onAlt := false } := effect_screen false

theorem effect_altScreen :
    effect (.csi true [1049] [] 0x68) = fun k => { k with onAlt := true } := effect_screen true

theorem effect_reset : effect reset = fun k => { k with level := k.resource } := by
  funext k
  simp [reset, effect, csi_greater, params_ref, modify]

theorem effect_pop : effect pop = State.onShown (Stack.pop 99) := by
  funext k
  simp [pop, effect, csi_less, params_ref, kitty]

theorem params_head (n : Nat) (ns : List Nat) :
    ∃ d rest, Vt.Ref.params (n :: ns) = d :: rest ∧ 0x30 ≤ d ∧ d ≤ 0x39 := by
  obtain ⟨d, ds, e⟩ : ∃ d ds, Vt.Ref.dec n = d :: ds := by
    cases h : Vt.Ref.dec n with
    | nil => exact absurd h (dec_ne_nil n)
    | cons d ds => exact ⟨d, ds, rfl⟩
  have hd := dec_digit n d (by simp [e])
  cases ns with
  | nil => exact ⟨d, ds, by simp [Vt.Ref.params, e], hd⟩
  | cons m ms =>
    refine ⟨d, ds ++ [59] ++ Vt.Ref.params (m :: ms), ?_, hd⟩
    rw [Vt.Ref.params.eq_3 n (m :: ms) (by simp), e]
    simp

theorem csi_plain {body : List UInt8} {final : UInt8} (h : ∀ b, body.head? = some b → b < 0x3C)
    (hs : ¬(body = [0x21] ∧ final = 0x70)) (k : State) : csi body final k = k := by
  unfold csi
  split
  · exact absurd (h 0x3E rfl) (by decide)
  · exact absurd (h 0x3C rfl) (by decide)
  · exact absurd (h 0x3D rfl) (by decide)
  · exact absurd (h 0x3F rfl) (by decide)
  · rw [ite_eq_right hs]

theorem effect_plain (ns : List Nat) (inter : List UInt8) (final : UInt8)
    (hi : ∀ b ∈ inter, b ≤ 0x2F) (hs : ¬(ns = [] ∧ inter = [0x21] ∧ final = 0x70)) :
    effect (.csi false ns inter final) = id := by
  funext k
  simp only [effect, Bool.false_eq_true, ite_false, List.nil_append, id]
  cases ns with
  | nil =>
    simp only [Vt.Ref.params, List.nil_append]
    refine csi_plain (fun b hb => ?_) (fun ⟨e, hf⟩ => hs ⟨rfl, e, hf⟩) k
    cases inter with
    | nil => simp at hb
    | cons c cs =>
      simp only [List.head?_cons, Option.some.injEq] at hb
      rw [← hb]
      exact UInt8.lt_of_le_of_lt (hi c (by simp)) (by decide)
  | cons n ns =>
    obtain ⟨d, rest, e, h1, h2⟩ := params_head n ns
    rw [e]
    refine csi_plain (fun b hb => ?_) (fun ⟨e', _⟩ => ?_) k
    · simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hb
      subst hb
      exact UInt8.lt_of_le_of_lt h2 (by decide)
    · simp only [List.cons_append, List.cons.injEq] at e'
      rw [e'.1] at h1
      exact absurd h1 (by decide)

theorem effect_esc (inter : List UInt8) (final : UInt8) (h : ¬(inter = [] ∧ final = 0x63)) :
    effect (.esc inter final) = id := by simp [effect, h]

theorem acts_quiet :
    Acts (fun k => ({ k with level := k.resource } : State).onShown (Stack.pop 99))
      (quiet.flatMap Render.Write.bytes) := by
  have h :=
    acts_writes (ws := quiet)
      (by
        intro w hw
        simp only [quiet, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> exact ⟨by decide, by decide, by decide, by decide⟩)
  refine h.congr fun k => ?_
  simp [quiet, effect_reset, effect_pop]

theorem top_pop99 (s : Stack) : (Stack.pop 99 s).top = 0 := by
  have h := s.bounded
  unfold depth at h
  simp only [Stack.top, Stack.pop, List.drop_eq_nil_of_le (by omega : s.flags.length ≤ 99)]
  rfl

theorem legacy_quiet (k : State) :
    Legacy (({ k with level := k.resource } : State).onShown (Stack.pop 99)) k.onAlt := by
  unfold State.onShown
  cases k.onAlt <;> simp [Legacy, State.stack, top_pop99]

theorem acts_inputQuiet :
    Acts (fun k => ({ k with level := k.resource } : State).onShown (Stack.pop 99))
      (inputQuiet.flatMap Render.Write.bytes) := by
  have h := acts_writes (ws := inputQuiet) (by decide)
  refine h.congr fun k => ?_
  simp [inputQuiet, inputOff, quiet, effect_mode, effect_esc, effect_reset, effect_pop, screenMode]

theorem inputQuiet_sublist (width : Nat) : List.Sublist inputQuiet (handback width) := by
  unfold handback
  refine List.sublist_append_of_sublist_right ?_
  simp only [inputQuiet, inputOff, quiet, List.cons_append, List.nil_append]
  refine .cons _ <| .cons _ <| .cons _ <| .cons _ <| .cons _ <| .cons _ <| ?_
  refine
    .cons_cons _ <|
      .cons_cons _ <|
      .cons_cons _ <|
      .cons_cons _ <|
      .cons_cons _ <|
      .cons_cons _ <| .cons_cons _ <| .cons_cons _ <| .cons_cons _ <| .cons_cons _ <| .cons _ <| ?_
  exact .cons_cons _ <| .cons_cons _ <| .cons_cons _ <| List.nil_sublist _

theorem quiet_sublist (width : Nat) : List.Sublist quiet (handback width) :=
  (List.suffix_append inputOff quiet).sublist.trans (inputQuiet_sublist width)

theorem acts_inert {ws : List Write} (h : ∀ w ∈ ws, Readable w ∧ effect w = id) :
    Acts id (ws.flatMap Write.bytes) := by
  induction ws with
  | nil => exact Acts.nil
  | cons w ws ih =>
    rw [List.flatMap_cons]
    have hw := (acts_write (h w (by simp)).1).congr fun k => by rw [(h w (by simp)).2]
    exact (hw.append (ih fun x hx => h x (by simp [hx]))).congr fun _ => rfl

theorem tabStops_inert (width : Nat) : ∀ w ∈ tabStops width, Readable w ∧ effect w = id := by
  intro w hw
  simp only [tabStops, List.mem_append, List.mem_singleton] at hw
  rcases hw with hw | rfl
  · split at hw
    · simp at hw
    · simp only [List.mem_cons, List.mem_flatMap, List.mem_filter, List.mem_range] at hw
      rcases hw with rfl | ⟨i, _, hw⟩
      · exact ⟨by decide, effect_plain _ _ _ (by simp) (by simp)⟩
      · simp only [List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact ⟨by simp [Readable], effect_plain _ _ _ (by simp) (by simp)⟩
        · exact ⟨by decide, effect_esc _ _ (by simp)⟩
  · exact ⟨by decide, effect_mode _ _ (by decide)⟩

def leaveEffect (k : State) : State :=
  { k with
    onAlt := false, alt := Stack.pop 99 k.alt, main := Stack.pop 99 k.main, level := k.resource }

theorem acts_handback (width : Nat) : Acts leaveEffect ((handback width).flatMap Write.bytes) := by
  unfold handback
  rw [List.flatMap_append, List.flatMap_append]
  have ha :=
    acts_writes (ws :=
      [.esc [] 0x5C, .csi true [69] [] 0x6C, .csi true [1049] [] 0x68, .csi true [5] [] 0x57, pop,
        .csi true [1049] [] 0x6C, .unlink, .colourReset 104, .colourReset 110, .colourReset 111,
        .colourReset 112])
      (by decide)
  have hb :=
    acts_writes (ws :=
      [.csi false [4] [] 0x6C, .csi true [12] [] 0x6C, .csi false [0] [0x20] 0x71,
        .csi false [7] [0x20] 0x71, .csi true [25] [] 0x68, .csi true [2004] [] 0x6C,
        .csi true [9] [] 0x6C, .csi true [1000] [] 0x6C, .csi true [1001] [] 0x6C,
        .csi true [1002] [] 0x6C, .csi true [1003] [] 0x6C, .csi true [1005] [] 0x6C,
        .csi true [1006] [] 0x6C, .csi true [1015] [] 0x6C, .csi true [1016] [] 0x6C,
        .csi true [1004] [] 0x6C, .csi true [1] [] 0x6C, .esc [] 0x3E, reset, pop,
        .csi true [5] [] 0x6C, .csi true [6] [] 0x6C, .csi true [7] [] 0x68,
        .csi true [2026] [] 0x6C, .csi false [] [] 0x72, .esc [0x28] 0x42, .esc [0x29] 0x42,
        .control 0x0F, .csi false [999, 1] [] 0x48, .csi false [0] [] 0x6D, .title []])
      (by decide)
  refine ((ha.append (acts_inert (tabStops_inert width))).append hb).congr fun k => ?_
  simp [leaveEffect, effect_mode, effect_esc, effect_reset, effect_pop, effect_mainScreen,
    effect_altScreen, effect_unlink, effect_colourReset, effect_plain, effect_title, effect_control,
    screenMode, State.onShown]

theorem handback_quiets (width : Nat) : QuietsBoth ((handback width).flatMap Write.bytes) := by
  intro k
  rw [(acts_handback width).after_eq k]
  simp [leaveEffect, Legacy, State.stack, top_pop99]

def modified : State where
  main := .empty
  alt := .empty
  onAlt := false
  level := 1
  resource := 0

def pushedMain : State where
  main := ⟨[1], by decide⟩
  alt := .empty
  onAlt := false
  level := 0
  resource := 0

def pushedAlt : State where
  main := .empty
  alt := ⟨[1], by decide⟩
  onAlt := false
  level := 0
  resource := 0

end Terminal.Keys
