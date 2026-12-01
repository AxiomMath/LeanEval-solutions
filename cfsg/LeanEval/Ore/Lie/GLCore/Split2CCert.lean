module

public import LeanEval.Ore.Lie.GLCore.Split2CCheck
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import LeanEval.Ore.Lie.GLCore.Split2Step

/-!
# split_two, regime C: certificates (singular / two kernel vectors / X1 / frame family)
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix

theorem foldl_cols_testBit (g : ℕ → Bool) (i : ℕ) :
    ∀ (m acc : ℕ), ((List.range m).foldl (fun acc a => if g a then acc ||| 2 ^ a else acc) acc).testBit i =
      (acc.testBit i || (decide (i < m) && g i)) := by
  intro m
  induction m with
  | zero => intro acc; simp
  | succ m ih =>
    intro acc
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hg : g m
    · rw [if_pos hg, Nat.testBit_or, Nat.testBit_two_pow, ih]
      rcases lt_trichotomy i m with h | h | h
      · have h1 : i < m + 1 := by omega
        have h2 : m ≠ i := by omega
        simp [h, h1, h2]
      · subst h; simp [hg]
      · have h1 : ¬ i < m + 1 := by omega
        have h2 : ¬ i < m := by omega
        have h3 : m ≠ i := by omega
        simp [h1, h2, h3]
    · rw [if_neg hg, ih]
      rcases lt_trichotomy i m with h | h | h
      · have h1 : i < m + 1 := by omega
        simp [h, h1]
      · subst h; simp [hg]
      · have h1 : ¬ i < m + 1 := by omega
        have h2 : ¬ i < m := by omega
        simp [h1, h2]

@[expose] def esetOf (N : ℕ) (cols : List ℕ) (f : Fr) : ℕ :=
  (Eelts N cols f).foldl (fun acc e => acc ||| 2 ^ (e % 2 ^ N)) 0

@[expose] def rsetOf (N : ℕ) (f : Fr) : ℕ :=
  (List.range (2 ^ N)).foldl (fun acc r => if prAny N r f then acc ||| 2 ^ r else acc) 0

@[expose] def covNum (N : ℕ) (ES RS : List ℕ) : Bool :=
  let cs := (((List.range (2 ^ N)).filter (· != 0)).map
    (fun c => ES.map (fun s => !s.testBit c))).eraseDups
  let rs := (((List.range (2 ^ N)).filter (· != 0)).map
    (fun r => RS.map (fun s => s.testBit r))).eraseDups
  cs.all fun a => rs.all fun b => (List.zipWith (· && ·) a b).any id

@[expose] def famOk (N : ℕ) (cols : List ℕ) (F : List Fr) (ES RS : List ℕ) : Bool :=
  F.all (frOk N cols) && (F.map (esetOf N cols) == ES) && (F.map (rsetOf N) == RS) && covNum N ES RS

inductive Cert
  | sing (v : ℕ)
  | k2 (v w : ℕ)
  | x1
  | fam (F : List Fr) (ES RS : List ℕ)

@[expose] def certOk (N : ℕ) (cols : List ℕ) : Cert → Bool
  | .sing v => v % 2 ^ N != 0 && mulB N cols v % 2 ^ N == 0
  | .k2 v w => v % 2 ^ N != 0 && w % 2 ^ N != 0 && v % 2 ^ N != w % 2 ^ N &&
      tB N cols v % 2 ^ N == 0 && tB N cols w % 2 ^ N == 0
  | .x1 => N == 6 && (List.range (2 ^ N)).all fun m =>
      (mulB N cols (mulB N cols m) ^^^ mulB N cols m ^^^ m) % 2 ^ N == 0
  | .fam F ES RS => famOk N cols F ES RS

theorem zipWith_map_map {α β : Type*} (op : β → β → β) (g h : α → β) (l : List α) :
    List.zipWith op (l.map g) (l.map h) = l.map (fun a => op (g a) (h a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.zipWith_cons_cons, ih]

section
variable {K : Type*} [Field K]

theorem testBit_esetOf (N : ℕ) (cols : List ℕ) (f : Fr) (c : ℕ) (hc : c < 2 ^ N)
    (h : (esetOf N cols f).testBit c = false) : inE N cols f c = false := by
  by_contra hne
  have hne : inE N cols f c = true := by simpa using hne
  unfold inE at hne
  rw [List.any_eq_true] at hne
  obtain ⟨e, he, hec⟩ := hne
  simp only [beq_iff_eq] at hec
  rw [Nat.mod_eq_of_lt hc] at hec
  have key : ∀ (l : List ℕ) (acc : ℕ), e ∈ l →
      (l.foldl (fun acc e => acc ||| 2 ^ (e % 2 ^ N)) acc).testBit (e % 2 ^ N) = true := by
    intro l
    induction l with
    | nil => intro acc h; simp at h
    | cons a l ih =>
      intro acc hm
      simp only [List.foldl_cons]
      rcases List.mem_cons.1 hm with rfl | hm
      · have : ∀ (l : List ℕ) (acc : ℕ), acc.testBit (e % 2 ^ N) = true →
            (l.foldl (fun acc e => acc ||| 2 ^ (e % 2 ^ N)) acc).testBit (e % 2 ^ N) = true := by
          intro l
          induction l with
          | nil => intro acc h; exact h
          | cons b l ih2 =>
            intro acc h
            simp only [List.foldl_cons]
            apply ih2
            simp [Nat.testBit_or, h]
        apply this
        simp [Nat.testBit_or, Nat.testBit_two_pow]
      · exact ih _ hm
  have := key (Eelts N cols f) 0 he
  rw [hec] at this
  unfold esetOf at h
  rw [this] at h
  exact absurd h (by simp)

theorem fam_sound [Finite K] (hK : Nat.card K = 2) (N : ℕ) (cols : List ℕ) (F : List Fr)
    (ES RS : List ℕ)
    (hF : famOk N cols F ES RS = true) (Ai : Matrix (Fin N) (Fin N) K) (hAi : mc K N cols * Ai = 1)
    (c0 r0 : Fin N → K) (hc : c0 ≠ 0) (hr : r0 ≠ 0) :
    ∃ (x : Fin 3 → (Fin N → K)) (u : Fin 2 → (Fin N → K)), IsFrame2 (mc K N cols) Ai c0 r0 x u := by
  simp only [famOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hF
  obtain ⟨⟨⟨hfr, hES⟩, hRS⟩, hcov⟩ := hF
  subst hES hRS
  obtain ⟨c, hc2, rfl⟩ := exists_vb' hK N c0
  obtain ⟨r, hr2, rfl⟩ := exists_vb' hK N r0
  have hc0 : c ≠ 0 := by rintro rfl; exact hc (vb_zero N)
  have hr0 : r ≠ 0 := by rintro rfl; exact hr (vb_zero N)
  simp only [covNum, List.all_eq_true] at hcov
  have hmc : (F.map (esetOf N cols)).map (fun s => !s.testBit c) ∈
      (((List.range (2 ^ N)).filter (· != 0)).map
        (fun c => (F.map (esetOf N cols)).map (fun s => !s.testBit c))).eraseDups := by
    rw [List.mem_eraseDups, List.mem_map]
    exact ⟨c, by simp [List.mem_filter, hc2, hc0], rfl⟩
  have hmr : (F.map (rsetOf N)).map (fun s => s.testBit r) ∈
      (((List.range (2 ^ N)).filter (· != 0)).map
        (fun r => (F.map (rsetOf N)).map (fun s => s.testBit r))).eraseDups := by
    rw [List.mem_eraseDups, List.mem_map]
    exact ⟨r, by simp [List.mem_filter, hr2, hr0], rfl⟩
  have := hcov _ hmc _ hmr
  rw [List.map_map, List.map_map, zipWith_map_map, List.any_eq_true] at this
  obtain ⟨b, hb, hb2⟩ := this
  rw [List.mem_map] at hb
  obtain ⟨f, hfF, rfl⟩ := hb
  simp only [Function.comp, id, Bool.and_eq_true, Bool.not_eq_true'] at hb2
  have hrs : prAny N r f = true := by
    have := hb2.2
    unfold rsetOf at this
    rw [foldl_cols_testBit] at this
    simpa [hr2] using this
  exact ⟨_, _, frame_sound hK N cols f (hfr f hfF) Ai hAi c r (testBit_esetOf N cols f c hc2 hb2.1) hrs⟩

theorem k2_sound [Finite K] (hK : Nat.card K = 2) (N : ℕ) (cols : List ℕ) (v w : ℕ)
    (hv : v % 2 ^ N ≠ 0) (hw : w % 2 ^ N ≠ 0) (hvw : v % 2 ^ N ≠ w % 2 ^ N)
    (hTv : tB N cols v % 2 ^ N = 0) (hTw : tB N cols w % 2 ^ N = 0) :
    2 ≤ Module.finrank K (LinearMap.ker (Tl (mc K N cols))) := by
  classical
  haveI := Fintype.ofFinite K
  by_contra hlt
  push Not at hlt
  have hcard : Fintype.card (LinearMap.ker (Tl (mc K N cols))) ≤ 2 := by
    rw [Module.card_eq_pow_finrank (K := K) (V := LinearMap.ker (Tl (mc K N cols)))]
    have hKc : Fintype.card K = 2 := by rw [← Nat.card_eq_fintype_card]; exact hK
    rw [hKc]
    calc 2 ^ Module.finrank K (LinearMap.ker (Tl (mc K N cols))) ≤ 2 ^ 1 :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 2 := by norm_num
  have mem : ∀ m, tB N cols m % 2 ^ N = 0 → vb K N m ∈ LinearMap.ker (Tl (mc K N cols)) := by
    intro m hm
    rw [LinearMap.mem_ker, Tl_apply, ← vb_tB hK, vb_eq_zero_iff]; exact hm
  let a : LinearMap.ker (Tl (mc K N cols)) := ⟨vb K N v, mem v hTv⟩
  let b : LinearMap.ker (Tl (mc K N cols)) := ⟨vb K N w, mem w hTw⟩
  have ha0 : a ≠ 0 := fun h => hv ((vb_eq_zero_iff N v).1 (congrArg Subtype.val h))
  have hb0 : b ≠ 0 := fun h => hw ((vb_eq_zero_iff N w).1 (congrArg Subtype.val h))
  have hab : a ≠ b := fun h => hvw ((vb_eq_iff N v w).1 (congrArg Subtype.val h))
  have : 3 ≤ Fintype.card (LinearMap.ker (Tl (mc K N cols))) := by
    have hs : ({0, a, b} : Finset (LinearMap.ker (Tl (mc K N cols)))).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hab]
      simp [ha0.symm, hb0.symm]
    calc 3 = _ := hs.symm
      _ ≤ _ := Finset.card_le_univ _
  omega

theorem regC_core [Finite K] (hK : Nat.card K = 2) (N : ℕ) (cols : List ℕ) (cert : Cert)
    (hc : certOk N cols cert = true) (hdet : (mc K N cols).det = 1)
    (hker : Module.finrank K (LinearMap.ker (Tl (mc K N cols))) ≤ 1)
    (hexc : ¬ (N = 6 ∧ mc K N cols * mc K N cols + mc K N cols + 1 = 0))
    (c0 r0 : Fin N → K) (hc0 : c0 ≠ 0) (hr0 : r0 ≠ 0) :
    ∃ (x : Fin 3 → (Fin N → K)) (u : Fin 2 → (Fin N → K)), IsFrame2 (mc K N cols) (mc K N cols)⁻¹ c0 r0 x u := by
  have hu : IsUnit (mc K N cols).det := by rw [hdet]; exact isUnit_one
  cases cert with
  | sing v =>
    exfalso
    simp only [certOk, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hc
    obtain ⟨h1, h2⟩ := hc
    have : ∃ w : Fin N → K, w ≠ 0 ∧ mc K N cols *ᵥ w = 0 :=
      ⟨vb K N v, fun h => h1 ((vb_eq_zero_iff N v).1 h), by rw [← vb_mulB hK, vb_eq_zero_iff]; exact h2⟩
    rw [Matrix.exists_mulVec_eq_zero_iff] at this
    rw [hdet] at this; exact one_ne_zero this
  | k2 v w =>
    exfalso
    simp only [certOk, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hc
    have := k2_sound hK N cols v w h1 h2 h3 h4 h5
    omega
  | x1 =>
    exfalso
    simp only [certOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hc
    obtain ⟨hN, hm⟩ := hc
    apply hexc
    refine ⟨hN, ?_⟩
    have key : ∀ y : Fin N → K, (mc K N cols * mc K N cols + mc K N cols + 1) *ᵥ y = 0 := by
      intro y
      obtain ⟨m, hm', rfl⟩ := exists_vb' hK N y
      have := hm m hm'
      rw [← vb_eq_zero_iff (K := K)] at this
      rw [vb_xor hK, vb_xor hK, vb_mulB hK, vb_mulB hK] at this
      rw [Matrix.add_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.one_mulVec]
      exact this
    ext i j
    have := congrFun (key (Pi.single j 1)) i
    simpa [Matrix.mulVec_single_one] using this
  | fam F ES RS =>
    have hAi : mc K N cols * (mc K N cols)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
    exact fam_sound hK N cols F ES RS hc _ hAi c0 r0 hc0 hr0

end
end CFSG.LeanEval.Ore.GLCore
