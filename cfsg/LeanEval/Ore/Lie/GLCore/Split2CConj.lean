module

public import LeanEval.Ore.Lie.GLCore.Split2CCert
public import LeanEval.Ore.Lie.GLCore.CanonForm
public import LeanEval.Ore.Lie.GLCore.BaseTable

/-!
# split_two, regime C: conjugation of frames, bridge from `compM` to column masks, assembly
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix

section
variable {K : Type*} [Field K]

/-! ### frames are conjugation invariant -/

theorem conj_sub_one {N : ℕ} (A B Pm Pi : Matrix (Fin N) (Fin N) K) (h1 : Pm * Pi = 1)
    (hB : B = Pm * A * Pi) : Pm * (A - 1) * Pi = B - 1 := by
  rw [hB, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h1]

theorem conj_T {N : ℕ} (A B Pm Pi : Matrix (Fin N) (Fin N) K) (h1 : Pm * Pi = 1)
    (hB : B = Pm * A * Pi) (v : Fin N → K) :
    Pm *ᵥ ((A - 1) *ᵥ (Pi *ᵥ v)) = (B - 1) *ᵥ v := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, conj_sub_one A B Pm Pi h1 hB]

theorem frameE_conj {N : ℕ} (A B Pm Pi : Matrix (Fin N) (Fin N) K) (h1 : Pm * Pi = 1) (h2 : Pi * Pm = 1)
    (hB : B = Pm * A * Pi) (x : Fin 3 → (Fin N → K)) (u : Fin 2 → (Fin N → K)) (e : Fin N → K) :
    e ∈ frameE A (fun j => Pi *ᵥ x j) (fun i => Pi *ᵥ u i) ↔ Pm *ᵥ e ∈ frameE B x u := by
  have hcomp : ∀ (b : Fin 3 → K) (c : Fin 2 → K),
      Pm *ᵥ (∑ j, b j • ((A - 1) *ᵥ (Pi *ᵥ x j)) + ∑ i, c i • (Pi *ᵥ u i)) =
        ∑ j, b j • ((B - 1) *ᵥ x j) + ∑ i, c i • u i := by
    intro b c
    rw [Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_sum]
    congr 1
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Matrix.mulVec_smul, conj_T A B Pm Pi h1 hB]
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  rw [mem_frameE, mem_frameE]
  constructor
  · rintro ⟨b, c, he⟩
    exact ⟨b, c, by rw [he, hcomp]⟩
  · rintro ⟨b, c, he⟩
    refine ⟨b, c, ?_⟩
    have : Pm *ᵥ e = Pm *ᵥ (∑ j, b j • ((A - 1) *ᵥ (Pi *ᵥ x j)) + ∑ i, c i • (Pi *ᵥ u i)) := by
      rw [hcomp, he]
    have h3 := congrArg (fun w => Pi *ᵥ w) this
    simpa [Matrix.mulVec_mulVec, h2] using h3

theorem isFrame2_conj {N : ℕ} (A Ai B Bi Pm Pi : Matrix (Fin N) (Fin N) K) (h1 : Pm * Pi = 1)
    (h2 : Pi * Pm = 1) (hB : B = Pm * A * Pi) (hBi : Bi = Pm * Ai * Pi) (c0 r0 : Fin N → K)
    (x : Fin 3 → (Fin N → K)) (u : Fin 2 → (Fin N → K))
    (h : IsFrame2 B Bi (Pm *ᵥ c0) (r0 ᵥ* Pi) x u) :
    IsFrame2 A Ai c0 r0 (fun j => Pi *ᵥ x j) (fun i => Pi *ᵥ u i) := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := h
  have hTi : ∀ v, Pm *ᵥ ((Ai - 1) *ᵥ (Pi *ᵥ v)) = (Bi - 1) *ᵥ v := conj_T Ai Bi Pm Pi h1 hBi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c hab
    apply f1 a b c
    have := congrArg (fun w => Pm *ᵥ w) hab
    have hM' : Pm * ((A - 1) * Pi) = B - 1 := by
      rw [← Matrix.mul_assoc]; exact conj_sub_one A B Pm Pi h1 hB
    simp only [Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_smul, Matrix.mulVec_mulVec, h1,
      Matrix.one_mulVec, hM'] at this
    simpa [Matrix.mulVec_mulVec, h1] using this
  · intro c hc hmem
    apply f2 c hc
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hmem
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨g, ?_⟩
    have e : ∑ i, c i • (Pi *ᵥ u i) = Pi *ᵥ (∑ i, c i • u i) := by
      rw [Matrix.mulVec_sum]; simp [Matrix.mulVec_smul]
    rw [e] at hg
    have := congrArg (fun w => Pm *ᵥ w) hg
    simp only [hTi] at this
    rw [Matrix.mulVec_sum] at this
    simpa [Matrix.mulVec_smul, Matrix.mulVec_mulVec, h1] using this
  · obtain ⟨j, hj⟩ := f3
    refine ⟨j, fun h0 => hj ?_⟩
    rw [← conj_T A B Pm Pi h1 hB, h0, Matrix.mulVec_zero]
  · intro hc; apply f4
    exact (frameE_conj A B Pm Pi h1 h2 hB x u c0).1 hc
  · obtain ⟨v, hv⟩ := f5
    refine ⟨Pi *ᵥ v, fun hmem => hv ?_⟩
    have := (frameE_conj A B Pm Pi h1 h2 hB x u _).1 hmem
    rwa [conj_T A B Pm Pi h1 hB] at this
  · obtain ⟨j, hj⟩ := f6
    refine ⟨j, ?_⟩
    simpa [Matrix.dotProduct_mulVec] using hj

end

/-! ### from `compM` to column masks -/

@[expose] def compBlkB (c : List Bool) (i j : ℕ) : Bool :=
  if j + 1 = c.length then c.getD i false else decide (i = j + 1)

@[expose] def compMB : List (List Bool) → ℕ → ℕ → Bool
  | [], _, _ => false
  | c :: l, i, j =>
    if i < c.length ∧ j < c.length then compBlkB c i j
    else if c.length ≤ i ∧ c.length ≤ j then compMB l (i - c.length) (j - c.length) else false

@[expose] def colsOfB (Lb : List (List Bool)) (N : ℕ) : List ℕ :=
  (List.range N).map fun j => (List.range N).foldl
    (fun acc i => if compMB Lb i j then acc ||| 2 ^ i else acc) 0

section
variable {K : Type*} [Field K]

theorem vb_colsOfB [Finite K] (hK : Nat.card K = 2) (Lb : List (List Bool)) (N : ℕ) (i j : Fin N) :
    vb K N ((colsOfB Lb N).getD j 0) i = if compMB Lb i j then 1 else 0 := by
  have hj : (colsOfB Lb N).getD j 0 = (List.range N).foldl
      (fun acc i => if compMB Lb i j then acc ||| 2 ^ i else acc) 0 := by
    simp [colsOfB, List.getD_eq_getElem?_getD, j.2]
  rw [hj]
  simp only [vb]
  rw [foldl_cols_testBit]
  simp [i.2]

theorem getD_map_dec [DecidableEq K] (c : List K) (i : ℕ) :
    (c.map (fun a => decide (a = 1))).getD i false = decide (c.getD i 0 = 1) := by
  induction c generalizing i with
  | nil => simp
  | cons a c ih =>
    cases i with
    | zero => simp
    | succ i => simp only [List.map_cons, List.getD_cons_succ]; exact ih i

theorem compBlk_bits [Finite K] [DecidableEq K] (hK : Nat.card K = 2) (c : List K) (i j : ℕ) :
    compBlk c i j = if compBlkB (c.map (fun a => decide (a = 1))) i j then 1 else 0 := by
  have hneg : ∀ x : K, -x = x := by
    intro x
    rw [neg_eq_iff_add_eq_zero, ← two_smul K x, card_two_char hK, zero_smul]
  have h01 : ∀ x : K, x = if decide (x = 1) then 1 else 0 := by
    intro x
    rcases card_two_cases hK x with rfl | rfl <;> simp
  unfold compBlk compBlkB
  simp only [List.length_map, getD_map_dec]
  by_cases h : j + 1 = c.length
  · simp only [h, if_true]
    rw [hneg]
    exact h01 _
  · simp only [h, if_false]
    by_cases h2 : i = j + 1 <;> simp [h2]

theorem compM_bits [Finite K] [DecidableEq K] (hK : Nat.card K = 2) (L : List (List K)) :
    ∀ i j, compM L i j = if compMB (L.map (List.map (fun a => decide (a = 1)))) i j then 1 else 0 := by
  induction L with
  | nil => intro i j; simp [compM, compMB]
  | cons c L ih =>
    intro i j
    simp only [compM, compMB, List.map_cons, List.length_map]
    by_cases h1 : i < c.length ∧ j < c.length
    · rw [if_pos h1, if_pos h1]; exact compBlk_bits hK c i j
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : c.length ≤ i ∧ c.length ≤ j
      · rw [if_pos h2, if_pos h2]; exact ih _ _
      · rw [if_neg h2, if_neg h2]; simp

theorem compM_eq_mc [Finite K] [DecidableEq K] (hK : Nat.card K = 2) (N : ℕ) (L : List (List K)) :
    Matrix.of (fun i j : Fin N => compM L i j) =
      mc K N (colsOfB (L.map (List.map (fun a => decide (a = 1)))) N) := by
  ext i j
  simp only [Matrix.of_apply, mc]
  rw [vb_colsOfB hK, compM_bits hK]

theorem mulVec_eq_zero_of_inv {N : ℕ} (Pm Pi : Matrix (Fin N) (Fin N) K) (h2 : Pi * Pm = 1)
    (w : Fin N → K) (hw : Pm *ᵥ w = 0) : w = 0 := by
  have : w = (Pi * Pm) *ᵥ w := by rw [h2, Matrix.one_mulVec]
  rw [this, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_zero]

theorem finrank_ker_conj_le {N : ℕ} (A B Pm Pi : Matrix (Fin N) (Fin N) K) (h1 : Pm * Pi = 1)
    (h2 : Pi * Pm = 1) (hB : B = Pm * A * Pi) :
    Module.finrank K (LinearMap.ker (Tl B)) ≤ Module.finrank K (LinearMap.ker (Tl A)) := by
  have hker : LinearMap.ker (Tl B) = (LinearMap.ker (Tl A)).comap (Matrix.mulVecLin Pi) := by
    ext v
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Tl_apply, Matrix.mulVecLin_apply]
    rw [← conj_T A B Pm Pi h1 hB]
    constructor
    · intro h
      exact mulVec_eq_zero_of_inv Pm Pi h2 _ h
    · intro h; rw [h, Matrix.mulVec_zero]
  have hk0 : Module.finrank K (LinearMap.ker (Matrix.mulVecLin Pi)) = 0 := by
    have : LinearMap.ker (Matrix.mulVecLin Pi) = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro v hv
      have := congrArg (fun w => Pm *ᵥ w) hv
      simpa [Matrix.mulVec_mulVec, h1] using this
    rw [this]; simp
  rw [hker]
  have := finrank_comap_le (Matrix.mulVecLin Pi) (LinearMap.ker (Tl A))
  omega

theorem regC_assembly [Finite K] [DecidableEq K] (hK : Nat.card K = 2) (N : ℕ)
    (htab : ∀ Lb ∈ allLists [false, true] N N, ∃ cert, certOk N (colsOfB Lb N) cert = true)
    (A : Matrix (Fin N) (Fin N) K) (hdet : A.det = 1)
    (hker : Module.finrank K (LinearMap.ker (Tl A)) ≤ 1)
    (hexc : ¬ (N = 6 ∧ A * A + A + 1 = 0))
    (c0 r0 : Fin N → K) (hc : c0 ≠ 0) (hr : r0 ≠ 0) :
    ∃ (x : Fin 3 → (Fin N → K)) (u : Fin 2 → (Fin N → K)), IsFrame2 A A⁻¹ c0 r0 x u := by
  obtain ⟨l, hs, hne, Pm, Pi, h1, h2, hconj⟩ := exists_compM_conj A
  set Lb := l.map (List.map (fun a => decide (a = 1))) with hLb
  have hmem : Lb ∈ allLists [false, true] N N := by
    refine mem_allLists (fun x => by cases x <;> simp) N N Lb ?_ ?_ le_rfl
    · simp only [hLb, List.map_map]
      have : List.map (List.length ∘ List.map fun a => decide (a = 1)) l = List.map List.length l :=
        List.map_congr_left (fun c _ => by simp)
      rw [this]; exact hs
    · intro c hc'
      simp only [hLb, List.mem_map] at hc'
      obtain ⟨c', hc'', rfl⟩ := hc'
      have := hne c' hc''
      simpa using this
  obtain ⟨cert, hcert⟩ := htab Lb hmem
  have hB : mc K N (colsOfB Lb N) = Pm * A * Pi := by
    rw [← compM_eq_mc hK, hconj]
  have hu : IsUnit A.det := by rw [hdet]; exact isUnit_one
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hu
  have hdetB : (mc K N (colsOfB Lb N)).det = 1 := by
    rw [hB, Matrix.det_mul, Matrix.det_mul]
    have : Pm.det * Pi.det = 1 := by rw [← Matrix.det_mul, h1, Matrix.det_one]
    rw [mul_comm Pm.det A.det, mul_assoc, this, mul_one, hdet]
  have hkerB := (finrank_ker_conj_le A _ Pm Pi h1 h2 hB).trans hker
  have hexcB : ¬ (N = 6 ∧ mc K N (colsOfB Lb N) * mc K N (colsOfB Lb N) + mc K N (colsOfB Lb N) + 1 = 0) := by
    rintro ⟨hN, h0⟩
    apply hexc
    refine ⟨hN, ?_⟩
    set B := mc K N (colsOfB Lb N) with hBdef
    have hA' : A = Pi * B * Pm := by
      rw [hB]
      calc A = (Pi * Pm) * A * (Pi * Pm) := by rw [h2]; simp
        _ = _ := by simp only [Matrix.mul_assoc]
    have : A * A + A + 1 = Pi * (B * B + B + 1) * Pm := by
      have e : A * A = Pi * (B * B) * Pm := by
        rw [hA']
        calc Pi * B * Pm * (Pi * B * Pm) = Pi * B * (Pm * Pi) * B * Pm := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [h1]; simp only [Matrix.mul_assoc, Matrix.mul_one]
      rw [e]
      conv_lhs => rw [hA']
      calc Pi * (B * B) * Pm + Pi * B * Pm + 1 = Pi * (B * B) * Pm + Pi * B * Pm + Pi * Pm := by rw [h2]
        _ = _ := by simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_one]
    rw [this, h0]; simp
  have hc' : Pm *ᵥ c0 ≠ 0 := fun h => hc (mulVec_eq_zero_of_inv Pm Pi h2 _ h)
  have hr' : r0 ᵥ* Pi ≠ 0 := by
    intro h
    apply hr
    have : r0 = (r0 ᵥ* Pi) ᵥ* Pm := by rw [Matrix.vecMul_vecMul, h2, Matrix.vecMul_one]
    rw [this, h, Matrix.zero_vecMul]
  obtain ⟨x, u, hf⟩ := regC_core hK N (colsOfB Lb N) cert hcert hdetB hkerB hexcB (Pm *ᵥ c0) (r0 ᵥ* Pi) hc' hr'
  have hBi : (mc K N (colsOfB Lb N))⁻¹ = Pm * A⁻¹ * Pi := by
    apply Matrix.inv_eq_right_inv
    rw [hB]
    calc Pm * A * Pi * (Pm * A⁻¹ * Pi) = Pm * (A * (Pi * Pm) * A⁻¹) * Pi := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h2, Matrix.mul_one, hAA, Matrix.mul_one, h1]
  rw [hBi] at hf
  exact ⟨_, _, isFrame2_conj A A⁻¹ _ (Pm * A⁻¹ * Pi) Pm Pi h1 h2 hB rfl c0 r0 x u hf⟩

end

@[expose] def frames : List ℕ → List Fr
  | a :: b :: c :: d :: e :: r => ⟨a, b, c, d, e⟩ :: frames r
  | _ => []

@[expose] def Cert.ofCode : List ℕ → Cert
  | 0 :: v :: _ => .sing v
  | 1 :: v :: w :: _ => .k2 v w
  | 2 :: _ => .x1
  | 3 :: m :: r => .fam (frames (r.take (5 * m))) ((r.drop (5 * m)).take m)
      (((r.drop (5 * m)).drop m).take m)
  | _ => .sing 0

@[expose] def checkAll (N : ℕ) : List (List (List Bool)) → List (List ℕ) → Bool
  | [], [] => true
  | L :: ls, c :: cs => certOk N (colsOfB L N) (Cert.ofCode c) && checkAll N ls cs
  | _, _ => false

theorem checkAll_sound (N : ℕ) :
    ∀ (ls : List (List (List Bool))) (cs : List (List ℕ)), checkAll N ls cs = true →
      ∀ L ∈ ls, ∃ c, certOk N (colsOfB L N) c = true := by
  intro ls
  induction ls with
  | nil => intro cs _ L hL; simp at hL
  | cons L0 ls ih =>
    intro cs h L hL
    cases cs with
    | nil => simp [checkAll] at h
    | cons c cs =>
      simp only [checkAll, Bool.and_eq_true] at h
      rcases List.mem_cons.1 hL with rfl | hL
      · exact ⟨_, h.1⟩
      · exact ih cs h.2 L hL

theorem slices_cover {α : Type*} (l : List α) (k : ℕ) (hk : 0 < k) :
    ∀ a ∈ l, ∃ i : ℕ, i * k < l.length ∧ a ∈ (l.drop (i * k)).take k := by
  intro a ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
  refine ⟨j / k, ?_, ?_⟩
  · have := Nat.div_mul_le_self j k; omega
  · rw [List.mem_iff_getElem]
    refine ⟨j - j / k * k, ?_, ?_⟩
    · simp only [List.length_take, List.length_drop]
      have h1 : j % k < k := Nat.mod_lt _ hk
      have h2 : j / k * k + j % k = j := by rw [Nat.mul_comm]; exact Nat.div_add_mod j k
      omega
    · simp only [List.getElem_take, List.getElem_drop]
      congr 1
      have h2 : j / k * k + j % k = j := by rw [Nat.mul_comm]; exact Nat.div_add_mod j k
      omega

end CFSG.LeanEval.Ore.GLCore
