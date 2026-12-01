module

public import CFSG.LieType.Chevalley.RankOneGaussian
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Route P (L1): `SL₂(K)`, `K` finite of characteristic 2, is strongly real with one class of
nontrivial involutions.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.L1

open CFSG.LieType.Chevalley Matrix

variable {K : Type} [Field K] [CharP K 2]

theorem two_eq_zero' : (2 : K) = 0 := CharP.cast_eq_zero K 2

/-- The antidiagonal involution `[[0,c],[c⁻¹,0]]`. -/
@[expose] def antiSL (c : K) (hc : c ≠ 0) : SL2 K :=
  ⟨!![0, c; c⁻¹, 0], by
    rw [det_fin_two_of, mul_inv_cancel₀ hc]; linear_combination (-1 : K) * (two_eq_zero' (K := K))⟩

theorem coe_antiSL (c : K) (hc : c ≠ 0) :
    ((antiSL c hc : SL2 K) : Matrix (Fin 2) (Fin 2) K) = !![0, c; c⁻¹, 0] := rfl

theorem antiSL_mul_self (c : K) (hc : c ≠ 0) : antiSL c hc * antiSL c hc = 1 := by
  refine SL2_ext ?_ ?_ ?_ ?_ <;>
    simp [coe_antiSL, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hc]

theorem antiSL_ne_one (c : K) (hc : c ≠ 0) : antiSL c hc ≠ 1 := by
  intro h
  have := congrArg (fun g : SL2 K => (g : Matrix (Fin 2) (Fin 2) K) 0 0) h
  simp [coe_antiSL] at this

theorem antiSL_conj (M : SL2 K) (c : K) (hc : c ≠ 0)
    (h : c ^ 2 * (M : Matrix (Fin 2) (Fin 2) K) 1 0 = (M : Matrix (Fin 2) (Fin 2) K) 0 1) :
    antiSL c hc * M * antiSL c hc = M⁻¹ := by
  have hd := M.det_coe
  rw [det_fin_two] at hd
  refine SL2_ext ?_ ?_ ?_ ?_ <;>
    simp [coe_antiSL, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_inv,
      adjugate_fin_two, hc, Matrix.vecMul, dotProduct] <;> field_simp
  · linear_combination h + ((M : Matrix (Fin 2) (Fin 2) K) 0 1) * (two_eq_zero' (K := K))
  · linear_combination (-1 : K) * h +
      (c ^ 2 * (M : Matrix (Fin 2) (Fin 2) K) 1 0) * (two_eq_zero' (K := K))


theorem exists_sq_char_two [Finite K] (x : K) : ∃ c : K, c ^ 2 = x := by
  obtain ⟨c, hc⟩ := FiniteField.isSquare_of_char_two (ringChar.eq K 2) x
  exact ⟨c, by rw [hc]; ring⟩

/-- Good: `M₀₁ = 0 ↔ M₁₀ = 0`. -/
theorem exists_inv_conj_good [Finite K] (M : SL2 K)
    (hg : (M : Matrix (Fin 2) (Fin 2) K) 0 1 = 0 ↔ (M : Matrix (Fin 2) (Fin 2) K) 1 0 = 0) :
    ∃ A : SL2 K, A * A = 1 ∧ A ≠ 1 ∧ A * M * A = M⁻¹ := by
  by_cases h0 : (M : Matrix (Fin 2) (Fin 2) K) 0 1 = 0
  · refine ⟨antiSL 1 one_ne_zero, antiSL_mul_self _ _, antiSL_ne_one _ _, antiSL_conj M 1 _ ?_⟩
    rw [h0, (hg.1 h0)]; simp
  · have h1 : (M : Matrix (Fin 2) (Fin 2) K) 1 0 ≠ 0 := fun h => h0 (hg.2 h)
    obtain ⟨c, hc⟩ := exists_sq_char_two ((M : Matrix (Fin 2) (Fin 2) K) 0 1 /
      (M : Matrix (Fin 2) (Fin 2) K) 1 0)
    have hc0 : c ≠ 0 := by
      rintro rfl
      have : (M : Matrix (Fin 2) (Fin 2) K) 0 1 / (M : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 := by
        rw [← hc]; ring
      exact h0 ((div_eq_zero_iff.1 this).resolve_right h1)
    refine ⟨antiSL c hc0, antiSL_mul_self _ _, antiSL_ne_one _ _, antiSL_conj M c hc0 ?_⟩
    rw [hc]; field_simp

theorem coe_vSL_conj (y : K) (M : SL2 K) :
    ((vSL y * M * (vSL y)⁻¹ : SL2 K) : Matrix (Fin 2) (Fin 2) K) 0 1 =
      (M : Matrix (Fin 2) (Fin 2) K) 0 1 ∧
    ((vSL y * M * (vSL y)⁻¹ : SL2 K) : Matrix (Fin 2) (Fin 2) K) 1 0 =
      (M : Matrix (Fin 2) (Fin 2) K) 1 0 + y * ((M : Matrix (Fin 2) (Fin 2) K) 0 0 -
        (M : Matrix (Fin 2) (Fin 2) K) 1 1) - y ^ 2 * (M : Matrix (Fin 2) (Fin 2) K) 0 1 := by
  constructor <;>
  · simp [coe_vSL, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
    try ring

theorem coe_uSL_conj (x : K) (M : SL2 K) :
    ((uSL x * M * (uSL x)⁻¹ : SL2 K) : Matrix (Fin 2) (Fin 2) K) 1 0 =
      (M : Matrix (Fin 2) (Fin 2) K) 1 0 ∧
    ((uSL x * M * (uSL x)⁻¹ : SL2 K) : Matrix (Fin 2) (Fin 2) K) 0 1 =
      (M : Matrix (Fin 2) (Fin 2) K) 0 1 + x * ((M : Matrix (Fin 2) (Fin 2) K) 1 1 -
        (M : Matrix (Fin 2) (Fin 2) K) 0 0) - x ^ 2 * (M : Matrix (Fin 2) (Fin 2) K) 1 0 := by
  constructor <;>
  · simp [coe_uSL, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
    try ring


theorem exists_ne_two_aux [Finite K] (h3 : 3 ≤ Nat.card K) (t : K) : ∃ y : K, y ≠ 0 ∧ y ≠ t := by
  classical
  haveI := Fintype.ofFinite K
  by_contra h
  push Not at h
  have hsub : (Finset.univ : Finset K) ⊆ {0, t} := fun y _ => by
    by_cases hy : y = 0
    · simp [hy]
    · simp [h y hy]
  have := Finset.card_le_card hsub
  have h2 := Finset.card_le_two (a := (0 : K)) (b := t)
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at this
  omega

theorem exists_inv_conj [Finite K] (h3 : 3 ≤ Nat.card K) (M : SL2 K) :
    ∃ A : SL2 K, A * A = 1 ∧ A ≠ 1 ∧ A * M * A = M⁻¹ := by
  set p := (M : Matrix (Fin 2) (Fin 2) K) 0 0 with hp
  set q := (M : Matrix (Fin 2) (Fin 2) K) 0 1 with hq
  set r := (M : Matrix (Fin 2) (Fin 2) K) 1 0 with hr
  set s := (M : Matrix (Fin 2) (Fin 2) K) 1 1 with hs
  by_cases hg : q = 0 ↔ r = 0
  · exact exists_inv_conj_good M hg
  · -- conjugate to a good matrix
    have key : ∃ g : SL2 K, ((g * M * g⁻¹ : SL2 K) : Matrix (Fin 2) (Fin 2) K) 0 1 = 0 ↔
        ((g * M * g⁻¹ : SL2 K) : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 := by
      by_cases hq0 : q = 0
      · have hr0 : r ≠ 0 := fun h => hg ⟨fun _ => h, fun _ => hq0⟩
        obtain ⟨x, hx0, hx1⟩ := exists_ne_two_aux h3 ((s - p) / r)
        refine ⟨uSL x, ?_⟩
        obtain ⟨h1, h2⟩ := coe_uSL_conj x M
        rw [h1, h2]
        simp only [← hp, ← hq, ← hr, ← hs]
        rw [hq0]
        have hne : x * (s - p) - x ^ 2 * r ≠ 0 := by
          intro h
          apply hx1
          have : x * ((s - p) - x * r) = 0 := by linear_combination h
          rcases mul_eq_zero.1 this with h | h
          · exact absurd h hx0
          · field_simp; linear_combination -h
        simp only [zero_add]
        exact ⟨fun h => absurd h hne, fun h => absurd h hr0⟩
      · have hr0 : r = 0 := by_contra fun h => hg ⟨fun h' => absurd h' hq0, fun h' => absurd h' h⟩
        obtain ⟨y, hy0, hy1⟩ := exists_ne_two_aux h3 ((p - s) / q)
        refine ⟨vSL y, ?_⟩
        obtain ⟨h1, h2⟩ := coe_vSL_conj y M
        rw [h1, h2]
        simp only [← hp, ← hq, ← hr, ← hs]
        rw [hr0]
        have hne : y * (p - s) - y ^ 2 * q ≠ 0 := by
          intro h
          apply hy1
          have : y * ((p - s) - y * q) = 0 := by linear_combination h
          rcases mul_eq_zero.1 this with h | h
          · exact absurd h hy0
          · field_simp; linear_combination -h
        simp only [zero_add]
        exact ⟨fun h => absurd h hq0, fun h => absurd h hne⟩
    obtain ⟨g, hgood⟩ := key
    obtain ⟨A', hA1, hA2, hA3⟩ := exists_inv_conj_good (g * M * g⁻¹) hgood
    refine ⟨g⁻¹ * A' * g, ?_, ?_, ?_⟩
    · calc g⁻¹ * A' * g * (g⁻¹ * A' * g) = g⁻¹ * (A' * A') * g := by group
        _ = 1 := by rw [hA1]; group
    · intro h
      apply hA2
      have : A' = g * 1 * g⁻¹ := by
        rw [← h]; group
      rw [this]; group
    · have : g⁻¹ * A' * g * M * (g⁻¹ * A' * g) = g⁻¹ * (A' * (g * M * g⁻¹) * A') * g := by group
      rw [this, hA3]; group


/-- `SL₂` element from entries. -/
@[expose] def mkSL (p q r s : K) (h : p * s - q * r = 1) : SL2 K :=
  ⟨!![p, q; r, s], by rw [det_fin_two_of]; exact h⟩

theorem coe_mkSL (p q r s : K) (h : p * s - q * r = 1) :
    ((mkSL p q r s h : SL2 K) : Matrix (Fin 2) (Fin 2) K) = !![p, q; r, s] := rfl

theorem invol_conj_u1 [Finite K] (M : SL2 K) (h1 : M * M = 1) (hne : M ≠ 1) :
    ∃ g : SL2 K, g * M * g⁻¹ = uSL 1 := by
  have hd := M.det_coe
  rw [det_fin_two] at hd
  have e : ∀ i j, ((M * M : SL2 K) : Matrix (Fin 2) (Fin 2) K) i j =
      (1 : Matrix (Fin 2) (Fin 2) K) i j := fun i j => by rw [h1]; rfl
  have e00 := e 0 0
  have e01 := e 0 1
  have e10 := e 1 0
  have e11 := e 1 1
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one,
    not_false_eq_true, Fin.one_eq_zero_iff, one_ne_zero] at e00 e01 e10 e11
  suffices hh : ∃ H : SL2 K, M * H = H * uSL 1 by
    obtain ⟨H, hH⟩ := hh
    refine ⟨H⁻¹, ?_⟩
    rw [inv_inv, mul_assoc, hH]; group
  obtain ⟨p, hp⟩ : ∃ p, (M : Matrix (Fin 2) (Fin 2) K) 0 0 = p := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, (M : Matrix (Fin 2) (Fin 2) K) 0 1 = q := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, (M : Matrix (Fin 2) (Fin 2) K) 1 0 = r := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, (M : Matrix (Fin 2) (Fin 2) K) 1 1 = s := ⟨_, rfl⟩
  simp only [hp, hq, hr, hs] at e00 e01 e10 e11 hd
  have h2 : (2 : K) = 0 := two_eq_zero'
  by_cases hq0 : q = 0
  · subst hq0
    have hp1 : p = 1 := by
      have : (p + 1) ^ 2 = 0 := by linear_combination e00 + (p + 1) * h2
      have := pow_eq_zero_iff (two_ne_zero) |>.1 this
      linear_combination this - h2
    have hs1 : s = 1 := by
      have : (s + 1) ^ 2 = 0 := by linear_combination e11 + (s + 1) * h2
      have := pow_eq_zero_iff (two_ne_zero) |>.1 this
      linear_combination this - h2
    have hr0 : r ≠ 0 := by
      intro hr0
      apply hne
      refine SL2_ext ?_ ?_ ?_ ?_ <;> simp [hp, hq, hr, hs, hp1, hs1, hr0]
    subst hp1 hs1
    obtain ⟨κ, hκ⟩ := exists_sq_char_two r⁻¹
    have hκr : κ ^ 2 * r = 1 := by rw [hκ]; field_simp
    refine ⟨mkSL (κ * (1 + 1)) κ (κ * r) 0 (by linear_combination (-1 : K) * hκr - h2), ?_⟩
    refine SL2_ext ?_ ?_ ?_ ?_ <;>
      simp [coe_mkSL, coe_uSL, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
        Fin.sum_univ_two, hp, hq, hr, hs]
    · exact Or.inr (by linear_combination h2)
    · exact Or.inr (Or.inr (by linear_combination h2))
    · ring
  · have hq0' : q ≠ 0 := hq0
    have htr : p + s = 0 := by
      have : q * (p + s) = 0 := by linear_combination e01
      exact (mul_eq_zero.1 this).resolve_left hq0'
    obtain ⟨κ, hκ⟩ := exists_sq_char_two q⁻¹
    have hκq : κ ^ 2 * q = 1 := by rw [hκ]; field_simp
    refine ⟨mkSL (κ * q) 0 (κ * (s + 1)) κ (by linear_combination hκq), ?_⟩
    refine SL2_ext ?_ ?_ ?_ ?_ <;>
      simp [coe_mkSL, coe_uSL, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
        Fin.sum_univ_two, hp, hq, hr, hs]
    all_goals first | ring1 | linear_combination κ * e01 | linear_combination κ * e11 | linear_combination (-κ) * h2


theorem uSL_mul_uSL (a b : K) : uSL a * uSL b = uSL (a + b) := by
  refine SL2_ext ?_ ?_ ?_ ?_ <;>
    simp [coe_uSL, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem uSL_zero' : (uSL (0 : K)) = 1 := by
  refine SL2_ext ?_ ?_ ?_ ?_ <;> simp [coe_uSL]

theorem uSL_ne_one {a : K} (ha : a ≠ 0) : uSL a ≠ 1 := by
  intro h
  have := congrArg (fun g : SL2 K => (g : Matrix (Fin 2) (Fin 2) K) 0 1) h
  simp [coe_uSL] at this
  exact ha this

theorem sl2_conj_invol [Finite K] {a b : SL2 K} (ha : a * a = 1) (ha1 : a ≠ 1) (hb : b * b = 1)
    (hb1 : b ≠ 1) : ∃ g : SL2 K, g * a * g⁻¹ = b := by
  obtain ⟨g, hg⟩ := invol_conj_u1 a ha ha1
  obtain ⟨h, hh⟩ := invol_conj_u1 b hb hb1
  refine ⟨h⁻¹ * g, ?_⟩
  calc h⁻¹ * g * a * (h⁻¹ * g)⁻¹ = h⁻¹ * (g * a * g⁻¹) * h := by group
    _ = b := by rw [hg, ← hh]; group

theorem sl2_strongly_real [Finite K] (h3 : 3 ≤ Nat.card K) (M : SL2 K) :
    M = 1 ∨ ∃ a b : SL2 K, a * a = 1 ∧ b * b = 1 ∧ a ≠ 1 ∧ b ≠ 1 ∧ M = a * b := by
  by_cases hM1 : M = 1
  · exact Or.inl hM1
  right
  by_cases hM2 : M * M = 1
  · obtain ⟨g, hg⟩ := invol_conj_u1 M hM2 hM1
    obtain ⟨d, hd0, hd1⟩ := exists_ne_two_aux h3 1
    have hM : M = g⁻¹ * uSL 1 * g := by rw [← hg]; group
    have h2 : (2 : K) = 0 := two_eq_zero'
    have hsum : d + (1 + d) = 1 := by linear_combination d * h2
    have hdd : d + d = 0 := by linear_combination d * h2
    have hdd' : (1 + d) + (1 + d) = 0 := by linear_combination (1 + d) * h2
    have hconj : ∀ x : K, x ≠ 0 → g⁻¹ * uSL x * g ≠ 1 := by
      intro x hx h
      apply uSL_ne_one hx
      calc uSL x = g * (g⁻¹ * uSL x * g) * g⁻¹ := by group
        _ = 1 := by rw [h]; group
    refine ⟨g⁻¹ * uSL d * g, g⁻¹ * uSL (1 + d) * g, ?_, ?_, hconj d hd0, ?_, ?_⟩
    · calc g⁻¹ * uSL d * g * (g⁻¹ * uSL d * g) = g⁻¹ * (uSL d * uSL d) * g := by group
        _ = 1 := by rw [uSL_mul_uSL, hdd, uSL_zero']; group
    · calc g⁻¹ * uSL (1 + d) * g * (g⁻¹ * uSL (1 + d) * g)
          = g⁻¹ * (uSL (1 + d) * uSL (1 + d)) * g := by group
        _ = 1 := by rw [uSL_mul_uSL, hdd', uSL_zero']; group
    · refine hconj _ fun h0 => hd1 ?_
      linear_combination h0 - h2
    · calc M = g⁻¹ * uSL 1 * g := hM
        _ = g⁻¹ * uSL d * g * (g⁻¹ * uSL (1 + d) * g) := by
          rw [show g⁻¹ * uSL d * g * (g⁻¹ * uSL (1 + d) * g) = g⁻¹ * (uSL d * uSL (1 + d)) * g by
            group, uSL_mul_uSL, hsum]
  · obtain ⟨A, hA1, hA2, hA3⟩ := exists_inv_conj h3 M
    refine ⟨M * A, A, ?_, hA1, ?_, hA2, ?_⟩
    · calc M * A * (M * A) = M * (A * M * A) := by group
        _ = 1 := by rw [hA3]; group
    · intro h
      apply hM2
      have : M = A := by
        have hAi : A⁻¹ = A := inv_eq_of_mul_eq_one_right hA1
        have : M = A⁻¹ := eq_inv_of_mul_eq_one_left h
        rw [this, hAi]
      rw [this]; exact hA1
    · calc M = M * (A * A) := by rw [hA1]; group
        _ = M * A * A := by group


theorem WSL_eq_uvu : (WSL : SL2 K) = uSL 1 * vSL (-1) * uSL 1 := by
  ext i j
  simp only [Matrix.SpecialLinearGroup.coe_mul, coe_uSL, coe_vSL, coe_WSL]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem HSL_mul_WSL (t : Kˣ) :
    HSL t * (WSL : SL2 K) = uSL (t : K) * vSL (-((t⁻¹ : Kˣ) : K)) * uSL (t : K) := by
  ext i j
  simp only [Matrix.SpecialLinearGroup.coe_mul, coe_uSL, coe_vSL, coe_WSL, coe_HSL]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- `SL₂(K)` is generated by the upper and lower unitriangular matrices. -/
theorem sl2_mem_closure (M : SL2 K) :
    M ∈ Subgroup.closure {g : SL2 K | ∃ c : K, g = uSL c ∨ g = vSL c} := by
  set C := Subgroup.closure {g : SL2 K | ∃ c : K, g = uSL c ∨ g = vSL c} with hC
  have hu : ∀ c, uSL c ∈ C := fun c => Subgroup.subset_closure ⟨c, Or.inl rfl⟩
  have hv : ∀ c, vSL c ∈ C := fun c => Subgroup.subset_closure ⟨c, Or.inr rfl⟩
  have hW : (WSL : SL2 K) ∈ C := by
    rw [WSL_eq_uvu]; exact mul_mem (mul_mem (hu 1) (hv (-1))) (hu 1)
  have hH : ∀ t : Kˣ, (HSL t : SL2 K) ∈ C := by
    intro t
    have : (HSL t : SL2 K) = uSL (t : K) * vSL (-((t⁻¹ : Kˣ) : K)) * uSL (t : K) * WSL⁻¹ := by
      rw [← HSL_mul_WSL]; group
    rw [this]
    exact mul_mem (mul_mem (mul_mem (hu _) (hv _)) (hu _)) (inv_mem hW)
  by_cases h0 : (M : Matrix (Fin 2) (Fin 2) K) 1 0 = 0
  · rw [eq_HSL_mul_uSL h0]
    exact mul_mem (hH _) (hu _)
  · rw [eq_uSL_mul_HSL_mul_WSL_mul_uSL h0]
    exact mul_mem (mul_mem (mul_mem (hu _) (hH _)) hW) (hu _)

end CFSG.LeanEval.Ore.L1
