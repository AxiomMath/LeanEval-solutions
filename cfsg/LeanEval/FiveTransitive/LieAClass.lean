module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open Matrix Finset

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {d : ℕ}

/-- the number of `φ` with `φ ⬝ᵥ v = 0` is `Q^(d-1)` for `v ≠ 0`. -/
theorem card_dual_ker (v : Fin d → F) (hv : v ≠ 0) :
    (univ.filter fun φ : Fin d → F => φ ⬝ᵥ v = 0).card = Fintype.card F ^ (d - 1) := by
  let f : (Fin d → F) →ₗ[F] F :=
    { toFun := fun φ => φ ⬝ᵥ v
      map_add' := fun a b => add_dotProduct a b v
      map_smul' := fun c a => smul_dotProduct c a v }
  have hsurj : Function.Surjective f := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    intro c
    refine ⟨Pi.single i (c / v i), ?_⟩
    have hi' : v i ≠ 0 := hi
    simp [f, dotProduct_single, hi']
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at h1
  simp only [Module.finrank_self, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
  have h2 : Module.finrank F (LinearMap.ker f) = d - 1 := by omega
  letI : Fintype (LinearMap.ker f) := Fintype.ofFinite _
  have h3 : Fintype.card (LinearMap.ker f) = Fintype.card F ^ (d - 1) := by
    rw [Module.card_eq_pow_finrank (K := F), h2]
  rw [← h3, ← Fintype.card_coe]
  apply Fintype.card_congr
  exact Equiv.subtypeEquivRight (fun φ => by simp [f])


/-- pairs `(v, φ)` of nonzero vectors with `φ ⬝ᵥ v = 0`. -/
def pairSet (F : Type) [Field F] [Fintype F] [DecidableEq F] (d : ℕ) :
    Finset ((Fin d → F) × (Fin d → F)) :=
  univ.filter fun p => p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ⬝ᵥ p.1 = 0

theorem card_pairSet : (pairSet F d).card ≤ (Fintype.card F ^ d - 1) * (Fintype.card F ^ (d - 1) - 1) := by
  have h1 : (univ.filter fun v : Fin d → F => v ≠ 0).card = Fintype.card F ^ d - 1 := by
    rw [Finset.filter_ne' , Finset.card_erase_of_mem (mem_univ _)]
    simp
  rw [← h1, mul_comm]
  apply Finset.card_le_mul_card_image_of_maps_to (f := fun p => p.1)
    (t := univ.filter fun v : Fin d → F => v ≠ 0)
  · intro p hp
    simp only [pairSet, mem_filter, mem_univ, true_and] at hp ⊢
    exact hp.1
  · intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv
    have hk := card_dual_ker v hv
    have : (({a ∈ pairSet F d | a.1 = v}).card) ≤
        ((univ.filter fun φ : Fin d → F => φ ⬝ᵥ v = 0).erase 0).card := by
      apply Finset.card_le_card_of_injOn (fun p => p.2)
      · intro p hp
        simp only [pairSet, coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq] at hp
        simp only [coe_erase, coe_filter, mem_univ, true_and, Set.mem_diff, Set.mem_setOf_eq,
          Set.mem_singleton_iff]
        rw [hp.2] at *
        exact ⟨by simpa [hp.2] using hp.1.2.2, hp.1.2.1⟩
      · intro p hp q hq h
        simp only [pairSet, coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq] at hp hq
        exact Prod.ext (hp.2.trans hq.2.symm) h
    rw [Finset.card_erase_of_mem (by simp), hk] at this
    exact this


/-- the rank-one unipotent matrices `1 + v φᵀ`. -/
def tvSet (F : Type) [Field F] [Fintype F] [DecidableEq F] (d : ℕ) : Finset (Matrix (Fin d) (Fin d) F) :=
  (pairSet F d).image fun p => 1 + vecMulVec p.1 p.2

theorem card_tvSet : (tvSet F d).card * (Fintype.card F - 1) ≤
    (Fintype.card F ^ d - 1) * (Fintype.card F ^ (d - 1) - 1) := by
  refine le_trans ?_ card_pairSet
  rw [mul_comm]
  apply Finset.mul_card_image_le_card
  intro A hA
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hA
  have hp' : p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ⬝ᵥ p.1 = 0 := (Finset.mem_filter.mp hp).2
  have : Fintype.card Fˣ ≤ (({a ∈ pairSet F d | (1 + vecMulVec a.1 a.2 : Matrix (Fin d) (Fin d) F) =
      1 + vecMulVec p.1 p.2})).card := by
    rw [← Finset.card_univ]
    apply Finset.card_le_card_of_injOn (fun u : Fˣ => ((u : F) • p.1, ((u⁻¹ : Fˣ) : F) • p.2))
    · intro u _
      obtain ⟨h1, h2, h3⟩ := hp'
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · simp only [pairSet, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨smul_ne_zero u.ne_zero h1, smul_ne_zero (u⁻¹).ne_zero h2, ?_⟩
        rw [smul_dotProduct, dotProduct_smul]; simp [h3]
      · ext i j
        simp [vecMulVec_apply, mul_comm, mul_left_comm, mul_assoc, u.ne_zero]
    · intro u _ w _ h
      have := congrArg Prod.fst h
      simp only at this
      apply Units.ext
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hp'.1
      have := congrFun this i
      simp only [Pi.smul_apply, smul_eq_mul] at this
      exact mul_right_cancel₀ hi this
  simpa [Fintype.card_units] using this


theorem conj_mem_tvSet {t : Matrix (Fin d) (Fin d) F} (ht : t ∈ tvSet F d)
    (C D : Matrix (Fin d) (Fin d) F) (hCD : C * D = 1) (hDC : D * C = 1) :
    C * t * D ∈ tvSet F d := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
  have hp' : p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ⬝ᵥ p.1 = 0 := (Finset.mem_filter.mp hp).2
  refine Finset.mem_image.mpr ⟨(C *ᵥ p.1, p.2 ᵥ* D), ?_, ?_⟩
  · simp only [pairSet, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_, ?_⟩
    · intro h
      apply hp'.1
      have := congrArg (fun w => D *ᵥ w) h
      simpa [mulVec_mulVec, hDC] using this
    · intro h
      apply hp'.2.1
      have := congrArg (fun w => w ᵥ* C) h
      simpa [vecMul_vecMul, hDC] using this
    · rw [← dotProduct_mulVec, mulVec_mulVec, hDC]; simpa using hp'.2.2
  · simp only
    rw [Matrix.mul_add, mul_one, Matrix.add_mul, hCD, mul_vecMulVec, vecMulVec_mul]


open Matrix in
/-- an elementary transvection in `SL(r+2, F)`. -/
def t0 (F : Type) [Field F] [DecidableEq F] (r : ℕ) : Matrix.SpecialLinearGroup (Fin (r + 2)) F :=
  ⟨Matrix.transvection 0 1 1, by
    rw [Matrix.det_transvection_of_ne _ _ (by simp)]⟩

theorem t0_mem (r : ℕ) : ((t0 F r : Matrix.SpecialLinearGroup (Fin (r + 2)) F) : Matrix (Fin (r+2)) (Fin (r+2)) F) ∈ tvSet F (r + 2) := by
  refine Finset.mem_image.mpr ⟨(Pi.single 0 1, Pi.single 1 1), ?_, ?_⟩
  · simp only [pairSet, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_, ?_⟩
    · intro h; have := congrFun h 0; simp at this
    · intro h; have := congrFun h 1; simp at this
    · simp [dotProduct_single]
  · simp only [t0, Matrix.transvection]
    ext i j
    simp [vecMulVec_apply, Matrix.single_apply, Pi.single_apply]
    by_cases hj : j = 1 <;> by_cases hi : i = 0 <;> simp [hi, hj, eq_comm]


open Matrix in
theorem exists_transvection_class (r : ℕ) :
    ∃ g : Matrix.ProjectiveSpecialLinearGroup (Fin (r + 2)) F, g ≠ 1 ∧
      Nat.card {h // IsConj g h} * (Fintype.card F - 1) ≤
        (Fintype.card F ^ (r + 2) - 1) * (Fintype.card F ^ (r + 1) - 1) := by
  classical
  refine ⟨QuotientGroup.mk (t0 F r), ?_, ?_⟩
  · intro h
    rw [QuotientGroup.eq_one_iff, Matrix.SpecialLinearGroup.mem_center_iff] at h
    obtain ⟨z, -, hz⟩ := h
    have := congrArg (fun A : Matrix (Fin (r + 2)) (Fin (r + 2)) F => A 0 1) hz
    simp [t0, Matrix.transvection, Matrix.scalar_apply, Matrix.diagonal_apply] at this
  · refine le_trans (Nat.mul_le_mul_right _ ?_) card_tvSet
    have key : ∀ h : {h // IsConj (QuotientGroup.mk (t0 F r) :
        Matrix.ProjectiveSpecialLinearGroup (Fin (r + 2)) F) h},
        ∃ s : Matrix.SpecialLinearGroup (Fin (r + 2)) F,
          (s : Matrix (Fin (r+2)) (Fin (r+2)) F) ∈ tvSet F (r + 2) ∧
            (QuotientGroup.mk s : Matrix.ProjectiveSpecialLinearGroup (Fin (r + 2)) F) = h.1 := by
      rintro ⟨h, hh⟩
      obtain ⟨c, hc⟩ := isConj_iff.mp hh
      obtain ⟨c', rfl⟩ := QuotientGroup.mk_surjective c
      refine ⟨c' * t0 F r * c'⁻¹, ?_, ?_⟩
      · have hCD : (c' : Matrix (Fin (r+2)) (Fin (r+2)) F) * ((c'⁻¹ : Matrix.SpecialLinearGroup _ F) : Matrix _ _ F) = 1 := by
          rw [← Matrix.SpecialLinearGroup.coe_mul]; simp
        have hDC : ((c'⁻¹ : Matrix.SpecialLinearGroup _ F) : Matrix (Fin (r+2)) (Fin (r+2)) F) * (c' : Matrix _ _ F) = 1 := by
          rw [← Matrix.SpecialLinearGroup.coe_mul]; simp
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
        exact conj_mem_tvSet (t0_mem r) _ _ hCD hDC
      · simpa using hc
    choose f hf1 hf2 using key
    have hinj : Function.Injective
        (fun h => (⟨(f h : Matrix (Fin (r+2)) (Fin (r+2)) F), hf1 h⟩ : {M // M ∈ tvSet F (r + 2)})) := by
      intro h h' e
      have e1 : f h = f h' := Matrix.SpecialLinearGroup.ext _ _ (fun i j => by
        have := congrArg (fun x : {M // M ∈ tvSet F (r + 2)} => x.1 i j) e
        simpa using this)
      apply Subtype.ext
      rw [← hf2 h, ← hf2 h', e1]
    have := Nat.card_le_card_of_injective _ hinj
    simpa [Nat.card_eq_fintype_card] using this

end CFSG.Applications.LeanEval.FiveTransitive
