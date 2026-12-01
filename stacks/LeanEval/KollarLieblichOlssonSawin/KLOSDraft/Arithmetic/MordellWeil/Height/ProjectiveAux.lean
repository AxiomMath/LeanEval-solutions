module

public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.Order.Northcott
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

set_option maxSynthPendingDepth 3

/-!
# Auxiliary lemmas for `hasProjHeight_of_admNorthcott` (node `W1d`)

Homogeneous components of products, the Nullstellensatz identity with polynomial coefficients
extracted from `X_k ^ e ∈ (F) + J`, and Northcott on `ℙ^ι(K)` from Northcott on `K`.
-/

@[expose] public noncomputable section

open MvPolynomial

namespace KLOS.MordellWeil.Height.W1d

variable {K : Type*} [Field K]

open DirectSum in
theorem homogeneousComponent_mul_of_isHomogeneous {ι : Type*} (a F : MvPolynomial ι K) {d : ℕ}
    (hF : F.IsHomogeneous d) (e : ℕ) :
    homogeneousComponent (e + d) (a * F) = homogeneousComponent e a * F := by
  letI := MvPolynomial.gradedAlgebra (σ := ι) (R := K)
  have hF' : F ∈ homogeneousSubmodule ι K d := hF
  have h := coe_decompose_mul_of_right_mem_of_le (𝒜 := homogeneousSubmodule ι K) (a := a)
    (n := e + d) hF' (Nat.le_add_left d e)
  simp only [Nat.add_sub_cancel] at h
  have h1 : ∀ (φ : MvPolynomial ι K) (i : ℕ),
      ((decompose (homogeneousSubmodule ι K) φ i : homogeneousSubmodule ι K i) : MvPolynomial ι K)
        = homogeneousComponent i φ := fun φ i => decomposition.decompose'_apply φ i
  rw [h1, h1] at h
  rwa [Nat.add_sub_cancel] at h

/-- From `X_k ^ e ∈ (F) + J` we extract coefficients `q` with `∑ q_{kj}(v) F_j(v) = v_k^(e+d)` on `V(J)`. -/
theorem exists_identity {ι κ : Type} [Fintype ι] [Fintype κ] (J : Ideal (MvPolynomial ι K))
    (F : κ → MvPolynomial ι K) (d : ℕ)
    (hJ : ∀ p ∈ J, ∀ n, homogeneousComponent n p ∈ J) (hF : ∀ j, (F j).IsHomogeneous d)
    (e : ℕ) (he : ∀ i, (X i : MvPolynomial ι K) ^ e ∈ Ideal.span (Set.range F) ⊔ J) :
    ∃ q : ι × κ → MvPolynomial ι K, (∀ a, (q a).IsHomogeneous e) ∧
      ∀ (v : ι → K), (∀ p ∈ J, eval v p = 0) → ∀ k,
        ∑ j, eval v (q (k, j)) * eval v (F j) = v k ^ (e + d) := by
  have key : ∀ k, ∃ (a : κ → MvPolynomial ι K) (p : MvPolynomial ι K), p ∈ J ∧
      ∑ j, a j * F j + p = (X k : MvPolynomial ι K) ^ (e + d) := by
    intro k
    have h1 : (X k : MvPolynomial ι K) ^ (e + d) ∈ Ideal.span (Set.range F) ⊔ J := by
      rw [pow_add, mul_comm]
      exact Ideal.mul_mem_left _ _ (he k)
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp h1
    obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).mp hy
    exact ⟨c, z, hz, by rw [hc, hyz]⟩
  choose a p hpJ hsum using key
  refine ⟨fun x => homogeneousComponent e (a x.1 x.2), fun x => homogeneousComponent_isHomogeneous _ _, ?_⟩
  intro v hv k
  have h1 := congrArg (homogeneousComponent (e + d)) (hsum k)
  rw [map_add, map_sum] at h1
  simp only [homogeneousComponent_mul_of_isHomogeneous _ _ (hF _)] at h1
  have h2 : homogeneousComponent (e + d) ((X k : MvPolynomial ι K) ^ (e + d)) =
      (X k : MvPolynomial ι K) ^ (e + d) := by
    have hm : (X k : MvPolynomial ι K) ^ (e + d) ∈ homogeneousSubmodule ι K (e + d) := by
      simpa using (isHomogeneous_X K k).pow (e + d)
    rw [homogeneousComponent_of_mem hm, if_pos rfl]
  rw [h2] at h1
  have h3 := congrArg (eval v) h1
  rw [map_add, map_sum, hv _ (hJ _ (hpJ k) _), add_zero] at h3
  simpa using h3


/-- Northcott on `ℙ^ι(K)` from Northcott on `K`: the point is determined by the finitely many
ratios `v_j / v_i`, each of height `≤ mulHeight v`. -/
theorem northcott_proj {ι : Type} [Fintype ι] [Height.AdmissibleAbsValues K]
    (hN : Northcott (Height.mulHeight₁ (K := K))) (B : ℝ) :
    {x : Projectivization K (ι → K) | Projectivization.logHeight x ≤ B}.Finite := by
  classical
  have hfin : {t : K | Height.mulHeight₁ t ≤ Real.exp B}.Finite := hN.finite_le _
  let S : Finset K := hfin.toFinset
  let g : ι × (ι → S) → Projectivization K (ι → K) := fun p =>
    Projectivization.mk K (Function.update (fun j => ((p.2 j : S) : K)) p.1 1) (by
      intro h
      have := congrFun h p.1
      simp at this)
  refine (Set.finite_range g).subset ?_
  intro x hx
  induction x using Projectivization.ind with
  | h v hv =>
    have hx' : Height.logHeight v ≤ B := by
      simpa [Projectivization.logHeight_mk] using hx
    obtain ⟨i, hi'⟩ := Function.ne_iff.mp hv
    have hi : v i ≠ 0 := hi'
    have hmul : Height.mulHeight v ≤ Real.exp B := by
      rw [Height.logHeight_eq_log_mulHeight,
        Real.log_le_iff_le_exp (Height.mulHeight_pos v)] at hx'
      exact hx'
    have hj : ∀ j, v j / v i ∈ S := by
      intro j
      simp only [S, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
      rw [Height.mulHeight₁_div_eq_mulHeight]
      refine le_trans ?_ hmul
      have := Height.mulHeight_comp_le (K := K) (![j, i] : Fin 2 → ι) v
      have e : (![v j, v i] : Fin 2 → K) = v ∘ ![j, i] := by
        funext l
        fin_cases l <;> rfl
      rw [e]
      exact this
    refine ⟨(i, fun j => ⟨v j / v i, hj j⟩), ?_⟩
    simp only [g]
    rw [Projectivization.mk_eq_mk_iff]
    refine ⟨(Units.mk0 (v i) hi)⁻¹, ?_⟩
    ext j
    by_cases h : j = i
    · subst h
      simp [Units.smul_def, hi]
    · simp [Units.smul_def, Function.update_of_ne h, div_eq_inv_mul]

end KLOS.MordellWeil.Height.W1d

end
