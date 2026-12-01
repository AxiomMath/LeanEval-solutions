module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2a.Reduce

/-!
# O2a: the centre of the commutant of a semisimple group is reduced

Blueprint node: O2a of `BLUEPRINT-MSForms.md` §3 (the centre `Z = commCenter H` is a commutative
reduced algebra, hence a product of finite fields `∏ F_i`).

For a subgroup `H` of `GL ι K` acting semisimply on `ι → K`, the centre `Z(C(H))` of the commutant
`C(H)` has no nonzero nilpotents: a square-zero central element has kernel an `H`-invariant subspace
with an `H`-invariant complement, and the projection onto the complement lies in `C(H)` so commutes
with it, forcing it to vanish (`commCenter_sq_zero`).  Hence `commCenter_isRedComm`.

## References

* Semisimple modules and Schur's lemma (e.g. Lang, *Algebra*, XVII).
* N. Nikolov, D. Segal, *On finitely generated profinite groups, I*, Ann. of Math. 165 (2007).
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]

/-- A central element `X` of the commutant of a semisimple group with `X * X = 0` is zero. -/
theorem commCenter_sq_zero {H : Subgroup (GL ι K)} (hH : IsSemisimpleRep H)
    {X : Matrix ι ι K} (hX : X ∈ commCenter H) (hsq : X * X = 0) : X = 0 := by
  set W : Submodule K (ι → K) := LinearMap.ker (Matrix.mulVecLin X) with hW
  have hWinv : IsInvSub H W := by
    intro g hg v hv
    have hv' : X *ᵥ v = 0 := hv
    show X *ᵥ ((g : Matrix ι ι K) *ᵥ v) = 0
    rw [Matrix.mulVec_mulVec, hX.1 g hg, ← Matrix.mulVec_mulVec, hv', Matrix.mulVec_zero]
  obtain ⟨W', hW'inv, hcompl⟩ := hH W hWinv
  let P : (ι → K) →ₗ[K] (ι → K) := W'.subtype ∘ₗ Submodule.linearProjOfIsCompl W' W hcompl.symm
  have hdec : ∀ v : ι → K, ∃ a ∈ W', ∃ b ∈ W, v = a + b := by
    intro v
    have : v ∈ W' ⊔ W := by rw [hcompl.symm.sup_eq_top]; trivial
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 this
    exact ⟨a, ha, b, hb, hab.symm⟩
  have hP : ∀ a ∈ W', ∀ b ∈ W, P (a + b) = a := by
    intro a ha b hb
    simp only [P, LinearMap.comp_apply, map_add]
    have h1 : Submodule.linearProjOfIsCompl W' W hcompl.symm a = ⟨a, ha⟩ :=
      Submodule.linearProjOfIsCompl_apply_left hcompl.symm ⟨a, ha⟩
    have h2 : Submodule.linearProjOfIsCompl W' W hcompl.symm b = 0 :=
      Submodule.linearProjOfIsCompl_apply_right hcompl.symm ⟨b, hb⟩
    simp only [Submodule.coe_subtype, h1, h2]; simp
  have hPW' : ∀ v, P v ∈ W' := fun v => (Submodule.linearProjOfIsCompl W' W hcompl.symm v).2
  set M : Matrix ι ι K := LinearMap.toMatrix' P with hM
  have hMv : ∀ v, M *ᵥ v = P v := fun v => by simp [hM, LinearMap.toMatrix'_mulVec]
  have hMc : M ∈ commutant H := by
    intro g hg
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, hMv]
    obtain ⟨a, ha, b, hb, rfl⟩ := hdec v
    have hga : (g : Matrix ι ι K) *ᵥ a ∈ W' := hW'inv g hg a ha
    have hgb : (g : Matrix ι ι K) *ᵥ b ∈ W := hWinv g hg b hb
    rw [hP a ha b hb, Matrix.mulVec_add, hP _ hga _ hgb]
  have hcomm : X * M = M * X := hX.2 M hMc
  have hXv : ∀ v, X *ᵥ v = 0 := by
    intro v
    obtain ⟨a, ha, b, hb, rfl⟩ := hdec v
    have hb' : X *ᵥ b = 0 := hb
    have h1 : X *ᵥ (a + b) = X *ᵥ a := by rw [Matrix.mulVec_add, hb', add_zero]
    have h2 : P (X *ᵥ (a + b)) = X *ᵥ (a + b) := by
      calc P (X *ᵥ (a + b)) = (M * X) *ᵥ (a + b) := by rw [← Matrix.mulVec_mulVec, hMv]
        _ = X *ᵥ (M *ᵥ (a + b)) := by rw [← hcomm, Matrix.mulVec_mulVec]
        _ = X *ᵥ (a + b) := by rw [hMv, hP a ha b hb, h1]
    have hmemW' : X *ᵥ (a + b) ∈ W' := by rw [← h2]; exact hPW' _
    have hmemW : X *ᵥ (a + b) ∈ W := by
      show X *ᵥ (X *ᵥ (a + b)) = 0
      rw [Matrix.mulVec_mulVec, hsq, Matrix.zero_mulVec]
    have := hcompl.disjoint.le_bot ⟨hmemW, hmemW'⟩
    simpa using this
  ext i j
  have := congrFun (hXv (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one] using this

/-- The centre of the commutant of a semisimple group is commutative and reduced. -/
theorem commCenter_isRedComm {H : Subgroup (GL ι K)} (hH : IsSemisimpleRep H) :
    IsRedComm (commCenter H) := by
  refine ⟨fun X hX Y hY => hX.2 Y hY.1, ?_⟩
  intro X hX k
  induction k using Nat.strong_induction_on generalizing X with
  | _ k ih =>
    intro hk
    rcases Nat.lt_or_ge k 2 with h | h
    · interval_cases k
      · -- X^0 = 1 = 0 forces trivial matrix ring
        have h10 : (1 : Matrix ι ι K) = 0 := by simpa using hk
        haveI := subsingleton_of_zero_eq_one h10.symm
        exact Subsingleton.elim _ _
      · simpa using hk
    · have hY : X ^ (k - 1) ∈ commCenter H := Subalgebra.pow_mem _ hX _
      have h0 : X ^ (k - 1) = 0 := commCenter_sq_zero hH hY (by
        rw [← pow_add, show k - 1 + (k - 1) = k + (k - 2) by omega, pow_add, hk, zero_mul])
      exact ih (k - 1) (by omega) X hX h0

end NikolovSegal.MS.Forms
