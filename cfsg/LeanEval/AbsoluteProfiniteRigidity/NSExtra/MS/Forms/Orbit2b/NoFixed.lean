module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2b.CentreField

/-!
# O2b: a non-scalar field centre forces no fixed functionals

BLUEPRINT-MSForms.md §3, nodes O2b / `noFixedFunctional_of_hyp`.  If `H` acts semisimply
on `V = K^ι` and `commCenter H` is a non-scalar field, then no nonzero linear functional on `V` is
fixed by `H`.  Proof: a fixed `φ ≠ 0` has an `H`-invariant kernel with invariant complement `W'`;
the projection onto `W'` lies in the commutant, so commutes with a non-scalar `X` in the centre.
Hence `X` maps a vector `w₀ ∈ W'` with `φ w₀ = 1` into `W'`, and `X w₀ = λ w₀` for `λ = φ (X w₀)`;
then `X - λ` is a nonzero element of the field `commCenter H` killing `w₀`, a contradiction.

## Main results
* `exists_proj_commutant_noFixed`: for semisimple `H` and invariant `W`, the projection onto an
  invariant complement lies in `commutant H`.
* `no_fixed_functional`: the fixed-functional vanishing statement.

This is the char-2 input used for the quadratic compatibility `Q v = B (ρ c v) v`
(`Twisted.Q_eq_of_noFixed`).
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K] [Fintype K]

/-- For a semisimple `H` and an invariant subspace `W`, there is an invariant complement `W'` and
the projection onto `W'` along `W` is a matrix in the commutant. -/
theorem exists_proj_commutant_noFixed {H : Subgroup (GL ι K)} (hH : IsSemisimpleRep H)
    {W : Submodule K (ι → K)} (hW : IsInvSub H W) :
    ∃ (W' : Submodule K (ι → K)) (M : Matrix ι ι K), IsCompl W W' ∧ M ∈ commutant H ∧
      (∀ v, M *ᵥ v ∈ W') ∧ (∀ a ∈ W', M *ᵥ a = a) ∧ (∀ b ∈ W, M *ᵥ b = 0) := by
  obtain ⟨W', hW'inv, hcompl⟩ := hH W hW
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
  refine ⟨W', M, hcompl, ?_, fun v => by rw [hMv]; exact hPW' v, ?_, ?_⟩
  · intro g hg
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, hMv]
    obtain ⟨a, ha, b, hb, rfl⟩ := hdec v
    have hga : (g : Matrix ι ι K) *ᵥ a ∈ W' := hW'inv g hg a ha
    have hgb : (g : Matrix ι ι K) *ᵥ b ∈ W := hW g hg b hb
    rw [hP a ha b hb, Matrix.mulVec_add, hP _ hga _ hgb]
  · intro a ha
    have := hP a ha 0 (Submodule.zero_mem _)
    rwa [add_zero, ← hMv] at this
  · intro b hb
    have := hP 0 (Submodule.zero_mem _) b hb
    rwa [zero_add, ← hMv] at this

/-- **No fixed functionals.**  If `H` is semisimple and `commCenter H` is a non-scalar algebra in
which nonzero elements are invertible, then every `H`-fixed linear functional on `K^ι` is zero. -/
theorem no_fixed_functional {H : Subgroup (GL ι K)} (hH : IsSemisimpleRep H)
    (hinv : ∀ X ∈ commCenter H, X ≠ 0 → ∃ Y ∈ commCenter H, Y * X = 1)
    (hsc : ¬ IsScalarAlg (commCenter H)) (φ : (ι → K) →ₗ[K] K)
    (hφ : ∀ h ∈ H, ∀ u, φ ((h : Matrix ι ι K) *ᵥ u) = φ u) : φ = 0 := by
  by_contra hφ0
  obtain ⟨X, hX, hXs⟩ : ∃ X ∈ commCenter H, ∀ c : K, X ≠ c • 1 := by
    by_contra hcon
    push Not at hcon
    exact hsc hcon
  have hWinv : IsInvSub H (LinearMap.ker φ) := by
    intro g hg v hv
    simp only [LinearMap.mem_ker] at hv ⊢
    rw [hφ g hg, hv]
  obtain ⟨W', M, hcompl, hMc, hMW', hMa, hMb⟩ := exists_proj_commutant_noFixed hH hWinv
  obtain ⟨v, hv⟩ : ∃ v, φ v ≠ 0 := by
    by_contra h; push Not at h; exact hφ0 (LinearMap.ext h)
  -- a vector `w0 ∈ W'` with `φ w0 = 1`
  have hdec : v ∈ LinearMap.ker φ ⊔ W' := by rw [hcompl.sup_eq_top]; trivial
  obtain ⟨b, hb, a, ha, hba⟩ := Submodule.mem_sup.1 hdec
  have hφa : φ a = φ v := by
    rw [← hba, map_add, LinearMap.mem_ker.1 hb, zero_add]
  set w0 : ι → K := (φ a)⁻¹ • a with hw0
  have hw0W' : w0 ∈ W' := W'.smul_mem _ ha
  have hφw0 : φ w0 = 1 := by
    rw [hw0, map_smul, smul_eq_mul, inv_mul_cancel₀ (by rwa [hφa])]
  have hcomm : X * M = M * X := hX.2 M hMc
  have hXw0 : X *ᵥ w0 ∈ W' := by
    have : M *ᵥ (X *ᵥ w0) = X *ᵥ w0 := by
      rw [Matrix.mulVec_mulVec, ← hcomm, ← Matrix.mulVec_mulVec, hMa w0 hw0W']
    rw [← this]; exact hMW' _
  set lam := φ (X *ᵥ w0) with hlam
  have hz : X *ᵥ w0 - lam • w0 ∈ W' := W'.sub_mem hXw0 (W'.smul_mem _ hw0W')
  have hzk : X *ᵥ w0 - lam • w0 ∈ LinearMap.ker φ := by
    rw [LinearMap.mem_ker, map_sub, map_smul, hφw0, smul_eq_mul, mul_one, hlam, sub_self]
  have hz0 : X *ᵥ w0 - lam • w0 = 0 := by
    have := hcompl.disjoint.le_bot ⟨hzk, hz⟩
    simpa using this
  have hYw0 : (X - lam • 1) *ᵥ w0 = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hz0]
  by_cases hY0 : X - lam • 1 = 0
  · exact hXs lam (sub_eq_zero.1 hY0)
  · obtain ⟨Y', _, hY'⟩ := hinv (X - lam • 1)
      ((commCenter H).sub_mem hX ((commCenter H).smul_mem (Subalgebra.one_mem _) lam)) hY0
    have : w0 = 0 := by
      calc w0 = (Y' * (X - lam • 1)) *ᵥ w0 := by rw [hY', Matrix.one_mulVec]
        _ = 0 := by rw [← Matrix.mulVec_mulVec, hYw0, Matrix.mulVec_zero]
    rw [this, map_zero] at hφw0
    exact zero_ne_one hφw0

end NikolovSegal.MS.Forms
