module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.AutForm.OrthDefs
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.AutForm.OrthPlus
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.AutForm.OrthCosets
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.AutForm.OrthImage
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.AutForm.OrthAssembly
public import CFSG.LocalAnalysis.ComponentClassification.CatalogueBOrthogonalPointDataCoordinateRegular

/-!
# `PΩ⁺_{2n}(q)`, `n ≥ 5`: aut-form (node `lf-autform`)

`q` odd: `O = Ω · {1, s_t, h, s_t h}` (`s_t` = swap of the last hyperbolic pair, `h` diagonal);
`q` even: `O = Ω ∪ Ω s_t` (reflections generate, all reflections are `Ω`-congruent).
The similitude multiplier is realised by the diagonal `d_μ = diag(μ on x-coordinates, 1)`.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.AutForm

open Matrix CFSG.ComponentClassification.CatalogueBOrthogonalSemilinear
open CFSG.ComponentClassification.CatalogueBOrthogonalPointData
open CFSG.ClassicalGroups.Orthogonal

/-- `PΩ⁺_{2n}(q)`, `n ≥ 5` (`n = 4` is `D4`, see `D4.lean`). -/
theorem af_pOmegaPlus_std_form (n : ℕ) (hn : 5 ≤ n) (K : Type) [Field K] [Finite K]
    (α : MulAut (matrixProjectiveDerived (coordinateQuadPlus n K))) :
    ∃ γ ∈ pOmegaPlusStd n ⟨n - 1, by omega⟩ K,
      ∃ g : matrixProjectiveDerived (coordinateQuadPlus n K), α = MulAut.conj g * γ := by
  classical
  revert α
  set Q := coordinateQuadPlus n K with hQdef
  intro α
  obtain ⟨hreg, -⟩ := regular_coordinateQuadPlus n K (by omega)
  have hσQ : ∀ (σ : K ≃+* K) (v : Fin (2 * n) → K), Q (fun i => σ (v i)) = σ (Q v) := by
    intro σ v
    rw [hQdef, plusQuad_apply, plusQuad_apply]
    simp [map_sum, map_mul]
  have himg := af_plus_image_top n hn K
  obtain ⟨g, hg⟩ : ∃ g : similarityPairs Q, matrixProjectiveConjugationHom Q g = α := by
    have : α ∈ matrixProjectiveImage Q := by rw [himg]; trivial
    exact this
  obtain ⟨μ, hμ⟩ := af_linear_part Q hσQ g
  set A := g.val.left with hAdef
  set σ := g.val.right with hσdef
  have hμne : (μ : K) ≠ 0 := μ.ne_zero
  -- the diagonal similitude `d_μ`
  set dfun : Fin (2 * n) → K := fun a =>
    Sum.elim (fun _ => (μ : K)) (fun _ => (1 : K)) ((plusIndexEquiv n).symm a) with hdfun
  have hdne : ∀ a, dfun a ≠ 0 := by
    intro a
    simp only [hdfun]
    rcases h : (plusIndexEquiv n).symm a with i | i <;> simp [hμne]
  have hdE : ∀ i, dfun (pE n i) = μ := by intro i; simp [hdfun, pE]
  have hdF : ∀ i, dfun (pF n i) = 1 := by intro i; simp [hdfun, pF]
  set D : GL (Fin (2 * n)) K := GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal dfun)
    (by rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun a _ => hdne a) with hDdef
  have hDval : D.val = Matrix.diagonal dfun := rfl
  have hD : ∀ w, Q (D.val *ᵥ w) = μ * Q w := by
    intro w
    rw [hDval, hQdef, plusQuad_apply, plusQuad_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.mulVec_diagonal, hdE, hdF]
    ring
  have hDinv : ∀ u, Q (D⁻¹.val *ᵥ u) = (μ : K)⁻¹ * Q u := by
    intro u
    have h := hD (D⁻¹.val *ᵥ u)
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec] at h
    rw [h]; field_simp
  set A' : GL (Fin (2 * n)) K := D⁻¹ * A with hA'def
  have hA' : A' ∈ matrixIsometries Q := by
    rw [mem_matrixIsometries_iff]
    intro v
    rw [matrixLinearEquiv_apply, hA'def, Units.val_mul, ← Matrix.mulVec_mulVec, hDinv, hμ]
    field_simp
  -- coset representatives
  let il : Fin n := ⟨n - 1, by omega⟩
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have htQ : Q (pVecE n K il + (1 : K) • pVecF n K il) = 1 := plusQuad_vec_add_smul il 1
  have hcos : ∃ r : (Fin (2 * n) → K) ≃ₗ[K] (Fin (2 * n) → K),
      ((∀ j i, i ≠ j → r (Pi.single j 1) i = 0) ∨
        (∀ j i, i ≠ Equiv.swap (pE n il) (pF n il) j → r (Pi.single j 1) i = 0)) ∧
      matrixLinearIso A' * r⁻¹ ∈ elementaryGroup Q := by
    by_cases h2 : (2 : K) = 0
    · haveI : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
      have h6 : 6 ≤ Module.finrank K (Fin (2 * n) → K) := by simp; omega
      obtain ⟨r, hr, hmemE⟩ := af_orth_cosets_charTwo (Q := Q) hreg h6
        (plusPair_orth n K (i := i0) (j := i1) (by simp [i0, i1, Fin.ext_iff]))
        htQ ⟨matrixLinearIso A', hA'⟩
      refine ⟨r, ?_, hmemE⟩
      rcases hr with rfl | rfl
      · left; intro j i hij; simp [Pi.single_apply, hij]
      · right; intro j i hij; exact plusS_entry il j i hij
    · haveI : Invertible (2 : K) := invertibleOfNonzero h2
      have h01 : (plusPair n K i0).Orth (plusPair n K i1) :=
        plusPair_orth n K (by simp [i0, i1, Fin.ext_iff])
      have h02 : (plusPair n K i0).Orth (plusPair n K i2) :=
        plusPair_orth n K (by simp [i0, i2, Fin.ext_iff])
      have h12 : (plusPair n K i1).Orth (plusPair n K i2) :=
        plusPair_orth n K (by simp [i1, i2, Fin.ext_iff])
      obtain ⟨ν, hν⟩ := FiniteField.exists_nonsquare (af_ringChar_ne_two h2)
      have hν0 : ν ≠ 0 := fun h => hν (by rw [h]; exact ⟨0, by simp⟩)
      obtain ⟨r, hr, hmemE⟩ := af_orth_cosets_refl (Q := Q) hreg h01 h02 h12 hν htQ
        ⟨matrixLinearIso A', hA'⟩
      refine ⟨r, ?_, hmemE⟩
      rcases hr with rfl | rfl | rfl | rfl
      · left; intro j i hij; simp [Pi.single_apply, hij]
      · right; intro j i hij; exact plusS_entry il j i hij
      · left; intro j i hij; exact plusH_diag hν0 i0 j i hij
      · right
        intro j i hij
        obtain ⟨c, hc⟩ := plusH_single (K := K) hν0 i0 j
        change (reflect Q (pVecE n K il + (1 : K) • pVecF n K il))
          ((reflect Q (pVecE n K i0 + (1 : K) • pVecF n K i0) *
            reflect Q (pVecE n K i0 + ν • pVecF n K i0)) (Pi.single j 1)) i = 0
        rw [hc, map_smul]
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [plusS_entry il j i hij, mul_zero]
  obtain ⟨r, hr, hmemE⟩ := hcos
  have hrO : r ∈ TauCeti.QuadraticMap.orthogonalGroup Q := by
    have h1 : (matrixLinearIso A') * r⁻¹ ∈ TauCeti.QuadraticMap.orthogonalGroup Q :=
      elementaryGroup_le_orthogonalGroup Q hmemE
    have h2' : (matrixLinearIso A')⁻¹ ∈ TauCeti.QuadraticMap.orthogonalGroup Q :=
      inv_mem hA'
    have := mul_mem h2' h1
    have e : (matrixLinearIso A')⁻¹ * (matrixLinearIso A' * r⁻¹) = r⁻¹ := by group
    rw [e] at this
    simpa using inv_mem this
  set R : GL (Fin (2 * n)) K := matrixLinearIso.symm r with hRdef
  have hRr : matrixLinearIso R = r := by simp [hRdef]
  have hR : R ∈ matrixIsometries Q := by
    change matrixLinearIso R ∈ TauCeti.QuadraticMap.orthogonalGroup Q
    rw [hRr]; exact hrO
  have hentry : ∀ i j, R.val i j = r (Pi.single j 1) i := by
    intro i j
    rw [← hRr]
    change R.val i j = (R.val *ᵥ Pi.single j 1) i
    simp [Matrix.mulVec_single_one]
  set x : GL (Fin (2 * n)) K := A' * R⁻¹ with hxdef
  have hx : x ∈ matrixDerived Q := by
    rw [af_mem_matrixDerived_iff, commutator_coordinateQuadPlus n K (by omega)]
    have : matrixLinearIso x = matrixLinearIso A' * r⁻¹ := by
      rw [hxdef, map_mul, map_inv, hRr]
    rw [this]
    exact hmemE
  have hx' := af_derived_conj Q μ hD hx
  set x' : GL (Fin (2 * n)) K := D * x * D⁻¹ with hx'def
  set R' : GL (Fin (2 * n)) K := D * R with hR'def
  have hAeq : A = x' * R' := by
    rw [hx'def, hR'def, hxdef, hA'def]
    group
  have hR'mult : ∀ w, Q (R'.val *ᵥ w) = μ * Q w := by
    intro w
    rw [hR'def, Units.val_mul, ← Matrix.mulVec_mulVec, hD]
    have := (mem_matrixIsometries_iff Q R).1 hR w
    rw [matrixLinearEquiv_apply] at this
    rw [this]
  have hs : (SemidirectProduct.inl R' * SemidirectProduct.inr σ :
      coordinateSemilinearGroup (2 * n) K) ∈ similarityPairs Q :=
    af_std_mem_sim' Q hσQ μ hR'mult σ
  have hgv : g.val = SemidirectProduct.inl (GeneralLinearGroup.scalar (Fin (2 * n)) (1 : Kˣ) *
      x' * R') * SemidirectProduct.inr σ := by
    have e1 : (GeneralLinearGroup.scalar (Fin (2 * n)) (1 : Kˣ) : GL (Fin (2 * n)) K) = 1 :=
      map_one _
    rw [e1, one_mul, ← hAeq]
    exact (SemidirectProduct.inl_left_mul_inr_right g.val).symm
  refine ⟨matrixProjectiveConjugationHom Q ⟨_, hs⟩, ⟨⟨_, hs⟩, ?_, rfl⟩,
    matrixProjectiveProjection Q ⟨x', hx'⟩, ?_⟩
  · have hleft : ((SemidirectProduct.inl R' * SemidirectProduct.inr σ :
        coordinateSemilinearGroup (2 * n) K).left) = R' := by simp
    have hent : ∀ a b : Fin n ⊕ Fin n,
        R'.val (plusIndexEquiv n a) (plusIndexEquiv n b) ≠ 0 →
        r (Pi.single (plusIndexEquiv n b) 1) (plusIndexEquiv n a) ≠ 0 := by
      intro a b hab h0
      apply hab
      rw [hR'def, Units.val_mul, hDval, Matrix.diagonal_mul, hentry, h0, mul_zero]
    rcases hr with hdiag | hswap
    · refine ⟨1, Or.inl rfl, fun a b hab => ?_⟩
      have hab' := hent a b (by simpa [hleft] using hab)
      have hne : plusIndexEquiv n a = plusIndexEquiv n b := by
        by_contra hne
        exact hab' (hdiag _ _ hne)
      have hab2 : a = b := (plusIndexEquiv n).injective hne
      subst hab2
      exact Or.inl ⟨trivial, rfl⟩
    · refine ⟨Equiv.swap (Sum.inl il) (Sum.inr il), Or.inr rfl, fun a b hab => ?_⟩
      have hab' := hent a b (by simpa [hleft] using hab)
      have hne : plusIndexEquiv n a = Equiv.swap (pE n il) (pF n il) (plusIndexEquiv n b) := by
        by_contra hne
        exact hab' (hswap _ _ hne)
      have hsw : Equiv.swap (pE n il) (pF n il) (plusIndexEquiv n b) =
          plusIndexEquiv n (Equiv.swap (Sum.inl il) (Sum.inr il) b) := by
        by_cases hb1 : b = Sum.inl il
        · subst hb1
          rw [Equiv.swap_apply_left]
          exact Equiv.swap_apply_left (pE n il) (pF n il)
        by_cases hb2 : b = Sum.inr il
        · subst hb2
          rw [Equiv.swap_apply_right]
          exact Equiv.swap_apply_right (pE n il) (pF n il)
        · rw [Equiv.swap_apply_of_ne_of_ne hb1 hb2, Equiv.swap_apply_of_ne_of_ne]
          · intro h; exact hb1 ((plusIndexEquiv n).injective h)
          · intro h; exact hb2 ((plusIndexEquiv n).injective h)
      rw [hsw] at hne
      have hab2 : a = Equiv.swap (Sum.inl il) (Sum.inr il) b := (plusIndexEquiv n).injective hne
      refine Or.inl ⟨trivial, ?_⟩
      rw [hab2, Equiv.swap_apply_self]
  · rw [← hg, af_assemble Q g ⟨x', hx'⟩ 1 R' σ hgv hs]

end NikolovSegal.Quasisimple.LargeField.AutForm
