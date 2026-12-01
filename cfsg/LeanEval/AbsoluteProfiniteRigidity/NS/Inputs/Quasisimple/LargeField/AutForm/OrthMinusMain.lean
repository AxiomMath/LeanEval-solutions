module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.AutForm.OrthDefs
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.AutForm.OrthMinus
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.AutForm.OrthMinusD
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.AutForm.OrthNorm
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.AutForm.OrthNormIso
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.AutForm.OrthMinusT
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.AutForm.OrthCosets
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.AutForm.OrthImage
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.AutForm.OrthAssembly
public import CFSG.LocalAnalysis.ComponentClassification.CatalogueBOrthogonalPointDataCoordinateRegular

/-!
# `PΩ⁻_{2n}(q)`, `n ≥ 4`: aut-form (node `lf-autform`)

Same scheme as `OrthPlusMain`; the multiplier is realised by `minusD` (norm form on the tail plane),
and the coset representatives are `1, s_t, h, s_t h` with `t = e_{T0}`.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.AutForm

open Matrix CFSG.ComponentClassification.CatalogueBOrthogonalSemilinear
open CFSG.ComponentClassification.CatalogueBOrthogonalPointData
open CFSG.ClassicalGroups.Orthogonal

theorem af_minus_hyp_iff {n : ℕ} (hn1 : 1 ≤ n) (x : Fin (n - 1) ⊕ Fin (n - 1) ⊕ Fin 2) :
    ¬ minusHyp n x ↔ (minusIndexEquiv n hn1 x = mT0 n hn1 ∨ minusIndexEquiv n hn1 x = mT1 n hn1) := by
  rcases x with i | i | k
  · simp [minusHyp, mT0, mT1]
  · simp [minusHyp, mT0, mT1]
  · fin_cases k <;> simp [minusHyp, mT0, mT1]

/-- Support pattern of a block monomial matrix with trivial permutation: diagonal on the
hyperbolic indices, arbitrary on the two tail indices. -/
@[expose] def AfMinusP {n : ℕ} {K : Type} [Field K] (hn1 : 1 ≤ n)
    (M : Matrix (Fin (2 * n)) (Fin (2 * n)) K) : Prop :=
  ∀ i j, M i j ≠ 0 → i = j ∨ ((i = mT0 n hn1 ∨ i = mT1 n hn1) ∧ (j = mT0 n hn1 ∨ j = mT1 n hn1))

theorem af_minusP_mul {n : ℕ} {K : Type} [Field K] (hn1 : 1 ≤ n)
    {M N : Matrix (Fin (2 * n)) (Fin (2 * n)) K} (hM : AfMinusP hn1 M) (hN : AfMinusP hn1 N) :
    AfMinusP hn1 (M * N) := by
  intro i j h
  rw [Matrix.mul_apply] at h
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 := hM i k (left_ne_zero_of_mul hk)
  have h2 := hN k j (right_ne_zero_of_mul hk)
  rcases h1 with h1 | ⟨hi, hk'⟩
  · subst h1
    exact h2
  · rcases h2 with h2 | ⟨hk2, hj⟩
    · subst h2
      exact Or.inr ⟨hi, hk'⟩
    · exact Or.inr ⟨hi, hj⟩

theorem af_minusP_of_cols {n : ℕ} {K : Type} [Field K] (hn1 : 1 ≤ n)
    {M : GL (Fin (2 * n)) K}
    (h : ∀ j i, (M.val *ᵥ Pi.single j 1) i ≠ 0 → i = j ∨
      ((i = mT0 n hn1 ∨ i = mT1 n hn1) ∧ (j = mT0 n hn1 ∨ j = mT1 n hn1))) :
    AfMinusP hn1 M.val := by
  intro i j hij
  apply h j i
  simpa [Matrix.mulVec_single_one] using hij

/-- `PΩ⁻_{2n}(q)`, `n ≥ 4`; `x² + bxy + cy²` irreducible over `K`. -/
theorem af_pOmegaMinus_std_form (n : ℕ) (hn1 : 1 ≤ n) (hn : 4 ≤ n) (K : Type) [Field K] [Finite K]
    (b c : K) (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0)
    (α : MulAut (matrixProjectiveDerived (coordinateQuadMinus n K hn1 b c))) :
    ∃ γ ∈ pOmegaMinusStd n hn1 K b c,
      ∃ g : matrixProjectiveDerived (coordinateQuadMinus n K hn1 b c),
        α = MulAut.conj g * γ := by
  classical
  revert α
  set Q := coordinateQuadMinus n K hn1 b c with hQdef
  intro α
  obtain ⟨hreg, -⟩ := regular_coordinateQuadMinus (n := n) (K := K) (b := b) (c := c) hn hirr
  have himg := af_minus_image_top n hn1 hn K b c hirr
  obtain ⟨g, hg⟩ : ∃ g : similarityPairs Q, matrixProjectiveConjugationHom Q g = α := by
    have : α ∈ matrixProjectiveImage Q := by rw [himg]; trivial
    exact this
  obtain ⟨μ, hμ0⟩ := g.2
  set A := g.val.left with hAdef
  set σ := g.val.right with hσdef
  have hμ : ∀ v : Fin (2 * n) → K, Q (A.val *ᵥ (fun i => σ (v i))) = μ * σ (Q v) := by
    intro v
    have := hμ0 v
    rwa [coordinateSemilinearMap_apply] at this
  have hμne : (μ : K) ≠ 0 := μ.ne_zero
  -- the tail map `T` intertwining the twist by `σ`
  have hirr' : ∀ s : K, s ^ 2 + σ b * s + σ c ≠ 0 := by
    intro s h
    apply hirr (σ.symm s)
    apply σ.injective
    simp only [map_add, map_mul, map_pow, map_zero, RingEquiv.apply_symm_apply]
    exact h
  obtain ⟨rT, iT, hri⟩ := af_binary_form_equiv b c (σ b) (σ c) hirr hirr'
  have hi : iT ≠ 0 := by
    intro h0
    rw [h0] at hri
    have := hri (-rT) 1
    apply hirr' (-rT)
    linear_combination -this
  set T : GL (Fin (2 * n)) K := minusT hn1 rT iT hi with hTdef
  have hTσ : ∀ v : Fin (2 * n) → K, Q (T.val *ᵥ (fun a => σ (v a))) = σ (Q v) := by
    intro v
    rw [hTdef, minusT_mulVec, hQdef, minusTl_quad, minusQuad_apply]
    simp only [map_add, map_mul, map_pow, map_sum]
    have := hri (σ (v (mT0 n hn1))) (σ (v (mT1 n hn1)))
    linear_combination this
  set A1 : GL (Fin (2 * n)) K := A * T⁻¹ with hA1def
  have hμ1 : ∀ w : Fin (2 * n) → K, Q (A1.val *ᵥ w) = μ * Q w := by
    intro w
    set w' : Fin (2 * n) → K := T⁻¹.val *ᵥ w with hw'
    set v : Fin (2 * n) → K := fun a => σ.symm (w' a) with hv
    have hvσ : (fun a => σ (v a)) = w' := by funext a; simp [hv]
    have h1 := hμ v
    rw [hvσ] at h1
    have h2 := hTσ v
    rw [hvσ] at h2
    have h3 : T.val *ᵥ w' = w := by
      rw [hw', Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.one_mulVec]
    rw [h3] at h2
    rw [hA1def, Units.val_mul, ← Matrix.mulVec_mulVec]
    change Q (A.val *ᵥ w') = _
    rw [h1, h2]
  -- the diagonal-type similitude `D`
  obtain ⟨u, v, huv⟩ := af_binary_norm_surj b c hirr μ
  set D : GL (Fin (2 * n)) K := minusD hn1 b c (μ : K) u v hμne huv with hDdef
  have hD : ∀ w, Q (D.val *ᵥ w) = μ * Q w := by
    intro w
    rw [hDdef, minusD_mulVec]
    exact minusDl_quad hn1 b c (μ : K) u v huv w
  have hDinv : ∀ w, Q (D⁻¹.val *ᵥ w) = (μ : K)⁻¹ * Q w := by
    intro w
    have h := hD (D⁻¹.val *ᵥ w)
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec] at h
    rw [h]; field_simp
  set A' : GL (Fin (2 * n)) K := D⁻¹ * A1 with hA'def
  have hA' : A' ∈ matrixIsometries Q := by
    rw [mem_matrixIsometries_iff]
    intro w
    rw [matrixLinearEquiv_apply, hA'def, Units.val_mul, ← Matrix.mulVec_mulVec, hDinv, hμ1]
    field_simp
  -- coset representatives
  have h4 : 2 < n - 1 := by omega
  let i0 : Fin (n - 1) := ⟨0, by omega⟩
  let i1 : Fin (n - 1) := ⟨1, by omega⟩
  let i2 : Fin (n - 1) := ⟨2, by omega⟩
  have htQ : Q (mVecT hn1 K) = 1 := minusQuad_mVecT hn1 K b c
  have hcos : ∃ r : (Fin (2 * n) → K) ≃ₗ[K] (Fin (2 * n) → K),
      (∀ j i, (r (Pi.single j 1) i ≠ 0) → i = j ∨
        ((i = mT0 n hn1 ∨ i = mT1 n hn1) ∧ (j = mT0 n hn1 ∨ j = mT1 n hn1))) ∧
      matrixLinearIso A' * r⁻¹ ∈ elementaryGroup Q := by
    have hsS : ∀ j i, (reflect Q (mVecT hn1 K)) (Pi.single j 1) i ≠ 0 → i = j ∨
        ((i = mT0 n hn1 ∨ i = mT1 n hn1) ∧ (j = mT0 n hn1 ∨ j = mT1 n hn1)) := by
      intro j i h
      rcases minusS_support hn1 K b c j i h with h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨Or.inl h1, h2⟩
    by_cases h2 : (2 : K) = 0
    · haveI : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
      have h6 : 6 ≤ Module.finrank K (Fin (2 * n) → K) := by simp; omega
      obtain ⟨r, hr, hmemE⟩ := af_orth_cosets_charTwo (Q := Q) hreg h6
        (minusPair_orth hn1 K b c (i := i0) (j := i1) (by simp [i0, i1, Fin.ext_iff]))
        htQ ⟨matrixLinearIso A', hA'⟩
      refine ⟨r, ?_, hmemE⟩
      rcases hr with rfl | rfl
      · intro j i h; left; by_contra hne; apply h; simp [Pi.single_apply, hne]
      · exact hsS
    · haveI : Invertible (2 : K) := invertibleOfNonzero h2
      have h01 : (minusPair hn1 K b c i0).Orth (minusPair hn1 K b c i1) :=
        minusPair_orth hn1 K b c (by simp [i0, i1, Fin.ext_iff])
      have h02 : (minusPair hn1 K b c i0).Orth (minusPair hn1 K b c i2) :=
        minusPair_orth hn1 K b c (by simp [i0, i2, Fin.ext_iff])
      have h12 : (minusPair hn1 K b c i1).Orth (minusPair hn1 K b c i2) :=
        minusPair_orth hn1 K b c (by simp [i1, i2, Fin.ext_iff])
      obtain ⟨ν, hν⟩ := FiniteField.exists_nonsquare (af_ringChar_ne_two h2)
      have hν0 : ν ≠ 0 := fun h => hν (by rw [h]; exact ⟨0, by simp⟩)
      obtain ⟨r, hr, hmemE⟩ := af_orth_cosets_refl (Q := Q) hreg h01 h02 h12 hν htQ
        ⟨matrixLinearIso A', hA'⟩
      refine ⟨r, ?_, hmemE⟩
      have hh : ∀ j i, (reflect Q (mVecE hn1 K i0 + (1 : K) • mVecF hn1 K i0) *
          reflect Q (mVecE hn1 K i0 + ν • mVecF hn1 K i0)) (Pi.single j 1) i ≠ 0 → i = j := by
        intro j i h
        obtain ⟨cc, hc⟩ := minusH_single hn1 K b c hν0 i0 j
        rw [hc] at h
        by_contra hne
        apply h
        simp [Pi.single_apply, hne]
      rcases hr with rfl | rfl | rfl | rfl
      · intro j i h; left; by_contra hne; apply h; simp [Pi.single_apply, hne]
      · exact hsS
      · intro j i h; exact Or.inl (hh j i h)
      · intro j i h
        obtain ⟨cc, hc⟩ := minusH_single hn1 K b c hν0 i0 j
        change (reflect Q (mVecT hn1 K))
          ((reflect Q (mVecE hn1 K i0 + (1 : K) • mVecF hn1 K i0) *
            reflect Q (mVecE hn1 K i0 + ν • mVecF hn1 K i0)) (Pi.single j 1)) i ≠ 0 at h
        rw [hc, map_smul] at h
        simp only [Pi.smul_apply, smul_eq_mul] at h
        exact hsS j i (fun h0 => h (by rw [h0, mul_zero]))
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
  have hRcol : ∀ j, R.val *ᵥ Pi.single j 1 = r (Pi.single j 1) := by
    intro j
    rw [← hRr]
    exact (matrixLinearEquiv_apply R _).symm
  set x : GL (Fin (2 * n)) K := A' * R⁻¹ with hxdef
  have hx : x ∈ matrixDerived Q := by
    rw [af_mem_matrixDerived_iff, commutator_coordinateQuadMinus (n := n) (K := K) (b := b) (c := c) hn hirr]
    have : matrixLinearIso x = matrixLinearIso A' * r⁻¹ := by
      rw [hxdef, map_mul, map_inv, hRr]
    rw [this]
    exact hmemE
  have hx' := af_derived_conj Q μ hD hx
  set x' : GL (Fin (2 * n)) K := D * x * D⁻¹ with hx'def
  set R'' : GL (Fin (2 * n)) K := D * R * T with hR''def
  have hAeq : A = x' * R'' := by
    have : A = A1 * T := by rw [hA1def]; group
    rw [this, hx'def, hR''def, hxdef, hA'def]
    group
  have hR''mult : ∀ w, Q (R''.val *ᵥ w) = μ * Q (T.val *ᵥ w) := by
    intro w
    rw [hR''def, Units.val_mul, Units.val_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hD]
    have := (mem_matrixIsometries_iff Q R).1 hR (T.val *ᵥ w)
    rw [matrixLinearEquiv_apply] at this
    rw [this]
  have hs : (SemidirectProduct.inl R'' * SemidirectProduct.inr σ :
      coordinateSemilinearGroup (2 * n) K) ∈ similarityPairs Q := by
    refine ⟨μ, fun v => ?_⟩
    rw [coordinateSemilinearMap_apply]
    simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, SemidirectProduct.left_inr, SemidirectProduct.right_inr, map_one,
      MulAut.one_apply, mul_one, one_mul]
    rw [hR''mult, hTσ]
  have hgv : g.val = SemidirectProduct.inl (GeneralLinearGroup.scalar (Fin (2 * n)) (1 : Kˣ) *
      x' * R'') * SemidirectProduct.inr σ := by
    have e1 : (GeneralLinearGroup.scalar (Fin (2 * n)) (1 : Kˣ) : GL (Fin (2 * n)) K) = 1 :=
      map_one _
    rw [e1, one_mul, ← hAeq]
    exact (SemidirectProduct.inl_left_mul_inr_right g.val).symm
  refine ⟨matrixProjectiveConjugationHom Q ⟨_, hs⟩, ⟨⟨_, hs⟩, ?_, rfl⟩,
    matrixProjectiveProjection Q ⟨x', hx'⟩, ?_⟩
  · have hleft : ((SemidirectProduct.inl R'' * SemidirectProduct.inr σ :
        coordinateSemilinearGroup (2 * n) K).left) = R'' := by simp
    refine ⟨1, rfl, fun a b' hab => ?_⟩
    have hP : AfMinusP hn1 R''.val := by
      rw [hR''def, Units.val_mul, Units.val_mul]
      refine af_minusP_mul hn1 (af_minusP_mul hn1 ?_ ?_) ?_
      · refine af_minusP_of_cols hn1 (fun j i h => ?_)
        rw [hDdef, minusD_mulVec] at h
        exact minusDl_support hn1 b c (μ : K) u v j i h
      · refine af_minusP_of_cols hn1 (fun j i h => ?_)
        rw [hRcol] at h
        exact hr j i h
      · refine af_minusP_of_cols hn1 (fun j i h => ?_)
        rw [hTdef, minusT_mulVec] at h
        exact minusTl_support hn1 rT iT j i h
    have hab' : R''.val (minusIndexEquiv n hn1 a) (minusIndexEquiv n hn1 b') ≠ 0 := by
      simpa [hleft] using hab
    rcases hP _ _ hab' with heq | ⟨hia, hjb⟩
    · have hab2 : a = b' := (minusIndexEquiv n hn1).injective heq
      subst hab2
      by_cases ha : minusHyp n a
      · exact Or.inl ⟨ha, rfl⟩
      · exact Or.inr ⟨ha, ha⟩
    · exact Or.inr ⟨(af_minus_hyp_iff hn1 a).2 hia |> fun h => h, (af_minus_hyp_iff hn1 b').2 hjb⟩
  · rw [← hg, af_assemble Q g ⟨x', hx'⟩ 1 R'' σ hgv hs]

end NikolovSegal.Quasisimple.LargeField.AutForm
