module

public import Mathlib
public import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Away

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Linear changes of variables and the standard charts of `Proj K[X₀,…,Xₙ]`

For a basis `b` of `Kⁿ⁺¹` (identified with the space of linear forms), the graded substitution
`X_j ↦ ℓ_{b j}` identifies the degree-zero homogeneous localization `K[X]_{(ℓ_{b i})}` with the
polynomial ring in the affine coordinates `ℓ_{b j} / ℓ_{b i}`, `j ≠ i` (`chartBasisEquiv`).
This is built from `Stacks.AlgebraicGeometry.ProjPolyChart.chartEquiv` (the case `b = e`).
-/

@[expose] public section

namespace ChowlaDraft

open MvPolynomial HomogeneousLocalization Stacks.AlgebraicGeometry.ProjPolyChart

attribute [local instance] MvPolynomial.gradedAlgebra

namespace ChartIso

variable {K : Type*} [Field K] {n : ℕ}

/-- The linear form `ℓ_v = ∑ v_j X_j`. -/
noncomputable def linForm (v : Fin (n + 1) → K) : MvPolynomial (Fin (n + 1)) K :=
  ∑ j, C (v j) * X j

lemma linForm_eq (v : Fin (n + 1) → K) :
    linForm v = Fintype.linearCombination K (X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K) v := by
  simp [linForm, Fintype.linearCombination_apply, smul_eq_C_mul]

lemma linForm_mem (v : Fin (n + 1) → K) : linForm v ∈ polyGrading K n 1 := by
  rw [linForm]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [polyGrading, MvPolynomial.mem_homogeneousSubmodule]
  simpa using MvPolynomial.isHomogeneous_C_mul_X (v j) j

lemma linForm_single (j : Fin (n + 1)) : linForm (Pi.single j (1 : K)) = X j := by
  simp [linForm, Pi.single_apply]

/-- The substitution `X_j ↦ ℓ_{L e_j}`. -/
noncomputable def linSubst (L : (Fin (n + 1) → K) →ₗ[K] (Fin (n + 1) → K)) :
    MvPolynomial (Fin (n + 1)) K →ₐ[K] MvPolynomial (Fin (n + 1)) K :=
  aeval fun j => linForm (L (Pi.single j 1))

lemma linSubst_linForm (L : (Fin (n + 1) → K) →ₗ[K] (Fin (n + 1) → K)) (v : Fin (n + 1) → K) :
    linSubst L (linForm v) = linForm (L v) := by
  have hv : v = ∑ j, v j • (Pi.single j (1 : K) : Fin (n + 1) → K) := by
    ext i; simp [Pi.single_apply]
  have h1 : linSubst L (linForm v) = ∑ j, v j • linForm (L (Pi.single j 1)) := by
    rw [linForm, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [linSubst, smul_eq_C_mul]
  rw [h1]
  simp only [linForm_eq]
  have h2 : ∑ j, v j • Fintype.linearCombination K
        (X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K) (L (Pi.single j 1)) =
      Fintype.linearCombination K (X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K)
        (L (∑ j, v j • (Pi.single j (1 : K) : Fin (n + 1) → K))) := by
    simp [map_sum, map_smul]
  rw [h2, ← hv]

lemma linSubst_X (L : (Fin (n + 1) → K) →ₗ[K] (Fin (n + 1) → K)) (j : Fin (n + 1)) :
    linSubst L (X j) = linForm (L (Pi.single j 1)) := by
  rw [← linForm_single, linSubst_linForm]

lemma linSubst_comp (L L' : (Fin (n + 1) → K) →ₗ[K] (Fin (n + 1) → K)) :
    (linSubst L).comp (linSubst L') = linSubst (L ∘ₗ L') := by
  refine MvPolynomial.algHom_ext fun j => ?_
  simp [linSubst_X, linSubst_linForm]

lemma linSubst_id : linSubst (LinearMap.id : (Fin (n + 1) → K) →ₗ[K] (Fin (n + 1) → K)) =
    AlgHom.id K _ := by
  refine MvPolynomial.algHom_ext fun j => ?_
  simp [linSubst_X, linForm_single]

lemma linSubst_mem (L : (Fin (n + 1) → K) →ₗ[K] (Fin (n + 1) → K)) {d : ℕ}
    {p : MvPolynomial (Fin (n + 1)) K} (hp : p ∈ polyGrading K n d) :
    linSubst L p ∈ polyGrading K n d := by
  rw [polyGrading, MvPolynomial.mem_homogeneousSubmodule] at hp ⊢
  have := hp.aeval (fun j => linForm (L (Pi.single j 1))) fun j => by
    have := linForm_mem (K := K) (L (Pi.single j 1))
    rwa [polyGrading, MvPolynomial.mem_homogeneousSubmodule] at this
  simpa [linSubst] using this

/-- The substitution `linSubst L` as a graded ring homomorphism. -/
noncomputable def linSubstG (L : (Fin (n + 1) → K) →ₗ[K] (Fin (n + 1) → K)) :
    polyGrading K n →+*ᵍ polyGrading K n where
  toRingHom := (linSubst L : MvPolynomial (Fin (n + 1)) K →+* _)
  map_mem := fun hx => linSubst_mem L hx

lemma linSubstG_apply (L : (Fin (n + 1) → K) →ₗ[K] (Fin (n + 1) → K)) (p) :
    linSubstG L p = linSubst L p := rfl

/-- Transport along a graded substitution: `Away f → Away f'` when `g f = f'`. -/
noncomputable def awayMapTo (g : polyGrading K n →+*ᵍ polyGrading K n)
    {f f' : MvPolynomial (Fin (n + 1)) K} (h : g f = f') :
    Away (polyGrading K n) f →+* Away (polyGrading K n) f' := by
  subst h; exact Away.map g f

lemma awayMapTo_mk (g : polyGrading K n →+*ᵍ polyGrading K n)
    {f f' : MvPolynomial (Fin (n + 1)) K} (h : g f = f') {d : ℕ} (hf : f ∈ polyGrading K n d)
    (hf' : f' ∈ polyGrading K n d) (k : ℕ) (a : MvPolynomial (Fin (n + 1)) K)
    (ha : a ∈ polyGrading K n (k • d)) :
    awayMapTo g h (Away.mk (polyGrading K n) hf k a ha) =
      Away.mk (polyGrading K n) hf' k (g a) (g.map_mem ha) := by
  subst h
  simp [awayMapTo]

lemma awayMapTo_awayMapTo (g g' : polyGrading K n →+*ᵍ polyGrading K n)
    (hid : ∀ a, g' (g a) = a) {f f' : MvPolynomial (Fin (n + 1)) K} {d : ℕ}
    (hf : f ∈ polyGrading K n d) (h : g f = f') (h' : g' f' = f)
    (x : Away (polyGrading K n) f) : awayMapTo g' h' (awayMapTo g h x) = x := by
  have hf' : f' ∈ polyGrading K n d := h ▸ g.map_mem hf
  obtain ⟨k, a, ha, rfl⟩ := Away.mk_surjective (polyGrading K n) hf x
  rw [awayMapTo_mk g h hf hf', awayMapTo_mk g' h' hf' hf, HomogeneousLocalization.ext_iff_val]
  simp [hid]

/-- The ring isomorphism `Away f ≃ Away f'` induced by an invertible linear substitution. -/
noncomputable def awayEquiv (L : (Fin (n + 1) → K) ≃ₗ[K] (Fin (n + 1) → K))
    {f f' : MvPolynomial (Fin (n + 1)) K} {d : ℕ} (hf : f ∈ polyGrading K n d)
    (hf' : f' ∈ polyGrading K n d) (h : linSubst L.toLinearMap f = f') :
    Away (polyGrading K n) f ≃+* Away (polyGrading K n) f' :=
  have hid : ∀ a, linSubstG L.symm.toLinearMap (linSubstG L.toLinearMap a) = a := fun a => by
    rw [linSubstG_apply, linSubstG_apply, ← AlgHom.comp_apply, linSubst_comp]
    simp [linSubst_id]
  have hid' : ∀ a, linSubstG L.toLinearMap (linSubstG L.symm.toLinearMap a) = a := fun a => by
    rw [linSubstG_apply, linSubstG_apply, ← AlgHom.comp_apply, linSubst_comp]
    simp [linSubst_id]
  have h' : linSubstG L.symm.toLinearMap f' = f := by
    rw [← h]; exact hid f
  RingEquiv.ofRingHom (awayMapTo (linSubstG L.toLinearMap) h)
    (awayMapTo (linSubstG L.symm.toLinearMap) h')
    (RingHom.ext fun x => awayMapTo_awayMapTo _ _ hid' hf' h' h x)
    (RingHom.ext fun x => awayMapTo_awayMapTo _ _ hid hf h h' x)

lemma awayEquiv_mk (L : (Fin (n + 1) → K) ≃ₗ[K] (Fin (n + 1) → K))
    {f f' : MvPolynomial (Fin (n + 1)) K} {d : ℕ} (hf : f ∈ polyGrading K n d)
    (hf' : f' ∈ polyGrading K n d) (h : linSubst L.toLinearMap f = f') (k : ℕ)
    (a : MvPolynomial (Fin (n + 1)) K) (ha : a ∈ polyGrading K n (k • d)) :
    awayEquiv L hf hf' h (Away.mk (polyGrading K n) hf k a ha) =
      Away.mk (polyGrading K n) hf' k (linSubst L.toLinearMap a) (linSubst_mem _ ha) :=
  awayMapTo_mk _ h hf hf' k a ha

variable (b : Module.Basis (Fin (n + 1)) K (Fin (n + 1) → K)) (i : Fin (n + 1))

lemma linSubst_basis_X (j : Fin (n + 1)) :
    linSubst (b.equivFun.symm : (Fin (n + 1) → K) ≃ₗ[K] _).toLinearMap (X j) = linForm (b j) := by
  rw [linSubst_X]; simp

/-- **Standard chart w.r.t. a basis of linear forms**: the degree-zero localization of `K[X]` at
the linear form `ℓ_{b i}` is the polynomial ring on the coordinates `ℓ_{b j} / ℓ_{b i}`,
`j ≠ i`. -/
noncomputable def chartBasisEquiv :
    MvPolynomial {j : Fin (n + 1) // j ≠ i} K ≃+* Away (polyGrading K n) (linForm (b i)) :=
  (chartEquiv K n i).trans
    (awayEquiv (b.equivFun.symm : (Fin (n + 1) → K) ≃ₗ[K] _) (X_mem_one K n i)
      (linForm_mem (b i)) (linSubst_basis_X b i))

lemma chartBasisEquiv_X (j : {j : Fin (n + 1) // j ≠ i}) :
    chartBasisEquiv b i (X j) = Away.mk (polyGrading K n) (linForm_mem (b i)) 1 (linForm (b j))
      (by simpa using linForm_mem (b j)) := by
  simp only [chartBasisEquiv, RingEquiv.trans_apply, chartEquiv_apply, chartHom_X, chartCoord]
  rw [awayEquiv_mk, HomogeneousLocalization.ext_iff_val]
  simp only [Away.val_mk, linSubst_basis_X]

open CategoryTheory AlgebraicGeometry AffineSpace

universe u

/-- `K[Y_a : a < n] ≃ K[X]_{(ℓ_{b i})}`, `Y_a ↦ ℓ_{b (i.succAbove a)} / ℓ_{b i}`. -/
noncomputable def chartBasisEquiv' {K : Type u} [Field K] {n : ℕ}
    (b : Module.Basis (Fin (n + 1)) K (Fin (n + 1) → K)) (i : Fin (n + 1)) :
    MvPolynomial (ULift.{u} (Fin n)) K ≃+* Away (polyGrading K n) (linForm (b i)) :=
  (MvPolynomial.renameEquiv K (Equiv.ulift.trans (finSuccAboveEquiv i))).toRingEquiv.trans
    (chartBasisEquiv b i)

lemma chartBasisEquiv'_X {K : Type u} [Field K] {n : ℕ}
    (b : Module.Basis (Fin (n + 1)) K (Fin (n + 1) → K)) (i : Fin (n + 1)) (a : Fin n) :
    chartBasisEquiv' b i (X ⟨a⟩) = Away.mk (polyGrading K n) (linForm_mem (b i)) 1
      (linForm (b (i.succAbove a))) (by simpa using linForm_mem (b (i.succAbove a))) := by
  have h := chartBasisEquiv_X b i (finSuccAboveEquiv i a)
  simpa [chartBasisEquiv', finSuccAboveEquiv_apply] using h

/-- For a basis `b` of `Kⁿ⁺¹`, the standard affine chart `D₊(b_i) ⊆ ℙⁿ` of the projective space
`Proj K[X₀,…,Xₙ]` defined by the linear form attached to `b i` is isomorphic to `𝔸ⁿ`, via an
isomorphism whose coordinates are the dehomogenisations `b_{σ(a)} / b_i` of the other basis forms.
This is the change-of-coordinates form of the standard chart `D₊(X_i) ≅ 𝔸ⁿ` (Stacks, Tag 01OK). -/
theorem exists_chartIso_basis {K : Type u} [Field K] {n : ℕ}
    (b : Module.Basis (Fin (n + 1)) K (Fin (n + 1) → K)) (i : Fin (n + 1)) :
    ∃ (ψ : (Proj.basicOpen (polyGrading K n) (linForm (b i))).toScheme ⟶
        𝔸(ULift.{u} (Fin n); Spec (.of K))) (_ : IsIso ψ),
      ∀ a : Fin n, ψ.appTop (coord (Spec (.of K)) ⟨a⟩) =
        (Proj.basicOpen (polyGrading K n) (linForm (b i))).ι.appLE
          (Proj.basicOpen (polyGrading K n) (linForm (b i))) ⊤ (fun p _ => p.2)
          ((Proj.basicOpenIsoAway (polyGrading K n) (linForm (b i)) (linForm_mem _) one_pos).hom
            (Away.mk (polyGrading K n) (linForm_mem (b i)) 1 (linForm (b (i.succAbove a)))
              (by simpa using linForm_mem (b (i.succAbove a))))) := by
  let E := chartBasisEquiv' b i
  have : IsIso (Spec.map (CommRingCat.ofHom E.toRingHom)) :=
    inferInstanceAs (IsIso (Spec.map E.toCommRingCatIso.hom))
  refine ⟨(Proj.basicOpenIsoSpec (polyGrading K n) (linForm (b i)) (linForm_mem _) one_pos).hom ≫
    Spec.map (CommRingCat.ofHom E.toRingHom) ≫ (SpecIso (ULift.{u} (Fin n)) (.of K)).inv,
    inferInstance, fun a => ?_⟩
  set D := Proj.basicOpen (polyGrading K n) (linForm (b i)) with hD
  have h2 : ∀ (R S : CommRingCat.{u}) (f : R ⟶ S) (y : R),
      (Spec.map f).appTop ((Scheme.ΓSpecIso R).inv y) = (Scheme.ΓSpecIso S).inv (f y) := by
    intro R S f y
    exact (congr_arg (fun g => g y) (Scheme.ΓSpecIso_inv_naturality f)).symm
  have h3 : ∀ z, (Proj.basicOpenIsoSpec (polyGrading K n) (linForm (b i)) (linForm_mem _)
        one_pos).hom.appTop ((Scheme.ΓSpecIso (.of (Away (polyGrading K n) (linForm (b i))))).inv z) =
      D.ι.appLE D ⊤ (fun p _ => p.2) (Proj.awayToSection (polyGrading K n) (linForm (b i)) z) := by
    intro z
    rw [Proj.basicOpenIsoSpec_hom, Proj.basicOpenToSpec, Scheme.Hom.comp_appTop]
    simp only [CommRingCat.comp_apply]
    rw [h2, Scheme.Opens.toSpecΓ_appTop]
    simp only [CommRingCat.comp_apply]
    simp only [CommRingCat.comp_apply, Iso.inv_hom_id_apply]
    simp only [Scheme.Opens.topIso_inv, Scheme.Opens.ι_appLE]
    first | rfl | (congr 2)
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, SpecIso_inv_appTop_coord]
  rw [SpecIso_inv_appTop_coord, h2, h3, Proj.basicOpenIsoAway_hom]
  congr 2
  have : E (X ⟨a⟩) = Away.mk (polyGrading K n) (linForm_mem (b i)) 1
      (linForm (b (i.succAbove a))) (by simpa using linForm_mem (b (i.succAbove a))) := by
    exact chartBasisEquiv'_X b i a
  exact this

/-- `exists_chartIso_basis` for any `f` equal to the linear form `ℓ_{b i}`. -/
theorem exists_chartIso_of_eq {K : Type u} [Field K] {n : ℕ}
    (b : Module.Basis (Fin (n + 1)) K (Fin (n + 1) → K)) (i : Fin (n + 1))
    (f : MvPolynomial (Fin (n + 1)) K) (hf : f = linForm (b i)) (hfm : f ∈ polyGrading K n 1) :
    ∃ (ψ : (Proj.basicOpen (polyGrading K n) f).toScheme ⟶ 𝔸(ULift.{u} (Fin n); Spec (.of K)))
      (_ : IsIso ψ), ∀ (a : Fin n) (g : MvPolynomial (Fin (n + 1)) K)
        (hg : g = linForm (b (i.succAbove a))) (hg1 : g ∈ polyGrading K n (1 • 1)),
      ψ.appTop (coord (Spec (.of K)) ⟨a⟩) =
        (Proj.basicOpen (polyGrading K n) f).ι.appLE
          (Proj.basicOpen (polyGrading K n) f) ⊤ (fun p _ => p.2)
          ((Proj.basicOpenIsoAway (polyGrading K n) f hfm one_pos).hom
            (Away.mk (polyGrading K n) hfm 1 g hg1)) := by
  subst hf
  obtain ⟨ψ, hψ, h⟩ := exists_chartIso_basis b i
  exact ⟨ψ, hψ, fun a g hg hg1 => by subst hg; exact h a⟩

/-- A linearly independent family `w : Fin (m+1) → Kⁿ⁺¹` extends to a basis whose first `m+1`
vectors are `w`. -/
theorem exists_basis_extending {K : Type u} [Field K] {n m : ℕ} (hm : m ≤ n)
    (w : Fin (m + 1) → (Fin (n + 1) → K)) (hw : LinearIndependent K w) :
    ∃ b : Module.Basis (Fin (n + 1)) K (Fin (n + 1) → K),
      ∀ k : Fin (m + 1), b (Fin.castLE (by omega) k) = w k := by
  classical
  let B := Module.Basis.sumExtend hw
  haveI : Finite (Fin (m + 1) ⊕ ↑(Module.Basis.sumExtendIndex hw)) := Module.Finite.finite_basis B
  haveI : Finite ↑(Module.Basis.sumExtendIndex hw) :=
    Finite.of_injective (Sum.inr : ↑(Module.Basis.sumExtendIndex hw) →
      Fin (m + 1) ⊕ ↑(Module.Basis.sumExtendIndex hw)) Sum.inr_injective
  have hcard : Nat.card (Fin (m + 1) ⊕ ↑(Module.Basis.sumExtendIndex hw)) = n + 1 := by
    rw [← Module.finrank_eq_nat_card_basis B]; simp
  have hT : Nat.card ↑(Module.Basis.sumExtendIndex hw) = n - m := by
    rw [Nat.card_sum, Nat.card_eq_fintype_card (α := Fin (m + 1)), Fintype.card_fin] at hcard
    omega
  let eT : ↑(Module.Basis.sumExtendIndex hw) ≃ Fin (n - m) :=
    Finite.equivFinOfCardEq hT
  let e0 : Fin (m + 1) ⊕ ↑(Module.Basis.sumExtendIndex hw) ≃ Fin (n + 1) :=
    (Equiv.sumCongr (Equiv.refl _) eT).trans (finSumFinEquiv.trans (finCongr (by omega)))
  refine ⟨B.reindex e0, fun k => ?_⟩
  have : e0.symm (Fin.castLE (by omega) k) = Sum.inl k := by
    rw [Equiv.symm_apply_eq]
    ext; simp [e0]
  rw [Module.Basis.reindex_apply, this]
  simp only [B, Module.Basis.sumExtend, Module.Basis.reindex_apply]
  simp
  rfl

end ChartIso

end ChowlaDraft
