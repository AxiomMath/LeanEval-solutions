module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.NoStableLine.FrobSquares
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.FrobeniusElementBaseChange
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteFieldFrobeniusDense
public import Mathlib.FieldTheory.Finite.GaloisField

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# `baseChange_range`: the image of `π₁(U')` and the Frobenius elements relative to `H`

For `U` a connected curve over `𝔽_p` with connected geometric fibre, `q : π₁(U) → π₁(Spec 𝔽_p)` is
surjective with `⟨Φ⟩` dense in the target; hence every element of `π₁(U)` is `σ² k` or `φ⁻¹ σ² k`
with `k ∈ ker q` (`φ` over `Φ⁻¹`).  An index-two subgroup `H ⊇ ker q` contains all squares.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology

namespace DirichletWeylBound.CharSum.NoStableLine

theorem mul_self_mem_of_index_eq_two {G : Type*} [Group G] {H : Subgroup G}
    (hidx : H.index = 2) (x : G) : x * x ∈ H := by
  haveI : H.Normal := Subgroup.normal_of_index_eq_two hidx
  have h : (x : G ⧸ H) ^ (Nat.card (G ⧸ H)) = 1 := pow_card_eq_one'
  rw [← Subgroup.index, hidx] at h
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul]
  simpa [sq] using h

variable {p : ℕ} [Fact p.Prime] {U : Scheme.{0}} [ConnectedSpace U]
  (f : U ⟶ Spec (.of (ZMod p))) [LocallyOfFiniteType f]
  {U' : Scheme.{0}} [ConnectedSpace U'] (g : U' ⟶ U) (x' : GeometricPoint U')

section Leaf

attribute [local instance] compactSpace_etaleFundamentalGroup

theorem spec_iterateFrobenius_two (K : Type) [Field K] [CharP K p] :
    Spec.map (CommRingCat.ofHom (iterateFrobenius K p 2)) =
      Spec.map (CommRingCat.ofHom (iterateFrobenius K p 1)) ≫
        Spec.map (CommRingCat.ofHom (iterateFrobenius K p 1)) := by
  rw [← Spec.map_comp]
  congr 1
  ext a
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
    iterateFrobenius_def]
  rw [← pow_mul]
  congr 1
  ring

theorem frobeniusSourceIso_two_hom {k k' : Type} [Field k] [Fintype k] [CharP k p]
    [Field k'] [Fintype k'] [CharP k' p] (ι : Spec (.of k') ⟶ Spec (.of k))
    (z : GeometricPoint (Spec (.of k'))) :
    (frobeniusSourceIso p 2 z).hom =
      (frobeniusSourceIso p 1 (z.map ι)).hom ≫ (frobeniusSourceIso p 1 (z.map ι)).hom := by
  haveI := z.charP_residueField p
  rw [frobeniusSourceIso_hom, frobeniusSourceIso_hom]
  exact spec_iterateFrobenius_two (p := p) _

/-- The Frobenius of `𝔽_{p²}` maps to the square of the Frobenius of `𝔽_p` in `π₁(Spec 𝔽_p)`. -/
theorem map_finiteFieldFrobenius_two {k' : Type} [Field k'] [Fintype k'] [Algebra (ZMod p) k']
    [CharP k' p] (hq : Fintype.card (ZMod p) = p ^ 1)
    (hq' : Fintype.card k' = p ^ 2)
    (z : GeometricPoint (Spec (.of k'))) :
    etaleFundamentalGroupMap
        (Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) k'))) z
        (finiteFieldFrobenius p 2 hq' z) =
      finiteFieldFrobenius p 1 hq
        (z.map (Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) k')))) ^ 2 := by
  unfold finiteFieldFrobenius
  rw [etaleFundamentalGroupMap_sourceAutElement, pow_two]
  have h1 := GeometricPoint.sourceAutElement_trans
    (z.map (Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) k'))))
    (frobeniusSourceIso p 1 (z.map (Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) k')))))
    (frobeniusSourceIso p 1 (z.map (Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) k')))))
    (frobeniusSourceIso_hom_comp p 1 hq _) (frobeniusSourceIso_hom_comp p 1 hq _)
  rw [← h1]
  refine Stacks.EtaleCohomology.GeometricPoint.sourceAutElement_congr _ ?_ _
  exact (frobeniusSourceIso_two_hom (p := p)
    (Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) k'))) z).trans (Iso.trans_hom _ _).symm

/-- The image of `π₁(Spec 𝔽_{p²}) → π₁(Spec 𝔽_p)` consists of squares. -/
theorem map_field_extension_sq {k' : Type} [Field k'] [Fintype k'] [Algebra (ZMod p) k']
    [CharP k' p] (hq : Fintype.card (ZMod p) = p ^ 1)
    (hq' : Fintype.card k' = p ^ 2) (z : GeometricPoint (Spec (.of k')))
    (δ : EtaleFundamentalGroup (Spec (.of k')) z) :
    ∃ s, etaleFundamentalGroupMap
        (Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) k'))) z δ = s * s := by
  set ι := Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) k'))
  have := compactSpace_etaleFundamentalGroup (Spec (.of (ZMod p))) (z.map ι)
  have := t2Space_etaleFundamentalGroup (Spec (.of (ZMod p))) (z.map ι)
  have := compactSpace_etaleFundamentalGroup (Spec (.of k')) z
  have := t2Space_etaleFundamentalGroup (Spec (.of k')) z
  set Φ := finiteFieldFrobenius p 1 hq (z.map ι)
  have hd := dense_zpowers_finiteFieldFrobenius p 1 hq (z.map ι)
  have hc := comm_of_dense_zpowers Φ hd
  let T : Subgroup (EtaleFundamentalGroup (Spec (.of k')) z) :=
    (sqSubgroup hc).comap (etaleFundamentalGroupMap ι z).toMonoidHom
  have hTc : IsClosed (T : Set (EtaleFundamentalGroup (Spec (.of k')) z)) :=
    (isClosed_sqSubgroup hc).preimage (etaleFundamentalGroupMap ι z).continuous
  have hΦ : finiteFieldFrobenius p 2 hq' z ∈ T := by
    show etaleFundamentalGroupMap ι z (finiteFieldFrobenius p 2 hq' z) ∈ sqSubgroup hc
    rw [map_finiteFieldFrobenius_two hq hq' z]
    exact ⟨Φ, by simp [pow_two]; rfl⟩
  have hsub : (Subgroup.zpowers (finiteFieldFrobenius p 2 hq' z) :
      Set (EtaleFundamentalGroup (Spec (.of k')) z)) ⊆ T :=
    fun g hg => (Subgroup.zpowers_le.2 hΦ) hg
  have := closure_minimal hsub hTc
  rw [(dense_zpowers_finiteFieldFrobenius p 2 hq' z).closure_eq] at this
  obtain ⟨s, hs⟩ := (this (Set.mem_univ δ) :
    etaleFundamentalGroupMap ι z δ ∈ sqSubgroup hc)
  exact ⟨s, hs.symm⟩

end Leaf

theorem sq_transfer {X : Scheme.{0}} [ConnectedSpace X] {z₁ z₂ : GeometricPoint X} (e : z₁ = z₂)
    (a : EtaleFundamentalGroup X z₁) (b : EtaleFundamentalGroup X z₂) (hab : HEq a b)
    (h : ∃ s, b = s * s) : ∃ t, a = t * t := by
  subst e
  obtain ⟨s, hs⟩ := h
  exact ⟨s, (eq_of_heq hab).trans hs⟩

/-- **(leaf)** The image of `π₁(U')` in `π₁(Spec 𝔽_p)` consists of squares. -/
theorem baseChange_range_sq {f' : U' ⟶ Spec (.of (GaloisField p 2))} [LocallyOfFiniteType f']
    (hw : g ≫ f = f' ≫ Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) (GaloisField p 2))))
    (γ' : EtaleFundamentalGroup U' x') :
    ∃ s, etaleFundamentalGroupMap f (x'.map g) (etaleFundamentalGroupMap g x' γ') = s * s := by
  have hq : Fintype.card (ZMod p) = p ^ 1 := by simp [ZMod.card]
  letI : Fintype (GaloisField p 2) := Fintype.ofFinite _
  have hq' : Fintype.card (GaloisField p 2) = p ^ 2 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p 2 (by norm_num)]
  set ι := Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) (GaloisField p 2)))
  obtain ⟨s, hs⟩ := map_field_extension_sq hq hq' (x'.map f') (etaleFundamentalGroupMap f' x' γ')
  have e : (x'.map g).map f = (x'.map f').map ι := by
    rw [GeometricPoint.map_map, GeometricPoint.map_map, hw]
  have h1 := etaleFundamentalGroupMap_comp g f x' γ'
  have h2 := etaleFundamentalGroupMap_comp f' ι x' γ'
  have h3 : HEq (etaleFundamentalGroupMap (g ≫ f) x' γ') (etaleFundamentalGroupMap (f' ≫ ι) x'
      γ') := by
    revert hw
    generalize g ≫ f = a
    generalize f' ≫ ι = b
    rintro rfl
    exact HEq.rfl
  have hh := h1.trans (h3.trans h2.symm)
  exact sq_transfer e _ _ hh ⟨s, hs⟩

variable (hq : Fintype.card (ZMod p) = p ^ 1)

/-- Decomposition of `π₁(U)` along `q = π₁(U) → π₁(𝔽_p)`. -/
theorem etaleFundamentalGroup_decomp
    [ConnectedSpace ↥(Limits.pullback f (Spec.map (CommRingCat.ofHom
      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))))))] (x : GeometricPoint U) :
    ∃ φ : EtaleFundamentalGroup U x,
      etaleFundamentalGroupMap f x φ = (finiteFieldFrobenius p 1 hq (x.map f))⁻¹ ∧
      ∀ γ, ∃ σ k, k ∈ (etaleFundamentalGroupMap f x).toMonoidHom.ker ∧
      (γ = σ * σ * k ∨ γ = φ⁻¹ * (σ * σ) * k) := by
  obtain ⟨φ, hφ⟩ := exists_etaleFundamentalGroupMap_eq_finiteFieldFrobenius_inv p 1 hq f x
    (AlgebraicClosure (ZMod p))
  have hsurj := surjective_etaleFundamentalGroupMap_isAlgClosed (ZMod p)
    (AlgebraicClosure (ZMod p)) f x
  refine ⟨φ, hφ, fun γ => ?_⟩
  have hd := dense_zpowers_finiteFieldFrobenius p 1 hq (x.map f)
  obtain ⟨s, hs | hs⟩ := exists_sq_or_mul_sq _ hd (etaleFundamentalGroupMap f x γ)
  · obtain ⟨σ, rfl⟩ := hsurj s
    refine ⟨σ, (σ * σ)⁻¹ * γ, ?_, Or.inl (by group)⟩
    rw [MonoidHom.mem_ker]
    change etaleFundamentalGroupMap f x _ = 1
    rw [map_mul, map_inv, map_mul, ← hs]; simp
  · obtain ⟨σ, rfl⟩ := hsurj s
    refine ⟨σ, (φ⁻¹ * (σ * σ))⁻¹ * γ, ?_, Or.inr (by group)⟩
    rw [MonoidHom.mem_ker]
    change etaleFundamentalGroupMap f x _ = 1
    rw [map_mul, map_inv, map_mul, map_mul, map_inv, hφ, inv_inv, ← hs]; simp

theorem baseChange_range_aux {f' : U' ⟶ Spec (.of (GaloisField p 2))} [LocallyOfFiniteType f']
    (hw : g ≫ f = f' ≫ Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) (GaloisField p 2))))
    [ConnectedSpace ↥(Limits.pullback f (Spec.map (CommRingCat.ofHom
      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))))))]
    (H : Subgroup (EtaleFundamentalGroup U (x'.map g)))
    (hHN : (etaleFundamentalGroupMap f (x'.map g)).toMonoidHom.ker ≤ H) (hHidx : H.index = 2) :
    (∀ γ, etaleFundamentalGroupMap g x' γ ∈ H) ∧
      ∀ y : closedPoints U, ¬ 2 ∣ residueDegree f y.1 →
        geometricFrobeniusFamily f (x'.map g) y ∉ H := by
  have hq : Fintype.card (ZMod p) = p ^ 1 := by simp [ZMod.card]
  constructor
  · intro γ'
    obtain ⟨s, hs⟩ := baseChange_range_sq f g x' hw γ'
    have hsurj := surjective_etaleFundamentalGroupMap_isAlgClosed (ZMod p)
      (AlgebraicClosure (ZMod p)) f (x'.map g)
    obtain ⟨σ, rfl⟩ := hsurj s
    have hk : (σ * σ)⁻¹ * etaleFundamentalGroupMap g x' γ' ∈
        (etaleFundamentalGroupMap f (x'.map g)).toMonoidHom.ker := by
      rw [MonoidHom.mem_ker]
      change etaleFundamentalGroupMap f (x'.map g) _ = 1
      rw [map_mul, map_inv, map_mul, hs]; simp
    have := H.mul_mem (mul_self_mem_of_index_eq_two hHidx σ) (hHN hk)
    rwa [mul_inv_cancel_left] at this
  · intro y hy hFy
    haveI := finite_residueField f y.1 y.2
    obtain ⟨φ, hφ, hdec⟩ := etaleFundamentalGroup_decomp f hq (x'.map g)
    have hmem := inv_pow_mul_geometricFrobeniusFamily_mem_ker p 1 hq f (x'.map g) y φ hφ
    have hpow : φ ^ residueDegree f y.1 ∈ H := by
      have := H.mul_mem hFy (H.inv_mem (hHN hmem))
      simpa using this
    obtain ⟨m, hm⟩ := Nat.odd_iff.2 (Nat.two_dvd_ne_zero.1 hy) 
    have hφH : φ ∈ H := by
      have h2 : φ ^ m * φ ^ m ∈ H := mul_self_mem_of_index_eq_two hHidx _
      have := H.mul_mem hpow (H.inv_mem h2)
      rw [hm] at this
      have e : φ = φ ^ (2 * m + 1) * (φ ^ m * φ ^ m)⁻¹ := by
        rw [two_mul, pow_succ, pow_add]; group
      rwa [← e] at this
    have htop : H = ⊤ := by
      rw [eq_top_iff]
      intro γ _
      obtain ⟨σ, k, hk, h | h⟩ := hdec γ
      · rw [h]; exact H.mul_mem (mul_self_mem_of_index_eq_two hHidx σ) (hHN hk)
      · rw [h]; exact H.mul_mem (H.mul_mem (H.inv_mem hφH)
          (mul_self_mem_of_index_eq_two hHidx σ)) (hHN hk)
    rw [htop, Subgroup.index_top] at hHidx
    omega

end DirichletWeylBound.CharSum.NoStableLine
