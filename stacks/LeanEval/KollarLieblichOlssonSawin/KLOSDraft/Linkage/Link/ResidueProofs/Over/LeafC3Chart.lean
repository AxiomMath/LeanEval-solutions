module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.Over.LeafC3Charts
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.BertiniPoint.DimCountChart

set_option maxSynthPendingDepth 3

/-!
# Leaf C3: pair charts from a family of divisors (abstract scheme-theoretic construction)

`D` a `FamilyDivisors` situation (over a field `K = D.k`, with `D.V` a `K`-space), `S` a `k`-scheme
locally of finite type, `a₁ a₂ : S → D.X` two morphisms compatible with the `k`-structures.  Given an
affine open `W ⊆ S` mapping into trivialising charts `c_i` of `D` under `a_i`, the chart function of
`v ∈ D.V` pulled back along `a_i|_W` is an element `φ_i v ∈ Γ(W, 𝒪)`.  It is semilinear for
`σ_i = baseRingHom K (W.ι ≫ a_i ≫ D.toBase)`, and `a_i y ∈ divisorSet v ↔ φ_i v ∈ 𝔭_y`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry TopologicalSpace CategoryTheory Stacks.Bertini Stacks.Bertini.FamilyDivisors

universe u

namespace KLOS.Link.Res.C3

theorem baseRingHom_comp_specMap {k K : Type u} [Field k] [Field K] (φ : k →+* K)
    {T : Scheme.{u}} (g : T ⟶ Spec (.of K)) :
    baseRingHom k (g ≫ Spec.map (CommRingCat.ofHom φ)) = (baseRingHom K g).comp φ := by
  have key : (Scheme.ΓSpecIso (.of k)).inv ≫ (g ≫ Spec.map (CommRingCat.ofHom φ)).appTop =
      CommRingCat.ofHom φ ≫ ((Scheme.ΓSpecIso (.of K)).inv ≫ g.appTop) := by
    rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality]
    simp
  ext a
  exact congrArg (fun h => h.hom a) key

/-- The structure ring map `K → Γ(T, ⊤)` of a `K`-scheme. -/
def sig {K : Type u} [Field K] {T : Scheme.{u}} (h : T ⟶ Spec (.of K)) : K →+* Γ(T, ⊤) :=
  baseRingHom K h

theorem sig_comp_specMap {k K : Type u} [Field k] [Field K] (φ : k →+* K)
    {T : Scheme.{u}} (g : T ⟶ Spec (.of K)) :
    sig (g ≫ Spec.map (CommRingCat.ofHom φ)) = (sig g).comp φ :=
  baseRingHom_comp_specMap φ g

theorem sig_comp {K : Type u} [Field K] {T T' : Scheme.{u}} (u' : T' ⟶ T) (h : T ⟶ Spec (.of K))
    (t : K) : sig (u' ≫ h) t = u'.appTop (sig h t) := by
  simp only [sig, baseRingHom, Scheme.Hom.comp_appTop]
  rfl

variable {D : FamilyDivisors.{u, u}} {S : Scheme.{u}}

/-- One row: the pulled back chart function. -/
theorem row_data (a : S ⟶ D.X) (c : D.Chart) (W : S.Opens) [IsAffine W.toScheme]
    (hW : W ≤ a ⁻¹ᵁ c.U) :
    ∃ φ : D.V →+ Γ(W.toScheme, ⊤),
      (∀ (t : D.k) (v : D.V), φ (t • v) =
        sig (W.ι ≫ a ≫ D.toBase) t * φ v) ∧
      (∀ (x : W.toScheme) (v : D.V), a (W.ι x) ∈ D.divisorSet v ↔
        φ v ∈ (W.toScheme.toSpecΓ x).asIdeal) := by
  have hrange : Set.range (W.ι ≫ a) ⊆ Set.range c.U.ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact hW x.2
  let b : W.toScheme ⟶ c.U.toScheme := IsOpenImmersion.lift c.U.ι (W.ι ≫ a) hrange
  have hb : b ≫ c.U.ι = W.ι ≫ a := IsOpenImmersion.lift_fac _ _ _
  refine ⟨{ toFun := fun v => b.appTop (chartFunction c.triv v)
            map_zero' := by simp
            map_add' := fun v w => by rw [chartFunction_add, map_add] }, ?_, ?_⟩
  · intro t v
    show b.appTop (chartFunction c.triv (t • v)) = _
    rw [chartFunction_smul, map_mul]
    congr 1
    show b.appTop (c.U.ι.appTop (sig D.toBase t)) = _
    rw [← sig_comp, ← sig_comp, ← Category.assoc, hb, Category.assoc]
  · intro x v
    have hx : a (W.ι x) = c.U.ι (b x) := by
      have := congrArg (fun g : W.toScheme ⟶ D.X => g x) hb
      simpa using this.symm
    rw [hx, mem_divisorSet_iff c.triv v (b x)]
    have h1 := Set.ext_iff.1 (Scheme.preimage_zeroLocus b (U := ⊤) {chartFunction c.triv v}) x
    rw [Set.image_singleton] at h1
    refine h1.trans ?_
    have h3 := Set.ext_iff.1 (Scheme.toSpecΓ_preimage_zeroLocus W.toScheme
      {(b.appTop) (chartFunction c.triv v)}) x
    refine h3.symm.trans ?_
    change (W.toScheme.toSpecΓ x : PrimeSpectrum Γ(W.toScheme, ⊤)) ∈
      PrimeSpectrum.zeroLocus {(b.appTop) (chartFunction c.triv v)} ↔ _
    exact (PrimeSpectrum.mem_zeroLocus _ _).trans (Set.singleton_subset_iff.trans Iff.rfl)

theorem finiteType_wRingHom {k : Type u} [Field k] (s : S ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (W : S.Opens) [IsAffine W.toScheme] :
    ((W.ι.appTop).hom.comp (baseRingHom k s)).FiniteType := by
  have hcomp : (W.ι.appTop).hom.comp (baseRingHom k s) =
      ((W.ι ≫ s).appTop).hom.comp ((Scheme.ΓSpecIso (.of k)).inv).hom := by
    rfl
  rw [hcomp]
  refine RingHom.FiniteType.comp ?_ (RingHom.FiniteType.of_surjective _ ?_)
  · show ((W.ι ≫ s).app ⊤).hom.FiniteType
    rw [← Scheme.Hom.appLE_eq_app (f := W.ι ≫ s) (U := ⊤)]
    exact HasRingHomProperty.appLE (P := @LocallyOfFiniteType) (Q := @RingHom.FiniteType)
      (W.ι ≫ s) inferInstance ⟨⊤, isAffineOpen_top _⟩ ⟨⊤, isAffineOpen_top _⟩ _
  · exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).2

/-- **Existence of pair charts** from a family of divisors. -/
theorem exists_pairChart_of_family {k : Type u} [Field k] [Algebra k D.k] [Module k D.V]
    [IsScalarTower k D.k D.V] (s : S ⟶ Spec (.of k)) [LocallyOfFiniteType s] (a₁ a₂ : S ⟶ D.X)
    (h₁ : a₁ ≫ D.toBase ≫ Spec.map (CommRingCat.ofHom (algebraMap k D.k)) = s)
    (h₂ : a₂ ≫ D.toBase ≫ Spec.map (CommRingCat.ofHom (algebraMap k D.k)) = s)
    (hD : D.Generates)
    (hN : ∀ y : S, ∃ t : D.k,
      y ∈ S.basicOpen (sig (a₁ ≫ D.toBase) t - sig (a₂ ≫ D.toBase) t))
    (y : S) :
    ∃ ch : PairChart k D.V (fun v => {z | a₁ z ∈ D.divisorSet v})
        (fun v => {z | a₂ z ∈ D.divisorSet v}) Set.univ, y ∈ Set.range ch.g := by
  classical
  obtain ⟨c₁, -, hy₁⟩ := D.exists_chart_le ⊤ (a₁ y) trivial
  obtain ⟨c₂, -, hy₂⟩ := D.exists_chart_le ⊤ (a₂ y) trivial
  obtain ⟨W, hW, hyW, hWle⟩ := exists_isAffineOpen_mem_and_subset (x := y)
    (U := a₁ ⁻¹ᵁ c₁.U ⊓ a₂ ⁻¹ᵁ c₂.U) ⟨hy₁, hy₂⟩
  haveI : IsAffine W.toScheme := hW
  obtain ⟨φ₁, hs₁, hm₁⟩ := row_data a₁ c₁ W (fun z hz => (hWle hz).1)
  obtain ⟨φ₂, hs₂, hm₂⟩ := row_data a₂ c₂ W (fun z hz => (hWle hz).2)
  let r : k →+* Γ(W.toScheme, ⊤) := (W.ι.appTop).hom.comp (baseRingHom k s)
  letI : Algebra k Γ(W.toScheme, ⊤) := r.toAlgebra
  haveI : Algebra.FiniteType k Γ(W.toScheme, ⊤) :=
    RingHom.finiteType_algebraMap.mp (finiteType_wRingHom s W)
  have hσ : ∀ (a : S ⟶ D.X), a ≫ D.toBase ≫ Spec.map (CommRingCat.ofHom (algebraMap k D.k)) = s →
      ∀ t : k, sig (W.ι ≫ a ≫ D.toBase) (algebraMap k D.k t) = r t := by
    intro a ha t
    have : (W.ι ≫ a ≫ D.toBase) ≫ Spec.map (CommRingCat.ofHom (algebraMap k D.k)) = W.ι ≫ s := by
      rw [← ha]; simp
    rw [← RingHom.comp_apply, ← sig_comp_specMap, this, sig_comp]
    rfl
  let e := W.toScheme.isoSpec.hom.homeomorph
  let L₁ : D.V →ₗ[k] Γ(W.toScheme, ⊤) :=
    { toFun := φ₁
      map_add' := φ₁.map_add
      map_smul' := fun t v => by
        rw [← algebraMap_smul D.k t v, hs₁, hσ a₁ h₁ t, Algebra.smul_def]
        rfl }
  let L₂ : D.V →ₗ[k] Γ(W.toScheme, ⊤) :=
    { toFun := φ₂
      map_add' := φ₂.map_add
      map_smul' := fun t v => by
        rw [← algebraMap_smul D.k t v, hs₂, hσ a₂ h₂ t, Algebra.smul_def]
        rfl }
  have hgc : ∀ 𝔭 : PrimeSpectrum Γ(W.toScheme, ⊤), W.toScheme.toSpecΓ (e.symm 𝔭) = 𝔭 :=
    fun 𝔭 => e.apply_symm_apply 𝔭
  refine ⟨{ A := Γ(W.toScheme, ⊤)
            g := fun 𝔭 => W.ι.base (e.symm 𝔭)
            isOpenEmbedding := W.ι.isOpenEmbedding.comp e.symm.isOpenEmbedding
            range_subset := fun _ _ => trivial
            φ₁ := L₁
            φ₂ := L₂
            mem₁ := fun 𝔭 v => ?_
            mem₂ := fun 𝔭 v => ?_
            rank := fun 𝔭 => ?_ }, ?_⟩
  · have := hm₁ (e.symm 𝔭) v
    rw [hgc 𝔭] at this
    exact this
  · have := hm₂ (e.symm 𝔭) v
    rw [hgc 𝔭] at this
    exact this
  · -- rank
    have h0 := D.commonZeroSet_eq_empty_of_generates hD
    have hnz : ∀ z : D.X, ∃ w, z ∉ D.divisorSet w := by
      intro z
      have : z ∉ D.commonZeroSet := by rw [h0]; exact Set.notMem_empty _
      simp only [commonZeroSet, Set.mem_iInter, not_forall] at this
      exact this
    obtain ⟨v, hv⟩ := hnz (a₁ (W.ι (e.symm 𝔭)))
    obtain ⟨w, hw⟩ := hnz (a₂ (W.ι (e.symm 𝔭)))
    have hv' : φ₁ v ∉ 𝔭.asIdeal := by
      have := hm₁ (e.symm 𝔭) v
      rw [hgc 𝔭] at this
      exact fun h => hv (this.2 h)
    have hw' : φ₂ w ∉ 𝔭.asIdeal := by
      have := hm₂ (e.symm 𝔭) w
      rw [hgc 𝔭] at this
      exact fun h => hw (this.2 h)
    obtain ⟨t, ht⟩ := hN (W.ι (e.symm 𝔭))
    have ht2 : e.symm 𝔭 ∈ W.toScheme.basicOpen
        (W.ι.appTop (sig (a₁ ≫ D.toBase) t - sig (a₂ ≫ D.toBase) t)) := by
      have key : e.symm 𝔭 ∈ W.ι ⁻¹ᵁ S.basicOpen
          (sig (a₁ ≫ D.toBase) t - sig (a₂ ≫ D.toBase) t) := ht
      rw [Scheme.Hom.preimage_basicOpen] at key
      exact key
    have ht3 : W.ι.appTop (sig (a₁ ≫ D.toBase) t - sig (a₂ ≫ D.toBase) t) =
        sig (W.ι ≫ a₁ ≫ D.toBase) t - sig (W.ι ≫ a₂ ≫ D.toBase) t := by
      rw [map_sub, ← sig_comp W.ι (a₁ ≫ D.toBase) t, ← sig_comp W.ι (a₂ ≫ D.toBase) t]
    rw [ht3, ← Scheme.toSpecΓ_preimage_basicOpen] at ht2
    have ht4 : sig (W.ι ≫ a₁ ≫ D.toBase) t - sig (W.ι ≫ a₂ ≫ D.toBase) t ∉ 𝔭.asIdeal := by
      have : W.toScheme.toSpecΓ (e.symm 𝔭) ∈ PrimeSpectrum.basicOpen
          (sig (W.ι ≫ a₁ ≫ D.toBase) t - sig (W.ι ≫ a₂ ≫ D.toBase) t) := ht2
      rw [hgc 𝔭] at this
      exact this
    haveI := 𝔭.isPrime
    exact rank_of_semilinear 𝔭.asIdeal (sig (W.ι ≫ a₁ ≫ D.toBase)) (sig (W.ι ≫ a₂ ≫ D.toBase))
      φ₁ φ₂ hs₁ hs₂ hv' hw' ⟨t, ht4⟩
  · refine ⟨e ⟨y, hyW⟩, ?_⟩
    exact congrArg W.ι.base (e.symm_apply_apply (⟨y, hyW⟩ : W.toScheme))

end KLOS.Link.Res.C3

end
