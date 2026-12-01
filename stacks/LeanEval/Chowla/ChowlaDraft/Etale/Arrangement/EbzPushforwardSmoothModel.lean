module

public import LeanEval.Chowla.ChowlaDraft.Etale.OldEnd
public import LeanEval.Chowla.ChowlaDraft.Etale.Arrangement.EbzPushforwardUnits

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-! # Part of the split of `ExtensionByZeroEqPushforward`: smooth Kummer model -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology

namespace ChowlaDraft

attribute [local instance] HasDerivedCategory.standard etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits CategoryTheory.Limits.comp_preservesFiniteLimits
  CategoryTheory.Limits.comp_preservesFiniteColimits

namespace GenPosArrangement

variable {K : Type u} [Field K] {t r : ℕ} (A : GenPosArrangement K t r) (ℓ : ℕ)
attribute [local instance] HasDerivedCategory.standard

variable {A ℓ}
variable [Fact ℓ.Prime] [IsAlgClosed K] (hℓ2 : ℓ ≠ 2) (hℓK : IsUnit (ℓ : K))
  {L : EtaleModules.{u, 0} (ZMod ℓ) A.U}
include hℓ2 hℓK

omit hℓ2 hℓK in
lemma prod_zpow_eq_zpow_sum' {G ι : Type*} [CommGroup G] (c : G) (s : Finset ι) (e : ι → ℤ) :
    ∏ i ∈ s, c ^ e i = c ^ (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add, ih]

omit hℓ2 hℓK in
/-- Cocycle: `(ℓ_i/ℓ_j)(ℓ_j/ℓ_k) = ℓ_i/ℓ_k` in `Γ(U)`. -/
theorem unitU_mul_unitU (i j k : Fin (r + 1)) : A.unitU i j * A.unitU j k = A.unitU i k := by
  ext
  simp only [Units.val_mul, coe_unitU]
  have := A.ratioOn_mul A.opens i j k (A.opens_le_chart j) (A.opens_le_chart k)
  rw [← A.appLE_ratioOn A.opens j (A.opens_le_chart j) i,
    ← A.appLE_ratioOn A.opens k (A.opens_le_chart k) j,
    ← A.appLE_ratioOn A.opens k (A.opens_le_chart k) i, ← map_mul, this]

omit hℓ2 hℓK in
lemma unitU_self (i : Fin (r + 1)) : A.unitU i i = 1 := by
  have := A.unitU_mul_unitU i i i
  exact mul_eq_left.1 this

omit hℓ2 hℓK in
/-- The Kummer units for two base indices differ by the `∑ e_i`-th power of `ℓ_{i₀'}/ℓ_{i₀}`. -/
theorem kummerUnitU_eq_mul_zpow (i0 i0' : Fin (r + 1)) :
    A.kummerUnitU i0 = A.kummerUnitU i0' * A.unitU i0' i0 ^ (∑ i, A.exponent i) := by
  classical
  have hK : ∀ j, A.kummerUnitU j = ∏ k ∈ Finset.univ.erase j, A.unitU k j ^ A.exponent k := by
    intro j
    simp only [kummerUnitU, kummerUnit, unitU, map_prod, map_zpow]
  set c := A.unitU i0' i0 with hc
  have hw : ∀ i, A.unitU i i0 = A.unitU i i0' * c := fun i => (A.unitU_mul_unitU i i0' i0).symm
  have hinv : A.unitU i0 i0' = c⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [hc, A.unitU_mul_unitU, A.unitU_self]
  -- the full product over `unitU i i0' ^ e_i` is `kummerUnitU i0'`
  set f : Fin (r + 1) → Γ(A.U, ⊤)ˣ := fun i => A.unitU i i0' ^ A.exponent i with hf
  have hall : ∏ i, f i = A.kummerUnitU i0' := by
    rw [hK i0', ← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i0')]
    simp [hf, A.unitU_self]
  have hsplit : f i0 * ∏ i ∈ Finset.univ.erase i0, f i = A.kummerUnitU i0' := by
    rw [Finset.mul_prod_erase _ _ (Finset.mem_univ i0), hall]
  have hprod : ∏ i ∈ Finset.univ.erase i0, A.unitU i i0 ^ A.exponent i =
      (∏ i ∈ Finset.univ.erase i0, f i) * c ^ (∑ i ∈ Finset.univ.erase i0, A.exponent i) := by
    rw [← prod_zpow_eq_zpow_sum', ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hw i, mul_zpow]
  have hf0 : f i0 = (c ^ A.exponent i0)⁻¹ := by
    simp only [hf, hinv, inv_zpow]
  have hsum : ∑ i, A.exponent i = A.exponent i0 + ∑ i ∈ Finset.univ.erase i0, A.exponent i :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i0)).symm
  have hX := eq_inv_mul_of_mul_eq hsplit
  rw [hK i0, hprod, hX, hf0, inv_inv, hsum, zpow_add]
  rw [mul_assoc]
  exact mul_left_comm (c ^ A.exponent i0) _ _

omit hℓ2 hℓK in
/-- The Kummer units for two base indices differ by a square (`∑ e_i` is even). -/
theorem exists_kummerUnitU_eq_mul_sq (i0 i0' : Fin (r + 1)) :
    ∃ c : Γ(A.U, ⊤)ˣ,
      (A.kummerUnitU i0 : Γ(A.U, ⊤)) = A.kummerUnitU i0' * (c : Γ(A.U, ⊤)) ^ 2 := by
  obtain ⟨s, hs⟩ := A.even_sum
  refine ⟨A.unitU i0' i0 ^ s, ?_⟩
  have hpow : A.unitU i0' i0 ^ (∑ i, A.exponent i) = (A.unitU i0' i0 ^ s) ^ 2 := by
    rw [hs, zpow_add, sq]
  have := congrArg (fun z : Γ(A.U, ⊤)ˣ => (z : Γ(A.U, ⊤))) (A.kummerUnitU_eq_mul_zpow i0 i0')
  simp only [hpow, Units.val_mul, Units.val_pow_eq_pow_val] at this
  exact this

omit hℓ2 hℓK in
/-- The geometric half of `exists_smoothKummerModel`: near a
boundary point `x`, `exists_localCoordinates` gives `V` and an étale `φ : V ⟶ 𝔸^t`; take
`p : X ⟶ V` the finite étale double cover `s² = u` of the unit `u` (so `u` becomes a square on `X`),
`h = (first m coordinates) ∘ φ ∘ p` (smooth), `P` the pullback of `A.ι ∣_ V` along `p`.  The two
pullback squares hold because `V ∩ U = φ⁻¹(∏ x_k ≠ 0)`, and on `P` the Kummer unit is
`(∏ x_k)·c²` (odd exponents `e_k = 1 + 2·(e_k-1)/2`, `u = s²`, and
`kummerUnit i0 / kummerUnit i0'` is a square as `∑ e_i` is even). -/
theorem exists_smoothKummerModel_geom (i0 : Fin (r + 1)) (h2 : IsUnit (2 : Γ(A.U, ⊤)))
    (x : Arrangement.ProjSpace K t) (hx : x ∉ Set.range A.ι.base)
    (hI : (A.boundaryIdx x).card ≤ t) :
    ∃ V : (Arrangement.ProjSpace K t).Opens, x ∈ V ∧ ∃ (m : ℕ) (X : Scheme.{u})
      (p : X ⟶ V.toScheme) (_ : Smooth p)
      (h : X ⟶ 𝔸(ULift.{u} (Fin m); Spec (.of K))) (_ : Smooth h)
      (P : Scheme.{u}) (jP : P ⟶ X) (a : P ⟶ (A.ι ⁻¹ᵁ V).toScheme)
      (b : P ⟶ (prodMap K m ⁻¹ᵁ Stacks.EtaleCohomology.Purity.punctured K).toScheme),
      (∀ {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ V.toScheme),
        ∃ z' : Spec (.of Ω) ⟶ X, z' ≫ p = z) ∧
      IsPullback jP a p (A.ι ∣_ V) ∧
      IsPullback jP b h (prodMap K m ⁻¹ᵁ Stacks.EtaleCohomology.Purity.punctured K).ι ∧
      ∃ c : Γ(P, ⊤)ˣ,
        (a ≫ (A.ι ⁻¹ᵁ V).ι).appTop (A.kummerUnitU i0 : Γ(A.U, ⊤)) =
          (b ≫ (prodMap K m ∣_ Stacks.EtaleCohomology.Purity.punctured K) ≫
            (Stacks.EtaleCohomology.Purity.punctured K).ι).appTop
            (Stacks.EtaleCohomology.Purity.coordinate K) * (c : Γ(P, ⊤)) ^ 2 := by
  classical
  obtain ⟨i0', -, V, hxV, hV, -, hVaff, φ, hφ, ι, hι, himg, hcoord, hVU, xk, u, hxk, hku⟩ :=
    A.exists_localCoordinates x hI
  haveI := hVaff
  obtain ⟨X, p, hp, s, hlift, hs⟩ := exists_sqrtCover V.toScheme u (A.isUnit_two_opens h2 V)
  let n := (A.boundaryIdx x).card
  let i : ULift.{u} (Fin n) → ULift.{u} (Fin t) := fun k => ⟨Fin.castLE hI k.down⟩
  let π := AffineSpace.reindex i (Spec (.of K))
  have hπ : Smooth π := smooth_reindex_castLE K hI
  let h : X ⟶ 𝔸(ULift.{u} (Fin n); Spec (.of K)) := p ≫ φ ≫ π
  have hsm : Smooth h := inferInstance
  let P := Limits.pullback p (A.ι ∣_ V)
  let jP : P ⟶ X := Limits.pullback.fst _ _
  let a : P ⟶ (A.ι ⁻¹ᵁ V).toScheme := Limits.pullback.snd _ _
  have sq1 : IsPullback jP a p (A.ι ∣_ V) := IsPullback.of_hasPullback _ _
  have hW : π ⁻¹ᵁ (prodMap K n ⁻¹ᵁ Stacks.EtaleCohomology.Purity.punctured K) =
      (𝔸(ULift.{u} (Fin t); Spec (.of K))).basicOpen
        (∏ k : Fin n, AffineSpace.coord (Spec (.of K)) ⟨Fin.castLE hI k⟩) := by
    have e1 : prodMap K n ⁻¹ᵁ Stacks.EtaleCohomology.Purity.punctured K =
        (𝔸(ULift.{u} (Fin n); Spec (.of K))).basicOpen
          (∏ k : Fin n, AffineSpace.coord (Spec (.of K)) (ULift.up k)) := by
      rw [Scheme.preimage_basicOpen_top]
      congr 1
      unfold prodMap Stacks.EtaleCohomology.Purity.coordinate
      rw [AffineSpace.homOfVector_appTop_coord]
    rw [e1, Scheme.preimage_basicOpen_top, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    exact AffineSpace.reindex_appTop_coord i (Spec (.of K)) (ULift.up k)
  have hrange : Set.range jP.base = h.base ⁻¹'
      (prodMap K n ⁻¹ᵁ Stacks.EtaleCohomology.Purity.punctured K : Set _) := by
    have hr1 : Set.range jP.base = p.base ⁻¹' Set.range (A.ι ∣_ V).base :=
      Scheme.Pullback.range_fst _ _
    have hR : ∀ v : V.toScheme, v ∈ Set.range (A.ι ∣_ V).base ↔ V.ι v ∈ A.opens := by
      intro v
      constructor
      · rintro ⟨w, rfl⟩
        have := congr($(morphismRestrict_ι A.ι V).base w)
        rw [Scheme.Hom.comp_base, TopCat.comp_app] at this
        simp only [Scheme.Hom.comp_base, TopCat.comp_app] at this
        rw [this]
        exact ((A.ι ⁻¹ᵁ V).ι w).2
      · intro hv
        let w : (A.ι ⁻¹ᵁ V).toScheme := ⟨(⟨V.ι v, hv⟩ : A.U), v.2⟩
        refine ⟨w, ?_⟩
        apply V.ι.isOpenEmbedding.injective
        exact (congr($(morphismRestrict_ι A.ι V).base w)).trans rfl
    rw [hr1]
    ext y
    have hmem : V.ι (p.base y) ∈ A.opens ↔ φ.base (p.base y) ∈
        (𝔸(ULift.{u} (Fin t); Spec (.of K))).basicOpen
          (∏ k : Fin n, AffineSpace.coord (Spec (.of K)) ⟨Fin.castLE hI k⟩) :=
      SetLike.ext_iff.1 hVU (p.base y)
    simp only [Set.mem_preimage, SetLike.mem_coe]
    rw [hR, hmem]
    rw [← hW]
    exact Iff.rfl
  obtain ⟨b, sq2⟩ := exists_isPullback_of_range_eq jP h _ hrange
  refine ⟨V, hxV, n, X, p, inferInstance, h, hsm, P, jP, a, b, hlift, sq1, sq2, ?_⟩
  obtain ⟨c0, hc0⟩ := A.exists_kummerUnitU_eq_mul_sq i0 i0'
  set ψ : P ⟶ A.U := a ≫ (A.ι ⁻¹ᵁ V).ι with hψ
  have e : ψ ≫ A.ι = (jP ≫ p) ≫ V.ι := by
    calc ψ ≫ A.ι = a ≫ (A.ι ∣_ V) ≫ V.ι := by rw [hψ, Category.assoc, morphismRestrict_ι]
      _ = (a ≫ A.ι ∣_ V) ≫ V.ι := (Category.assoc _ _ _).symm
      _ = (jP ≫ p) ≫ V.ι := by rw [← sq1.w]
  have hle' : (⊤ : P.Opens) ≤ ((jP ≫ p) ≫ V.ι) ⁻¹ᵁ A.opens := by
    intro z _
    have h1 : ((jP ≫ p) ≫ V.ι).base z ∈ A.opens := by
      rw [← e]; exact (ψ.base z).2
    exact h1
  have hle : (⊤ : P.Opens) ≤ (jP ≫ p) ⁻¹ᵁ (V.ι ⁻¹ᵁ A.opens) := hle'
  have happLE : ∀ {f g : P ⟶ Arrangement.ProjSpace K t} (hfg : f = g) (e1 : ⊤ ≤ f ⁻¹ᵁ A.opens)
      (e2 : ⊤ ≤ g ⁻¹ᵁ A.opens), f.appLE A.opens ⊤ e1 = g.appLE A.opens ⊤ e2 := by
    intro f g hfg; subst hfg; intros; rfl
  have hkU : ∀ i : Fin (r + 1), ψ.appTop (A.kummerUnitU i : Γ(A.U, ⊤)) =
      ((jP ≫ p).appLE (V.ι ⁻¹ᵁ A.opens) ⊤ hle)
        (V.ι.app A.opens (A.kummerUnit i : Γ(Arrangement.ProjSpace K t, A.opens))) := by
    intro i
    have hA : (⊤ : A.U.Opens) ≤ A.ι ⁻¹ᵁ A.opens := fun q _ => q.2
    have h1 : (A.kummerUnitU i : Γ(A.U, ⊤)) =
        A.ι.appLE A.opens ⊤ hA (A.kummerUnit i : Γ(Arrangement.ProjSpace K t, A.opens)) := rfl
    have h3 := congr($(Scheme.Hom.appLE_comp_appLE ψ A.ι A.opens ⊤ ⊤ hA
      (fun p _ => trivial)) (A.kummerUnit i : Γ(Arrangement.ProjSpace K t, A.opens)))
    have h5 := congr($(Scheme.Hom.appLE_comp_appLE (jP ≫ p) V.ι A.opens (V.ι ⁻¹ᵁ A.opens) ⊤
      le_rfl hle) (A.kummerUnit i : Γ(Arrangement.ProjSpace K t, A.opens)))
    have h4 := happLE e (fun q _ => (ψ.base q).2) hle'
    rw [h1]
    have eT : ψ.appTop = ψ.appLE ⊤ ⊤ (fun _ _ => trivial) := Scheme.Hom.app_eq_appLE _
    have eV : V.ι.app A.opens = V.ι.appLE A.opens (V.ι ⁻¹ᵁ A.opens) le_rfl :=
      Scheme.Hom.app_eq_appLE _
    rw [eT, eV]
    exact h3.trans ((congrArg (fun F => F (A.kummerUnit i : Γ(Arrangement.ProjSpace K t,
      A.opens))) h4).trans h5.symm)
  let W : V.toScheme.Opens := V.ι ⁻¹ᵁ A.opens
  let ρ := (jP ≫ p).appLE W ⊤ hle
  have hρu : ∀ w : Γ(V.toScheme, ⊤),
      ρ (V.toScheme.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op w) =
        jP.appTop (p.appTop w) := by
    intro w
    have h1 := congrArg (fun F => F w) (Scheme.Hom.map_appLE (jP ≫ p) (U := W) (V := ⊤) hle
      (homOfLE (le_top : W ≤ ⊤)).op)
    have h2 := congrArg (fun F => F w) (Scheme.Hom.app_eq_appLE (jP ≫ p) (U := ⊤))
    exact h1.trans h2.symm
  let yk : Fin n → Γ(P, ⊤)ˣ := fun k => Units.map ρ.hom.toMonoidHom (xk k)
  have hyk : ∀ k, (yk k : Γ(P, ⊤)) =
      jP.appTop (p.appTop (φ.appTop (AffineSpace.coord (Spec (.of K)) ⟨Fin.castLE hI k⟩))) := by
    intro k
    have := hxk k
    show ρ (xk k : Γ(V.toScheme, W)) = _
    rw [this]
    exact hρu _
  obtain ⟨d, hd⟩ := prod_zpow_eq_prod_mul_sq yk (fun k => A.exponent (ι k))
    (fun k => A.odd_exponent _)
  have hprod : ρ ((∏ k, xk k ^ A.exponent (ι k) : Γ(V.toScheme, W)ˣ) : Γ(V.toScheme, W)) =
      ((∏ k, yk k ^ A.exponent (ι k) : Γ(P, ⊤)ˣ) : Γ(P, ⊤)) := by
    have : (∏ k, yk k ^ A.exponent (ι k) : Γ(P, ⊤)ˣ) =
        Units.map ρ.hom.toMonoidHom (∏ k, xk k ^ A.exponent (ι k)) := by
      rw [map_prod]
      exact Finset.prod_congr rfl fun k _ =>
        (map_zpow (Units.map ρ.hom.toMonoidHom) (xk k) (A.exponent (ι k))).symm
    rw [this]; rfl
  have hRHS : (b ≫ (prodMap K n ∣_ Stacks.EtaleCohomology.Purity.punctured K) ≫
      (Stacks.EtaleCohomology.Purity.punctured K).ι).appTop
        (Stacks.EtaleCohomology.Purity.coordinate K) = ((∏ k, yk k : Γ(P, ⊤)ˣ) : Γ(P, ⊤)) := by
    have e2 : b ≫ (prodMap K n ∣_ Stacks.EtaleCohomology.Purity.punctured K) ≫
        (Stacks.EtaleCohomology.Purity.punctured K).ι =
        (jP ≫ p) ≫ φ ≫ π ≫ prodMap K n := by
      rw [morphismRestrict_ι, ← Category.assoc, ← sq2.w]
      simp [h]
    have hpm : π.appTop ((prodMap K n).appTop (Stacks.EtaleCohomology.Purity.coordinate K)) =
        ∏ k : Fin n, AffineSpace.coord (Spec (.of K)) ⟨Fin.castLE hI k⟩ := by
      unfold prodMap Stacks.EtaleCohomology.Purity.coordinate
      rw [AffineSpace.homOfVector_appTop_coord, map_prod]
      exact Finset.prod_congr rfl fun k _ =>
        AffineSpace.reindex_appTop_coord i (Spec (.of K)) (ULift.up k)
    rw [e2, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    rw [hpm, Units.coe_prod]
    simp only [map_prod]
    exact Finset.prod_congr rfl fun k _ => (hyk k).symm
  have hθu : (jP ≫ p).appTop (u : Γ(V.toScheme, ⊤)) = (jP.appTop (s : Γ(X, ⊤))) ^ 2 := by
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, ← hs, map_pow]
  refine ⟨Units.map ψ.appTop.hom.toMonoidHom c0 * d * Units.map jP.appTop.hom.toMonoidHom s, ?_⟩
  rw [hc0, hRHS, map_mul, map_pow, hkU i0', hku, map_mul, hρu, ← hs, map_pow, hprod, hd]
  simp only [Units.val_mul, Units.coe_map, Units.val_pow_eq_pow_val, MonoidHom.coe_coe]
  have key : ∀ X D C S : Γ(P, ⊤), X * D ^ 2 * S ^ 2 * C ^ 2 = X * (C * D * S) ^ 2 := by
    intros; ring
  exact key _ _ _ _

omit hℓ2 hℓK in
/-- For the cover `y² = g` of `U` with `π_*Λ ≅ Λ ⊞ L`, the
`(-1)`-part `coker (Λ → π_*π⁻¹Λ)` is isomorphic to `L` (`U` is connected so `End Λ` is the field
`ℤ/ℓ`; cancellation of the rank-one summand `Λ` from `Λ ⊞ L ≅ Λ ⊞ coker`, the splitting coming from
the trace retraction `exists_retraction_unit_kummerCoverHom`). -/
theorem nonempty_cokernel_unit_iso_of_cover (hℓ2 : ℓ ≠ 2) (g : Γ(A.U, ⊤)ˣ)
    (h2 : IsUnit (2 : Γ(A.U, ⊤)))
    (hL : Nonempty ((etaleModuleDirectImage.{u, 0} (ZMod ℓ) (A.kummerCoverHom g)).obj
        (ExtensionTorsor.unitSheaf (X := Spec (.of (ChowlaDraft.QuadraticCover.Ring (g : Γ(A.U, ⊤))))) ℓ) ≅
      ExtensionTorsor.unitSheaf (X := A.U) ℓ ⊞ L)) :
    Nonempty (Limits.cokernel
      ((etaleModuleInverseImageAdj.{u, 0} (ZMod ℓ) (A.kummerCoverHom g)).unit.app
        (ExtensionTorsor.unitSheaf (X := A.U) ℓ)) ≅ L) := by
  obtain ⟨e⟩ := hL
  let Λ := ExtensionTorsor.unitSheaf (X := A.U) ℓ
  let un := (etaleModuleInverseImageAdj.{u, 0} (ZMod ℓ) (A.kummerCoverHom g)).unit.app Λ
  obtain ⟨ρ, hρ⟩ : ∃ ρ : (etaleModuleDirectImage.{u, 0} (ZMod ℓ) (A.kummerCoverHom g)).obj
        ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) (A.kummerCoverHom g)).obj Λ) ⟶ Λ,
      un ≫ ρ = 𝟙 _ := by
    have hfin : IsFinite (A.kummerCoverHom g) := by
      unfold GenPosArrangement.kummerCoverHom
      have := ChowlaDraft.QuadraticCover.isFinite_coverHom (G := (g : Γ(A.U, ⊤)))
      infer_instance
    have het : Etale (A.kummerCoverHom g) := by
      unfold GenPosArrangement.kummerCoverHom
      have := ChowlaDraft.QuadraticCover.etale_coverHom h2 g.isUnit
      infer_instance
    haveI := A.isFiniteLocallyFreeOfRank_kummerCoverHom g
    haveI : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
    have h2ℓ : IsUnit (((2 : ℕ)) : ZMod ℓ) := by
      refine IsUnit.mk0 _ ?_
      intro h
      rw [ZMod.natCast_eq_zero_iff] at h
      have := (Nat.prime_dvd_prime_iff_eq (Fact.out : ℓ.Prime) Nat.prime_two).1 h
      exact hℓ2 this
    exact exists_retraction_unit_of_isFiniteLocallyFreeOfRank (A.kummerCoverHom g) 2 ℓ
      (by norm_num) h2ℓ _
  let S : ShortComplex (EtaleModules.{u, 0} (ZMod ℓ) A.U) :=
    ShortComplex.mk un (Limits.cokernel.π un) (Limits.cokernel.condition un)
  have hS : S.Exact := ShortComplex.exact_cokernel un
  haveI : Epi S.g := inferInstanceAs (Epi (Limits.cokernel.π un))
  let sp := ShortComplex.Splitting.ofExactOfRetraction S hS ρ hρ inferInstance
  let e2 : (etaleModuleDirectImage.{u, 0} (ZMod ℓ) (A.kummerCoverHom g)).obj
        (ExtensionTorsor.unitSheaf (X := Spec (.of (ChowlaDraft.QuadraticCover.Ring
          (g : Γ(A.U, ⊤))))) ℓ) ≅ Λ ⊞ Limits.cokernel un :=
    (etaleModuleDirectImage.{u, 0} (ZMod ℓ) (A.kummerCoverHom g)).mapIso
      (unitSheafInverseImageIso (ℓ := ℓ) (A.kummerCoverHom g)).symm ≪≫ sp.isoBinaryBiproduct
  haveI : IrreducibleSpace A.U := inferInstance
  haveI : ConnectedSpace A.U := IrreducibleSpace.connectedSpace _
  have hcard : Nat.card (OldEnd Λ) = ℓ := by
    show Nat.card (Λ ⟶ Λ) = ℓ
    rw [Stacks.EtaleCohomology.ExtensionTorsor.natCard_hom_unitSheaf_unitSheaf,
      Stacks.EtaleCohomology.ExtensionTorsor.natCard_locallyConstant_of_connectedSpace,
      Nat.card_zmod]
  have hA : ∀ f : Λ ⟶ Λ, f = 0 ∨ IsIso f := by
    intro f
    have hfin : Finite (OldEnd Λ) :=
      Nat.finite_of_card_ne_zero (by rw [hcard]; exact (Fact.out : ℓ.Prime).ne_zero)
    haveI := Fintype.ofFinite (OldEnd Λ)
    have hc : Fintype.card (OldEnd Λ) = ℓ := by
      rw [← Nat.card_eq_fintype_card]; exact hcard
    let r := (ZMod.ringEquivOfPrime (OldEnd Λ) (Fact.out : ℓ.Prime) hc).symm
    let f' : OldEnd Λ := f
    by_cases h0 : f' = 0
    · exact Or.inl h0
    · right
      have : IsUnit (r f') := by
        refine IsUnit.mk0 _ ?_
        intro h
        exact h0 (r.injective (by simpa using h))
      have hu : IsUnit f' := (MulEquiv.isUnit_map r.toMulEquiv).1 this
      exact (ChowlaDraft.OldEnd.isUnit_iff_isIso f').1 hu
  obtain ⟨c⟩ := ChowlaDraft.nonempty_iso_of_biprod_iso hA (e.symm ≪≫ e2 : Λ ⊞ L ≅ Λ ⊞ Limits.cokernel un)
  exact ⟨c.symm⟩

omit hℓ2 hℓK in
/-- **General form of the quadratic Kummer splitting on abelian sheaves.** For a finite étale
cover `π : T ⟶ X` of constant degree `2` and `ℓ ≠ 2`, the abelian sheaf `π_* ℤ/ℓ` splits as
`ℤ/ℓ ⊞ forget (coker (Λ ⟶ π_* π⁻¹ Λ))`: the splitting of the unit comes from the trace retraction
(`exists_retraction_unit_of_isFiniteLocallyFreeOfRank`), then `forget` is additive and commutes
with `π_*` and with the constant sheaf. -/
theorem nonempty_pushforward_constZMod_iso_biprod_forget_cokernel_unit
    {X T : Scheme.{u}} (π : T ⟶ X) [IsFinite π] [Etale π]
    [Stacks.Morphisms.IsFiniteLocallyFreeOfRank π 2] (hℓ2 : ℓ ≠ 2) :
    Nonempty ((smallEtalePushforwardAb π).obj (constZMod T ℓ) ≅
      constZMod X ℓ ⊞ (etaleModuleForgetAb.{u, 0} (ZMod ℓ) X).obj
        (Limits.cokernel ((etaleModuleInverseImageAdj.{u, 0} (ZMod ℓ) π).unit.app
          (ExtensionTorsor.unitSheaf (X := X) ℓ)))) := by
  haveI : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  have h2ℓ : IsUnit (((2 : ℕ)) : ZMod ℓ) := by
    refine IsUnit.mk0 _ ?_
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact hℓ2 ((Nat.prime_dvd_prime_iff_eq (Fact.out : ℓ.Prime) Nat.prime_two).1 h)
  let Λ := ExtensionTorsor.unitSheaf (X := X) ℓ
  let un := (etaleModuleInverseImageAdj.{u, 0} (ZMod ℓ) π).unit.app Λ
  obtain ⟨ρ, hρ⟩ := exists_retraction_unit_of_isFiniteLocallyFreeOfRank π 2 ℓ (by norm_num) h2ℓ Λ
  let S : ShortComplex (EtaleModules.{u, 0} (ZMod ℓ) X) :=
    ShortComplex.mk un (Limits.cokernel.π un) (Limits.cokernel.condition un)
  have hS : S.Exact := ShortComplex.exact_cokernel un
  haveI : Epi S.g := inferInstanceAs (Epi (Limits.cokernel.π un))
  let sp := ShortComplex.Splitting.ofExactOfRetraction S hS ρ hρ inferInstance
  let e2 : (etaleModuleDirectImage.{u, 0} (ZMod ℓ) π).obj
        (ExtensionTorsor.unitSheaf (X := T) ℓ) ≅ Λ ⊞ Limits.cokernel un :=
    (etaleModuleDirectImage.{u, 0} (ZMod ℓ) π).mapIso
      (unitSheafInverseImageIso (ℓ := ℓ) π).symm ≪≫ sp.isoBinaryBiproduct
  haveI : (etaleModuleForgetAb.{u, 0} (ZMod ℓ) X).Additive :=
    ⟨fun {_ _ _ _} => by
      ext U : 3
      exact (forget₂ (ModuleCat.{u + 1} (ZMod ℓ)) AddCommGrpCat.{u + 1}).map_add⟩
  haveI : PreservesBinaryBiproduct Λ (Limits.cokernel un)
      (etaleModuleForgetAb.{u, 0} (ZMod ℓ) X) :=
    Limits.preservesBinaryBiproduct_of_preservesBinaryProduct _
  let cst : ∀ Y : Scheme.{u}, (etaleModuleForgetAb.{u, 0} (ZMod ℓ) Y).obj
      (ExtensionTorsor.unitSheaf (X := Y) ℓ) ≅ constZMod Y ℓ := fun Y =>
    (Stacks.ModuleCatLift.constantSheafForget₂Iso.{u + 1} (ZMod ℓ) Y.smallEtaleTopology).app
      (ModuleCat.of (ZMod ℓ) (ULift.{u + 1} (ZMod ℓ)))
  refine ⟨(smallEtalePushforwardAb π).mapIso (cst T).symm ≪≫
    (etaleModuleDirectImageCompForgetIso.{u, 0} (ZMod ℓ) π).app
      (ExtensionTorsor.unitSheaf (X := T) ℓ) ≪≫
    (etaleModuleForgetAb.{u, 0} (ZMod ℓ) X).mapIso e2 ≪≫
    Functor.mapBiprod (etaleModuleForgetAb.{u, 0} (ZMod ℓ) X) _ _ ≪≫
    biprod.mapIso (cst X) (Iso.refl _)⟩

omit hℓ2 hℓK in
/-- The Kummer double cover `t ↦ t²` of `𝔾_m` is étale when `2` is a unit
in `K` (it is `Spec K[t^{±1}] → Spec K[s^{±1}]`, `s = t²`, standard étale: `K[s^±][t]/(t² - s)`
with derivative `2t` a unit). -/
theorem etale_kummerDoubleCover (h2K : IsUnit (2 : K)) : Etale (kummerDoubleCover K) :=
  etale_kummerDoubleCover' h2K

omit hℓ2 hℓK in
open ChowlaDraft.KummerSquare Stacks.EtaleCohomology.Purity in
/-- The Kummer double cover `t ↦ t²` of `𝔾_m` is finite locally free of
rank `2` (`K[t^±]` is free over `K[t^{±2}]` on `1, t`). -/
instance isFiniteLocallyFreeOfRank_kummerDoubleCover :
    Stacks.Morphisms.IsFiniteLocallyFreeOfRank (kummerDoubleCover K) 2 := by
  obtain ⟨e, he⟩ := exists_iso_kummerDoubleCover (K := K)
  haveI : Nonempty (squarePreimage K).toScheme :=
    ⟨(toSquarePre (𝟙 (Spec (.of K))) 1 isUnit_one).base (Classical.arbitrary _)⟩
  haveI : Nonempty (punctured K).toScheme := ⟨(kummerDoubleCover K).base (Classical.arbitrary _)⟩
  haveI : Nontrivial Γ((punctured K).toScheme, ⊤) := by
    have : Nonempty (PrimeSpectrum Γ((punctured K).toScheme, ⊤)) :=
      Nonempty.map (Scheme.isoSpec (punctured K).toScheme).hom.homeomorph.toFun inferInstance
    exact PrimeSpectrum.nonempty_iff_nontrivial.1 this
  rw [he]
  exact Stacks.Morphisms.isFiniteLocallyFreeOfRank_precomp e _
    (Stacks.Morphisms.isFiniteLocallyFreeOfRank_postcomp
      (Scheme.isoSpec (punctured K).toScheme).symm _ (isFiniteLocallyFreeOfRank_coverHom_two _))

omit hℓK in
/-- The `(-1)`-part `L₀ = coker (Λ ⟶ π_* π⁻¹ Λ)` of the Kummer
double cover `π : t ↦ t²` of `𝔾_m` is a quadratic Kummer sheaf (as an abelian sheaf): the splitting
comes from the trace retraction (`exists_retraction_unit_of_isFiniteLocallyFreeOfRank`), and
the identification of `forget` with `constZMod`/`π_*` on abelian sheaves
(`nonempty_pushforward_constZMod_iso_biprod_forget_cokernel_unit`). Needs `ℓ ≠ 2`, `2` a unit
in `K`. -/
theorem isQuadraticKummerSheaf_forget_cokernel_unit (h2K : IsUnit (2 : K)) :
    IsQuadraticKummerSheaf K ℓ
      ((etaleModuleForgetAb.{u, 0} (ZMod ℓ) (Stacks.EtaleCohomology.Purity.punctured K).toScheme).obj
        (Limits.cokernel ((etaleModuleInverseImageAdj.{u, 0} (ZMod ℓ) (kummerDoubleCover K)).unit.app
          (ExtensionTorsor.unitSheaf
            (X := (Stacks.EtaleCohomology.Purity.punctured K).toScheme) ℓ)))) := by
  haveI : IsFinite (kummerDoubleCover K) := inferInstanceAs (IsFinite (squareMap K ∣_ _))
  haveI := etale_kummerDoubleCover (K := K) h2K
  exact nonempty_pushforward_constZMod_iso_biprod_forget_cokernel_unit (ℓ := ℓ)
    (kummerDoubleCover K) hℓ2

omit hℓ2 hℓK in
/-- Let `α : P ⟶ U`, `β : P ⟶ 𝔾_m`, `c` a unit of
`Γ(P)` with `α^* g = β^*(t)·c²`.  Then the covers `y² = α^*g` and `s² = β^*t` of `P` are isomorphic
(`y = c s`), hence the inverse images of the `(-1)`-parts agree:
`α⁻¹ coker (Λ → π_{g*}π_g⁻¹Λ) ≅ β⁻¹ coker (Λ → π_{0*}π_0⁻¹Λ)`.  Proof: base change the covers
(`KummerBridge.nonempty_inverseImage_cokernel_unit_iso`), build the isomorphism of the pullback
covers over `P` by the functor of points, and use `KummerBridge.cokernelUnitIsoOfIsIso`. -/
theorem nonempty_inverseImage_cokernel_unit_iso_quadratic (g : Γ(A.U, ⊤)ˣ)
    (P : Scheme.{u}) (α : P ⟶ A.U)
    (β : P ⟶ (Stacks.EtaleCohomology.Purity.punctured K).toScheme) (c : Γ(P, ⊤)ˣ)
    (h : α.appTop (g : Γ(A.U, ⊤)) =
      (β ≫ (Stacks.EtaleCohomology.Purity.punctured K).ι).appTop
        (Stacks.EtaleCohomology.Purity.coordinate K) * (c : Γ(P, ⊤)) ^ 2) :
    Nonempty ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) α).obj
        (Limits.cokernel ((etaleModuleInverseImageAdj.{u, 0} (ZMod ℓ) (A.kummerCoverHom g)).unit.app
          (ExtensionTorsor.unitSheaf (X := A.U) ℓ))) ≅
      (etaleModuleInverseImage.{u, 0} (ZMod ℓ) β).obj
        (Limits.cokernel ((etaleModuleInverseImageAdj.{u, 0} (ZMod ℓ) (kummerDoubleCover K)).unit.app
          (ExtensionTorsor.unitSheaf
            (X := (Stacks.EtaleCohomology.Purity.punctured K).toScheme) ℓ)))) :=
  KummerSquare.nonempty_inverseImage_cokernel_unit_iso_quadratic A g α β c h ℓ

omit hℓK in
/-- **(Sheaf part of)** If `π_* Λ ≅ Λ ⊞ L` for the cover `y² = g` of `U`, then there
is a quadratic Kummer sheaf `L₀` on `𝔾_m` such that for every `α : P ⟶ U`, `β : P ⟶ 𝔾_m` with
`α^* g = β^*(t)·c²` (`c` a unit), `α^* L ≅ β^* L₀`.

Proof: `L ≅ coker (unit)` (`nonempty_cokernel_unit_iso_of_cover`); take `L₀` the `(-1)`-part of
the cover `t ↦ t²` of `𝔾_m` (`isQuadraticKummerSheaf_forget_cokernel_unit`), compare the two
base-changed covers (`nonempty_inverseImage_cokernel_unit_iso_quadratic`) and commute `forget` with
inverse images. -/
theorem exists_quadraticKummer_pullback_iso (i0 : Fin (r + 1)) (h2 : IsUnit (2 : Γ(A.U, ⊤)))
    (hL : Nonempty ((etaleModuleDirectImage.{u, 0} (ZMod ℓ)
        (A.kummerCoverHom (A.kummerUnitU i0))).obj
      (ExtensionTorsor.unitSheaf (X := Spec (.of (ChowlaDraft.QuadraticCover.Ring
        (A.kummerUnitU i0 : Γ(A.U, ⊤))))) ℓ) ≅
      ExtensionTorsor.unitSheaf (X := A.U) ℓ ⊞ L)) :
    ∃ L₀ : Sheaf (Stacks.EtaleCohomology.Purity.punctured K).toScheme.smallEtaleTopology
        AddCommGrpCat.{u + 1},
      IsQuadraticKummerSheaf K ℓ L₀ ∧
      ∀ (P : Scheme.{u}) (α : P ⟶ A.U)
        (β : P ⟶ (Stacks.EtaleCohomology.Purity.punctured K).toScheme) (c : Γ(P, ⊤)ˣ),
        α.appTop (A.kummerUnitU i0 : Γ(A.U, ⊤)) =
          (β ≫ (Stacks.EtaleCohomology.Purity.punctured K).ι).appTop
            (Stacks.EtaleCohomology.Purity.coordinate K) * (c : Γ(P, ⊤)) ^ 2 →
        Nonempty ((smallEtalePullbackAb α).obj
            ((etaleModuleForgetAb.{u, 0} (ZMod ℓ) A.U).obj L) ≅
          (smallEtalePullbackAb β).obj L₀) := by
  have h2K : IsUnit (2 : K) := by
    haveI : Nonempty A.U := (A.nonempty_opensOf Finset.univ).to_subtype
    haveI : Nontrivial Γ(A.U, ⊤) := by
      have : Nonempty (PrimeSpectrum Γ(A.U, ⊤)) :=
        Nonempty.map (Scheme.isoSpec A.U).hom.homeomorph.toFun inferInstance
      exact PrimeSpectrum.nonempty_iff_nontrivial.1 this
    by_contra hK
    have hc : (2 : K) = 0 := by
      by_contra hne
      exact hK (IsUnit.mk0 _ hne)
    let φ : K →+* Γ(A.U, ⊤) :=
      (A.toSpec.appTop.hom).comp (Scheme.ΓSpecIso (.of K)).inv.hom
    have h0 : (2 : Γ(A.U, ⊤)) = 0 := by
      have h := congrArg φ hc
      rwa [map_ofNat, map_zero] at h
    rw [h0] at h2
    exact not_isUnit_zero h2
  refine ⟨_, isQuadraticKummerSheaf_forget_cokernel_unit (ℓ := ℓ) hℓ2 h2K, ?_⟩
  intro P α β c hc
  obtain ⟨e₀⟩ := A.nonempty_cokernel_unit_iso_of_cover (ℓ := ℓ) hℓ2 _ h2 hL
  obtain ⟨e₁⟩ := A.nonempty_inverseImage_cokernel_unit_iso_quadratic (ℓ := ℓ) (A.kummerUnitU i0)
    P α β c hc
  let C₀ := Limits.cokernel ((etaleModuleInverseImageAdj.{u, 0} (ZMod ℓ) (kummerDoubleCover K)).unit.app
    (ExtensionTorsor.unitSheaf (X := (Stacks.EtaleCohomology.Purity.punctured K).toScheme) ℓ))
  let i1 : (smallEtalePullbackAb α).obj ((etaleModuleForgetAb.{u, 0} (ZMod ℓ) A.U).obj L) ≅
      (etaleModuleForgetAb.{u, 0} (ZMod ℓ) P).obj ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) α).obj L) :=
    (smallEtalePullbackAbIsoInverseImage α).app _ ≪≫
      (etaleModuleUnderlyingAbelianInverseImageIso (ZMod ℓ) α).app L
  let i2 : (smallEtalePullbackAb β).obj ((etaleModuleForgetAb.{u, 0} (ZMod ℓ)
        (Stacks.EtaleCohomology.Purity.punctured K).toScheme).obj C₀) ≅
      (etaleModuleForgetAb.{u, 0} (ZMod ℓ) P).obj ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) β).obj C₀) :=
    (smallEtalePullbackAbIsoInverseImage β).app _ ≪≫
      (etaleModuleUnderlyingAbelianInverseImageIso (ZMod ℓ) β).app C₀
  exact ⟨i1 ≪≫ (etaleModuleForgetAb.{u, 0} (ZMod ℓ) P).mapIso
      ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) α).mapIso e₀.symm ≪≫ e₁) ≪≫ i2.symm⟩

omit hℓK in
/-- **(étale-local model of the Kummer sheaf)** Near a boundary point
`x`, after a smooth cover `p : X ⟶ V` of a neighbourhood `V ∋ x` that is surjective on geometric
points (the double cover `s² = u` of the unit `u` of `exists_localCoordinates`, finite étale), there
is a smooth map `h : X ⟶ 𝔸^m` (`m = |boundaryIdx x|`; the first `m` coordinates of `φ ∘ p`) such
that, writing `P` for the pullback of `A.ι ∣_ V : V ∩ U ⟶ V` along `p` (equivalently of
`{∏ x_k ≠ 0} ⟶ 𝔸^m` along `h`), the pullback of `L|_{V ∩ U}` to `P` is `(∏ x_k)^* L₀` for a
quadratic Kummer sheaf `L₀` on `𝔾_m`.  Assembled from `exists_smoothKummerModel_geom` and
`exists_quadraticKummer_pullback_iso`. -/
theorem exists_smoothKummerModel {i0 : Fin (r + 1)} (h2 : IsUnit (2 : Γ(A.U, ⊤)))
    (hL : Nonempty ((etaleModuleDirectImage.{u, 0} (ZMod ℓ)
        (A.kummerCoverHom (A.kummerUnitU i0))).obj
      (ExtensionTorsor.unitSheaf (X := Spec (.of (ChowlaDraft.QuadraticCover.Ring
        (A.kummerUnitU i0 : Γ(A.U, ⊤))))) ℓ) ≅
      ExtensionTorsor.unitSheaf (X := A.U) ℓ ⊞ L))
    (x : Arrangement.ProjSpace K t) (hx : x ∉ Set.range A.ι.base)
    (hI : (A.boundaryIdx x).card ≤ t) :
    ∃ V : (Arrangement.ProjSpace K t).Opens, x ∈ V ∧ ∃ (m : ℕ) (X : Scheme.{u})
      (p : X ⟶ V.toScheme) (_ : Smooth p)
      (h : X ⟶ 𝔸(ULift.{u} (Fin m); Spec (.of K))) (_ : Smooth h)
      (P : Scheme.{u}) (jP : P ⟶ X) (a : P ⟶ (A.ι ⁻¹ᵁ V).toScheme)
      (b : P ⟶ (prodMap K m ⁻¹ᵁ Stacks.EtaleCohomology.Purity.punctured K).toScheme)
      (L₀ : Sheaf (Stacks.EtaleCohomology.Purity.punctured K).toScheme.smallEtaleTopology
        AddCommGrpCat.{u + 1}),
      IsQuadraticKummerSheaf K ℓ L₀ ∧
      (∀ {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ V.toScheme),
        ∃ z' : Spec (.of Ω) ⟶ X, z' ≫ p = z) ∧
      IsPullback jP a p (A.ι ∣_ V) ∧
      IsPullback jP b h (prodMap K m ⁻¹ᵁ Stacks.EtaleCohomology.Purity.punctured K).ι ∧
      Nonempty ((smallEtalePullbackAb a).obj ((smallEtalePullbackAb (A.ι ⁻¹ᵁ V).ι).obj
          ((etaleModuleForgetAb.{u, 0} (ZMod ℓ) A.U).obj L)) ≅
        (smallEtalePullbackAb b).obj ((smallEtalePullbackAb
          (prodMap K m ∣_ Stacks.EtaleCohomology.Purity.punctured K)).obj L₀)) := by
  obtain ⟨L₀, hL₀, hiso⟩ := A.exists_quadraticKummer_pullback_iso (ℓ := ℓ) (K := K) hℓ2 i0 h2 hL
  obtain ⟨V, hxV, m, X, p, hp, h, hh, P, jP, a, b, hlift, sq1, sq2, c, hc⟩ :=
    A.exists_smoothKummerModel_geom i0 h2 x hx hI
  obtain ⟨e⟩ := hiso P (a ≫ (A.ι ⁻¹ᵁ V).ι)
    (b ≫ (prodMap K m ∣_ Stacks.EtaleCohomology.Purity.punctured K)) c hc
  exact ⟨V, hxV, m, X, p, hp, h, hh, P, jP, a, b, L₀, hL₀, hlift, sq1, sq2,
    ⟨((smallEtalePullbackAbComp' a (A.ι ⁻¹ᵁ V).ι _ rfl).app _) ≪≫ e ≪≫
      ((smallEtalePullbackAbComp' b (prodMap K m ∣_ Stacks.EtaleCohomology.Purity.punctured K)
        _ rfl).app _).symm⟩⟩
end GenPosArrangement

end ChowlaDraft
