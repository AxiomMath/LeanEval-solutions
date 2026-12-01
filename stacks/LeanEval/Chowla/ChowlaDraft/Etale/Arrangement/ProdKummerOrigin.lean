module

public import LeanEval.Chowla.ChowlaDraft.Etale.Arrangement.Step1Concrete
public import LeanEval.Chowla.ChowlaDraft.Etale.Arrangement.InitOpenKunneth

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Künneth step at the origin for `∏ x_i` Kummer sheaves
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology

namespace ChowlaDraft

attribute [local instance] HasDerivedCategory.standard etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits CategoryTheory.Limits.comp_preservesFiniteLimits
  CategoryTheory.Limits.comp_preservesFiniteColimits

section ProdKummer

open Stacks.EtaleCohomology.Purity

/-- **Künneth for `Rj_*` at the origin, `n + 1 ≥ 2` coordinates**, from the case of `n ≥ 1`
coordinates (`horigin`).  Assembly: `j = g ≫ V.ι`, Leray
(`nonempty_rightDerived_comp_initOpen`), then the Künneth step
`isZero_stalk_rightDerived_initOpen_pushforward_origin`. -/
theorem stalkVanishing_prodKummer_origin_succ (K : Type u) [Field K] [IsSepClosed K]
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : K)) (hodd : Odd ℓ) (h2K : IsUnit (2 : K)) (n : ℕ)
    {L₀ : Sheaf (punctured K).toScheme.smallEtaleTopology AddCommGrpCat.{u + 1}}
    (hL₀ : IsQuadraticKummerSheaf K ℓ L₀)
    (horigin : ∀ (q : ℕ) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
      (z : Spec (.of Ω) ⟶ 𝔸(ULift.{u} (Fin n); Spec (.of K))),
      (∀ i, Set.range (z ≫ coordMap K n i).base ⊆ ((punctured K : Set (affineLine K)))ᶜ) →
      IsZero ((smallEtaleStalkAb z).obj
        (((smallEtalePushforwardAb (prodMap K n ⁻¹ᵁ punctured K).ι).rightDerived q).obj
          ((smallEtalePullbackAb (prodMap K n ∣_ punctured K)).obj L₀))))
    (q : ℕ) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (z : Spec (.of Ω) ⟶ 𝔸(ULift.{u} (Fin (n + 1)); Spec (.of K)))
    (hz : ∀ i, Set.range (z ≫ coordMap K (n + 1) i).base ⊆ ((punctured K : Set (affineLine K)))ᶜ) :
    IsZero ((smallEtaleStalkAb z).obj
      (((smallEtalePushforwardAb (prodMap K (n + 1) ⁻¹ᵁ punctured K).ι).rightDerived q).obj
        ((smallEtalePullbackAb (prodMap K (n + 1) ∣_ punctured K)).obj L₀))) := by
  have hℓ0 : 0 < ℓ := (Fact.out : ℓ.Prime).pos
  refine isZero_stalk_rightDerived_prodMap_of_initOpen K n q z ?_
  obtain ⟨e⟩ := nonempty_rightDerived_comp_initOpen K n hℓ0 hℓ hodd hL₀ q
  exact (isZero_stalk_rightDerived_initOpen_pushforward_origin K hℓ hodd h2K n hL₀ horigin q
    z hz).of_iso ((smallEtaleStalkAb z).mapIso e)

/-- A geometric point of `𝔸^k` has `i`-th coordinate in `𝔾_m` iff `z^* x_i` is a unit. -/
theorem coordMap_mem_punctured_iff (K : Type u) [Field K] (k : ℕ) (i : Fin k) {Ω : Type u}
    [Field Ω] (z : Spec (.of Ω) ⟶ 𝔸(ULift.{u} (Fin k); Spec (.of K))) (p : Spec (.of Ω)) :
    (z ≫ coordMap K k i).base p ∈ punctured K ↔
      IsUnit (z.appTop (AffineSpace.coord (Spec (.of K)) (ULift.up i))) := by
  rw [mem_basicOpen_iff_isUnit_appTop, Scheme.Hom.comp_appTop]
  show IsUnit (z.appTop ((coordMap K k i).appTop (coordinate K))) ↔ _
  rw [coordMap_appTop_coordinate]

/-- A geometric point of `𝔸^m` lies in `∏ x_i ≠ 0` iff `∏ z^* x_i` is a unit. -/
theorem prodMap_mem_punctured_iff (K : Type u) [Field K] (m : ℕ) {Ω : Type u}
    [Field Ω] (z : Spec (.of Ω) ⟶ 𝔸(ULift.{u} (Fin m); Spec (.of K))) (p : Spec (.of Ω)) :
    (z ≫ prodMap K m).base p ∈ punctured K ↔
      IsUnit (∏ k : Fin m, z.appTop (AffineSpace.coord (Spec (.of K)) (ULift.up k))) := by
  rw [mem_basicOpen_iff_isUnit_appTop, Scheme.Hom.comp_appTop]
  show IsUnit (z.appTop ((prodMap K m).appTop (coordinate K))) ↔ _
  rw [prodMap_appTop_coordinate, map_prod]

example (K : Type u) [Field K] (m : ℕ) : QuasiCompact (prodMap K m ⁻¹ᵁ punctured K).ι := inferInstance
example (K : Type u) [Field K] (m : ℕ) : QuasiSeparated (prodMap K m ⁻¹ᵁ punctured K).ι := inferInstance

/-- **(Künneth for `Rj_*` at the origin.)**  For `k ≥ 1`, the stalk at the
origin of `𝔸^k` (a geometric point all of whose coordinates vanish) of every `R^q j_* L'`,
`L' = (∏ x_i)^* L₀`, vanishes.  For `k = 1` this is the smooth case
(`isZero_stalk_rightDerived_pullback_of_isQuadraticKummerSheaf`, `prodMap K 1 = 𝟙`); for `k ≥ 2`
see `stalkVanishing_prodKummer_origin_succ`. -/
theorem stalkVanishing_prodKummer_origin (K : Type u) [Field K] [IsSepClosed K] {ℓ : ℕ}
    [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : K)) (hodd : Odd ℓ) (h2K : IsUnit (2 : K)) (k : ℕ)
    (hk : 1 ≤ k)
    {L₀ : Sheaf (punctured K).toScheme.smallEtaleTopology AddCommGrpCat.{u + 1}}
    (hL₀ : IsQuadraticKummerSheaf K ℓ L₀) (q : ℕ) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (z : Spec (.of Ω) ⟶ 𝔸(ULift.{u} (Fin k); Spec (.of K)))
    (hz : ∀ i, Set.range (z ≫ coordMap K k i).base ⊆ ((punctured K : Set (affineLine K)))ᶜ) :
    IsZero ((smallEtaleStalkAb z).obj
      (((smallEtalePushforwardAb (prodMap K k ⁻¹ᵁ punctured K).ι).rightDerived q).obj
        ((smallEtalePullbackAb (prodMap K k ∣_ punctured K)).obj L₀))) := by
  have hℓ0 : 0 < ℓ := (Fact.out : ℓ.Prime).pos
  induction k, hk using Nat.le_induction generalizing q Ω with
  | base =>
    have hsm : Smooth (prodMap K 1) := by rw [prodMap_one]; infer_instance
    have := isZero_stalk_rightDerived_pullback_of_isQuadraticKummerSheaf hℓ0 hℓ hodd
      (prodMap K 1) hL₀ q z (by
        have h0 := hz 0
        have : coordMap K 1 0 = prodMap K 1 := by
          refine AffineSpace.hom_ext ?_ fun i => ?_
          · simp [prodMap, coordMap]
          · obtain ⟨i⟩ := i
            simp [prodMap, coordMap, Fin.fin_one_eq_zero i]
        rwa [this] at h0)
    exact this
  | succ n hn ih =>
    exact stalkVanishing_prodKummer_origin_succ K hℓ hodd h2K n hL₀
      (fun q _ _ _ z hz => ih q z hz) q z hz

/-- The pullback of a quadratic Kummer sheaf `L₀` on `𝔾ₘ` to `{∏ xₖ ≠ 0} ⊆ 𝔸ᵐ` has torsion orders
invertible on `𝔸ᵐ` when `ℓ` is a unit in `K`. -/
theorem hasTorsionOrdersInvertibleOn_prodKummer (K : Type u) [Field K] {ℓ : ℕ} (hℓ0 : 0 < ℓ)
    (hℓ : IsUnit (ℓ : K)) (m : ℕ)
    {L₀ : Sheaf (punctured K).toScheme.smallEtaleTopology AddCommGrpCat.{u + 1}}
    (hL₀ : IsQuadraticKummerSheaf K ℓ L₀) :
    HasTorsionOrdersInvertibleOn (𝔸(ULift.{u} (Fin m); Spec (.of K)))
      ((smallEtalePullbackAb (prodMap K m ∣_ punctured K)).obj L₀) := by
  have hu : IsUnit (ℓ : Γ(𝔸(ULift.{u} (Fin m); Spec (.of K)), ⊤)) := by
    have := hℓ.map ((𝔸(ULift.{u} (Fin m); Spec (.of K)) ↘ Spec (.of K)).appTop.hom.comp
      (Scheme.ΓSpecIso (.of K)).inv.hom)
    simpa using this
  have h2 := nsmul_id_of_isQuadraticKummerSheaf hL₀
  intro V x
  refine ⟨⊤, GrothendieckTopology.top_mem _ _, fun W f _ => ⟨ℓ, ⟨hℓ0, hu⟩, ?_⟩⟩
  have hz := zsmul_eq_zero_of_additive (smallEtalePullbackAb (prodMap K m ∣_ punctured K))
    L₀ (ℓ : ℤ) ((Stacks.Cohomology.ZModSheaf.zsmul_id_eq_zero_iff _ _).1 (by
      rw [natCast_zsmul]; exact h2))
  have hx : ℓ • x = 0 := by simpa using hz (Opposite.op V) x
  rw [← map_nsmul, hx, map_zero]

/-- The projection `𝔸^m → 𝔸^k` onto the coordinates `e`, composed with the `τ`-map on
`D(∏_R x_i)`, where `R` is the complement of the range of `e`. -/
noncomputable def prodKummerPhi (K : Type u) [Field K] {m k : ℕ} (e : Fin k → Fin m) (j0 : Fin k)
    (R : Finset (ULift.{u} (Fin m))) :
    (tauV K R).toScheme ⟶ 𝔸(ULift.{u} (Fin k); Spec (.of K)) :=
  tauHom K (ULift.up (e j0)) R (((isUnit_tauProd K R).unit :
      Γ((tauV K R).toScheme, ⊤)ˣ) : Γ((tauV K R).toScheme, ⊤)) ≫
    AffineSpace.reindex (n := ULift.{u} (Fin m)) (m := ULift.{u} (Fin k))
      (fun j => ⟨e j.down⟩) (Spec (.of K))

/-- Compatibility of the reindexing morphism `prodKummerPhi` (embedding the `k` chosen coordinates
into `𝔸ᵐ` and fixing the remaining ones) with the product-of-coordinates maps: the square
`τ ≫ ∏ₘ = φ ≫ ∏ₖ` commutes. -/
theorem prodKummerPhi_comm (K : Type u) [Field K] {m k : ℕ} (e : Fin k → Fin m)
    (he : Function.Injective e) (j0 : Fin k) (R : Finset (ULift.{u} (Fin m)))
    (hR : ∀ x, x ∈ R ↔ x ∉ Set.range (fun j : Fin k => (ULift.up (e j) : ULift.{u} (Fin m)))) :
    (tauV K R).ι ≫ prodMap K m = prodKummerPhi K e j0 R ≫ prodMap K k := by
  classical
  refine AffineSpace.hom_ext ?_ fun i => ?_
  · simp only [Category.assoc, prodKummerPhi, prodMap, AffineSpace.homOfVector_over,
      AffineSpace.reindex_over]
    rw [tauHom, AffineSpace.homOfVector_over]
  · obtain ⟨i, hi⟩ := i
    have hi0 : i = 0 := by omega
    subst hi0
    have hR' : R = (Finset.univ.image (fun j : Fin k => (ULift.up (e j) : ULift.{u} (Fin m))))ᶜ := by
      ext x; simp [hR]
    change (tauV K R).ι.appTop ((prodMap K m).appTop (coordinate K)) =
      (prodKummerPhi K e j0 R).appTop ((prodMap K k).appTop (coordinate K))
    rw [prodMap_appTop_coordinate, prodMap_appTop_coordinate, prodKummerPhi, map_prod]
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, map_prod, map_prod]
    simp only [AffineSpace.reindex_appTop_coord, tauHom_appTop_coord]
    have hL : ∏ x : Fin m, (tauV K R).ι.appTop (AffineSpace.coord (Spec (.of K)) (ULift.up x)) =
        ∏ x : ULift.{u} (Fin m), tauCoord K R x :=
      Equiv.prod_comp (Equiv.ulift.symm : Fin m ≃ ULift.{u} (Fin m)) (tauCoord K R)
    rw [hL, ← Finset.prod_mul_prod_compl
      (Finset.univ.image (fun j : Fin k => (ULift.up (e j) : ULift.{u} (Fin m)))),
      Finset.prod_image (fun a _ b _ h => he (ULift.up.inj h)), ← hR', Finset.prod_mul_distrib]
    have hRU : ∏ x ∈ R, tauCoord K R x = ((isUnit_tauProd K R).unit :
        Γ((tauV K R).toScheme, ⊤)ˣ) := by
      rw [IsUnit.unit_spec, prodCoord, map_prod]; rfl
    have hite : ∏ l : Fin k, (if (ULift.up (e l) : ULift.{u} (Fin m)) = ULift.up (e j0) then
        (((isUnit_tauProd K R).unit : Γ((tauV K R).toScheme, ⊤)ˣ) :
          Γ((tauV K R).toScheme, ⊤)) else 1) = ((isUnit_tauProd K R).unit :
        Γ((tauV K R).toScheme, ⊤)ˣ) := by
      simp only [ULift.up.injEq, he.eq_iff]
      rw [Finset.prod_ite_eq' Finset.univ j0]
      simp
    rw [hRU, hite]

/-- Reduction of `stalkVanishing_prodKummer_stalk` to the origin
statement: at a geometric point with zero-coordinate set `S ≠ ∅`, on the open
`𝔸^S × 𝔾_m^{rest}` the automorphism `τ(x_S, x_rest) = (x_{s₀}·∏ x_rest, x_{S∖s₀}, x_rest)` identifies
`L'` with `τ^* pr^* L'_{|S|}`, with `pr` smooth; apply `StalkVanishing.pullback_of_smooth` /
`of_pullback_of_smooth` and `isZero_stalk_rightDerived_of_restrict`. -/
theorem stalkVanishing_prodKummer_stalk_of_origin (K : Type u) [Field K] [IsSepClosed K] {ℓ : ℕ}
    (hℓ0 : 0 < ℓ) (hℓ : IsUnit (ℓ : K)) (hodd : Odd ℓ) (m : ℕ)
    {L₀ : Sheaf (punctured K).toScheme.smallEtaleTopology AddCommGrpCat.{u + 1}}
    (hL₀ : IsQuadraticKummerSheaf K ℓ L₀)
    (horigin : ∀ k, 1 ≤ k → ∀ (q : ℕ) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
      (z : Spec (.of Ω) ⟶ 𝔸(ULift.{u} (Fin k); Spec (.of K))),
      (∀ i, Set.range (z ≫ coordMap K k i).base ⊆ ((punctured K : Set (affineLine K)))ᶜ) →
      IsZero ((smallEtaleStalkAb z).obj
        (((smallEtalePushforwardAb (prodMap K k ⁻¹ᵁ punctured K).ι).rightDerived q).obj
          ((smallEtalePullbackAb (prodMap K k ∣_ punctured K)).obj L₀)))) :
    StalkVanishing (prodMap K m ⁻¹ᵁ punctured K).ι
      ((smallEtalePullbackAb (prodMap K m ∣_ punctured K)).obj L₀) := by
  classical
  intro q Ω _ _ z hz
  let a : ULift.{u} (Fin m) → Γ(Spec (.of Ω), ⊤) := fun j =>
    z.appTop (AffineSpace.coord (Spec (.of K)) j)
  let S : Finset (ULift.{u} (Fin m)) := Finset.univ.filter fun j => ¬ IsUnit (a j)
  let R : Finset (ULift.{u} (Fin m)) := Sᶜ
  have hSmem : ∀ x, x ∈ S ↔ ¬ IsUnit (a x) := fun x => by simp [S]
  have hRmem : ∀ x, x ∈ R → IsUnit (a x) := fun x hx => by
    by_contra h; exact (Finset.mem_compl.1 hx) ((hSmem x).2 h)
  have hS : S.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hall : ∀ j, IsUnit (a j) := fun j => by
      by_contra h
      have := (hSmem j).2 h
      simp [hne] at this
    have hprod : IsUnit (∏ k : Fin m, z.appTop (AffineSpace.coord (Spec (.of K)) (ULift.up k))) :=
      Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one (fun k _ => hall _)
    have hmem := (prodMap_mem_punctured_iff K m z default).2 hprod
    refine hz ⟨default, rfl⟩ ?_
    change z.base default ∈ Set.range (prodMap K m ⁻¹ᵁ punctured K).ι.base
    rw [Scheme.Opens.range_ι]
    exact hmem
  set k := S.card with hkdef
  have hk : 1 ≤ k := Finset.card_pos.2 hS
  let eS : Fin k ≃ S := S.equivFin.symm
  let e : Fin k → Fin m := fun j => (eS j).1.down
  have he : Function.Injective e := fun j j' h => by
    apply eS.injective
    apply Subtype.ext
    exact ULift.down_injective h
  let j0 : Fin k := ⟨0, hk⟩
  have hR : ∀ x, x ∈ R ↔ x ∉ Set.range (fun j : Fin k => (ULift.up (e j) : ULift.{u} (Fin m))) := by
    intro x
    simp only [R, Finset.mem_compl, Set.mem_range, not_exists]
    constructor
    · intro hx j hj
      exact hx (hj ▸ (eS j).2)
    · intro hx hxS
      exact hx (eS.symm ⟨x, hxS⟩) (by simp [e])
  have hunit : IsUnit (z.appTop (prodCoord K R)) := by
    simp only [prodCoord, map_prod]
    exact Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one
      (fun x hx => hRmem x hx)
  obtain ⟨z', hz'⟩ := exists_lift_basicOpen (prodCoord K R) z hunit
  haveI : Smooth (prodKummerPhi K e j0 R) := by
    haveI := smooth_tauHom (K := K) (i0 := ULift.up (e j0)) (R := R)
      (fun h => (hR _).1 h ⟨j0, rfl⟩)
    haveI := smooth_reindex_of_injective K e he
    unfold prodKummerPhi
    infer_instance
  have hz'' : z' ≫ (tauV K R).ι = z := hz'
  have key := isZero_stalk_rightDerived_of_smooth_comparison (tauV K R) (prodKummerPhi K e j0 R)
    (prodMap K m) (prodMap K k) (prodKummerPhi_comm K e he j0 R hR) (punctured K) L₀
    (hasTorsionOrdersInvertibleOn_prodKummer K hℓ0 hℓ m hL₀)
    (hasTorsionOrdersInvertibleOn_prodKummer K hℓ0 hℓ k hL₀) q z'
    (horigin k hk q (z' ≫ prodKummerPhi K e j0 R) ?_)
  · rw [hz''] at key; exact key
  · intro i
    rintro _ ⟨p, rfl⟩ hmem
    have hu := (coordMap_mem_punctured_iff K k i (z' ≫ prodKummerPhi K e j0 R) p).1 hmem
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at hu
    have h1 : (prodKummerPhi K e j0 R).appTop (AffineSpace.coord (Spec (.of K)) (ULift.up i)) =
        tauCoord K R (ULift.up (e i)) * (if (ULift.up (e i) : ULift.{u} (Fin m)) = ULift.up (e j0)
          then (((isUnit_tauProd K R).unit : Γ((tauV K R).toScheme, ⊤)ˣ) :
            Γ((tauV K R).toScheme, ⊤)) else 1) := by
      rw [prodKummerPhi, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
        AffineSpace.reindex_appTop_coord, tauHom_appTop_coord]
    rw [h1, map_mul] at hu
    have h2 : z'.appTop (tauCoord K R (ULift.up (e i))) = a (ULift.up (e i)) := by
      rw [tauCoord, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hz'']
    rw [h2] at hu
    exact (hSmem _).1 (eS i).2 (isUnit_of_mul_isUnit_left hu)

/-- The stalk-vanishing half of `stalkVanishing_prodKummer`, from the origin lemma and
the reduction. -/
theorem stalkVanishing_prodKummer_stalk (K : Type u) [Field K] [IsSepClosed K] {ℓ : ℕ}
    [Fact ℓ.Prime] (hℓ0 : 0 < ℓ) (hℓ : IsUnit (ℓ : K)) (hodd : Odd ℓ) (h2K : IsUnit (2 : K))
    (m : ℕ)
    {L₀ : Sheaf (punctured K).toScheme.smallEtaleTopology AddCommGrpCat.{u + 1}}
    (hL₀ : IsQuadraticKummerSheaf K ℓ L₀) :
    StalkVanishing (prodMap K m ⁻¹ᵁ punctured K).ι
      ((smallEtalePullbackAb (prodMap K m ∣_ punctured K)).obj L₀) :=
  stalkVanishing_prodKummer_stalk_of_origin K hℓ0 hℓ hodd m hL₀ fun k hk q _ _ _ z hz =>
    stalkVanishing_prodKummer_origin K hℓ hodd h2K k hk hL₀ q z hz

/-- Let `L₀` be a quadratic Kummer sheaf on
`𝔾_m` and `L' = (∏ x_k)^* L₀` on `W = {∏ x_k ≠ 0} ⊂ 𝔸^m`.  Then `L'` has torsion of invertible orders
on `𝔸^m`, and the stalks of all `R^q j_* L'` vanish at all geometric points of `𝔸^m` outside `W`
(i.e. with some `x_k = 0`).

Proof sketch: `L' ≅ ⊠_k L_χ(x_k)` (the Kummer sheaf of the product of coordinates is the external
tensor product of the Kummer sheaves, `χ·…·χ`, i.e. `π_*Λ ≅ Λ ⊕ L'` for `y² = ∏ x_k`);
`Rj_* L' = ⊠ Rj_{k*} L_χ`, and the stalk of `Rj_{1*} L_χ` at `0` vanishes (K1,
`vanishesAtOrigin_of_isQuadraticKummerSheaf`), so by the Künneth formula for `Rj_*` (stalks of
`Rj_*(M ⊠ N)` are the tensor products of the stalks, as `Rj_*` of the exterior product with a
sheaf having vanishing local cohomology at `0`) the stalks vanish at points with some `x_k = 0`.
Alternatively by induction on `m` via `Rj_*` for `𝔸^m = 𝔸^{m-1} × 𝔸¹` and generic base change
(`L_χ(x_m)` is locally acyclic over `𝔸^{m-1}`). -/
theorem stalkVanishing_prodKummer (K : Type u) [Field K] [IsSepClosed K] {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ0 : 0 < ℓ) (hℓ : IsUnit (ℓ : K)) (hodd : Odd ℓ) (h2K : IsUnit (2 : K)) (m : ℕ)
    {L₀ : Sheaf (punctured K).toScheme.smallEtaleTopology AddCommGrpCat.{u + 1}}
    (hL₀ : IsQuadraticKummerSheaf K ℓ L₀) :
    HasTorsionOrdersInvertibleOn (𝔸(ULift.{u} (Fin m); Spec (.of K)))
      ((smallEtalePullbackAb (prodMap K m ∣_ punctured K)).obj L₀) ∧
    StalkVanishing (prodMap K m ⁻¹ᵁ punctured K).ι
      ((smallEtalePullbackAb (prodMap K m ∣_ punctured K)).obj L₀) := by
  exact ⟨hasTorsionOrdersInvertibleOn_prodKummer K hℓ0 hℓ m hL₀,
    stalkVanishing_prodKummer_stalk K hℓ0 hℓ hodd h2K m hL₀⟩

end ProdKummer

end ChowlaDraft
