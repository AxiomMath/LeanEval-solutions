module

public import LeanEval.Chowla.ChowlaDraft.Etale.Arrangement.StalkVanishing
public import LeanEval.Chowla.ChowlaDraft.Etale.SmoothBaseChangeAb
public import StacksFrontier.AlgebraicGeometry.Chow.AffineBundle.AffineSpaceBundleSmooth
public import StacksFrontier.AlgebraicGeometry.Chow.AffineBundle.PositiveRankSurjectivity
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Generic lemmas for the reduction of `prodKummer` stalk vanishing to the origin

A smooth comparison of stalks of `R^q j_* F` for the pullbacks of a sheaf `L₀` on an open `O ⊆ T`
to two schemes `X`, `Y` over `T`, along a smooth map from an open `V ⊆ X` to `Y`.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology

namespace ChowlaDraft

/-- An open immersion `jP : P ⟶ X` whose range is `h⁻¹(W)` is the base change of `W.ι` along `h`. -/
theorem exists_isPullback_of_range_eq' {P X Y : Scheme.{u}} (jP : P ⟶ X) [IsOpenImmersion jP]
    (h : X ⟶ Y) (W : Y.Opens) (hr : Set.range jP.base = h.base ⁻¹' (W : Set Y)) :
    ∃ b : P ⟶ W.toScheme, IsPullback jP b h W.ι := by
  have sq : IsPullback (h ⁻¹ᵁ W).ι (h ∣_ W) h W.ι := (isPullback_morphismRestrict h W).flip
  let e : P ≅ (h ⁻¹ᵁ W).toScheme := IsOpenImmersion.isoOfRangeEq jP (h ⁻¹ᵁ W).ι (by
    rw [hr, Scheme.Opens.range_ι]; rfl)
  refine ⟨e.hom ≫ (h ∣_ W), ?_⟩
  refine IsPullback.of_iso sq e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp [e]
  · simp
  · simp
  · simp

/-- **Smooth comparison of stalks.**  Let `pX : X ⟶ T`, `pY : Y ⟶ T`, `O ⊆ T` open, `L₀` a sheaf on
`O`, `V ⊆ X` open and `φ : V ⟶ Y` smooth with `V.ι ≫ pX = φ ≫ pY`.  If the stalk at `z ≫ φ` of
`R^q j_{Y*}(pY^* L₀)` vanishes, then so does the stalk at `z ≫ V.ι` of `R^q j_{X*}(pX^* L₀)`. -/
theorem isZero_stalk_rightDerived_of_smooth_comparison {X Y T : Scheme.{u}} (V : X.Opens)
    (φ : V.toScheme ⟶ Y) [Smooth φ] (pX : X ⟶ T) (pY : Y ⟶ T) (hcomm : V.ι ≫ pX = φ ≫ pY)
    (O : T.Opens) (L₀ : Sheaf O.toScheme.smallEtaleTopology AddCommGrpCat.{u + 1})
    [QuasiCompact (pX ⁻¹ᵁ O).ι] [QuasiSeparated (pX ⁻¹ᵁ O).ι]
    [QuasiCompact (pY ⁻¹ᵁ O).ι] [QuasiSeparated (pY ⁻¹ᵁ O).ι]
    (hX : HasTorsionOrdersInvertibleOn X ((smallEtalePullbackAb (pX ∣_ O)).obj L₀))
    (hY : HasTorsionOrdersInvertibleOn Y ((smallEtalePullbackAb (pY ∣_ O)).obj L₀))
    (q : ℕ) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ V.toScheme)
    (h : IsZero ((smallEtaleStalkAb (z ≫ φ)).obj
      (((smallEtalePushforwardAb (pY ⁻¹ᵁ O).ι).rightDerived q).obj
        ((smallEtalePullbackAb (pY ∣_ O)).obj L₀)))) :
    IsZero ((smallEtaleStalkAb (z ≫ V.ι)).obj
      (((smallEtalePushforwardAb (pX ⁻¹ᵁ O).ι).rightDerived q).obj
        ((smallEtalePullbackAb (pX ∣_ O)).obj L₀))) := by
  set jX := (pX ⁻¹ᵁ O).ι with hjX
  set jY := (pY ⁻¹ᵁ O).ι with hjY
  set FX := (smallEtalePullbackAb (pX ∣_ O)).obj L₀
  set FY := (smallEtalePullbackAb (pY ∣_ O)).obj L₀
  -- step 1: restrict to `V`
  have sq1 : IsPullback (jX ∣_ V) (jX ⁻¹ᵁ V).ι V.ι jX := isPullback_morphismRestrict jX V
  haveI : IsIso ((higherBaseChangeMapAb V.ι jX (jX ∣_ V) (jX ⁻¹ᵁ V).ι sq1.w q).app FX) :=
    isIso_higherBaseChangeMapAb_app_of_quasiCompact_of_smooth jX V.ι
      (jX ∣_ V) (jX ⁻¹ᵁ V).ι sq1 FX hX q
  suffices H : IsZero ((smallEtaleStalkAb z).obj
      (((smallEtalePushforwardAb (jX ∣_ V)).rightDerived q).obj
        ((smallEtalePullbackAb (jX ⁻¹ᵁ V).ι).obj FX))) by
    have h1 : IsZero ((smallEtaleStalkAb z).obj
        ((smallEtalePullbackAb V.ι).obj
          (((smallEtalePushforwardAb jX).rightDerived q).obj FX))) :=
      H.of_iso ((smallEtaleStalkAb z).mapIso (asIso ((higherBaseChangeMapAb V.ι jX (jX ∣_ V)
        (jX ⁻¹ᵁ V).ι sq1.w q).app FX)))
    exact h1.of_iso ((smallEtalePullbackStalkAbIso V.ι z).app _).symm
  -- step 2: the pullback square over `φ`
  have hXr : Set.range jX.base = pX.base ⁻¹' (O : Set T) := Scheme.Opens.range_ι _
  have hYr : Set.range jY.base = pY.base ⁻¹' (O : Set T) := Scheme.Opens.range_ι _
  have hw : ∀ x : V.toScheme, pY.base (φ.base x) = pX.base (V.ι.base x) := fun x => by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hcomm]
  have hr : Set.range (jX ∣_ V).base = φ.base ⁻¹' (Set.range jY.base) := by
    ext x
    simp only [Set.mem_preimage, hYr, hw]
    constructor
    · rintro ⟨y, rfl⟩
      have : V.ι.base ((jX ∣_ V).base y) = jX.base ((jX ⁻¹ᵁ V).ι.base y) := by
        rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, sq1.w]
      rw [this]
      have h' : jX.base ((jX ⁻¹ᵁ V).ι.base y) ∈ Set.range jX.base := ⟨_, rfl⟩
      rw [hXr] at h'
      exact h'
    · intro hx
      have hx' : V.ι.base x ∈ Set.range jX.base := by rw [hXr]; exact hx
      obtain ⟨w, hwx⟩ := hx'
      obtain ⟨c, h1, h2⟩ := Scheme.Pullback.exists_preimage_pullback (f := V.ι) (g := jX)
        x w hwx.symm
      refine ⟨sq1.isoPullback.inv.base c, ?_⟩
      have := congrArg (fun φ => φ.base c) sq1.isoPullback_inv_fst
      exact this.trans h1
  obtain ⟨b, sq2⟩ := exists_isPullback_of_range_eq' (jX ∣_ V) φ (pY ⁻¹ᵁ O) (by
    rw [hr, hYr]; rfl)
  haveI : IsIso ((higherBaseChangeMapAb φ jY (jX ∣_ V) b sq2.w q).app FY) :=
    isIso_higherBaseChangeMapAb_app_of_quasiCompact_of_smooth jY φ (jX ∣_ V) b sq2 FY hY q
  have hcomp : (jX ⁻¹ᵁ V).ι ≫ (pX ∣_ O) = b ≫ (pY ∣_ O) := by
    rw [← cancel_mono O.ι]
    simp only [Category.assoc, morphismRestrict_ι]
    rw [← Category.assoc b jY, ← sq2.w, Category.assoc, ← hcomm, ← Category.assoc (jX ∣_ V),
      sq1.w, Category.assoc]
  let e : (smallEtalePullbackAb (jX ⁻¹ᵁ V).ι).obj FX ≅ (smallEtalePullbackAb b).obj FY :=
    (smallEtalePullbackAbCompIso (jX ⁻¹ᵁ V).ι (pX ∣_ O)).app L₀ ≪≫
      eqToIso (by rw [hcomp]) ≪≫ ((smallEtalePullbackAbCompIso b (pY ∣_ O)).app L₀).symm
  have h1 : IsZero ((smallEtaleStalkAb z).obj
      ((smallEtalePullbackAb φ).obj (((smallEtalePushforwardAb jY).rightDerived q).obj FY))) :=
    h.of_iso ((smallEtalePullbackStalkAbIso φ z).app _)
  have h2 : IsZero ((smallEtaleStalkAb z).obj
      (((smallEtalePushforwardAb (jX ∣_ V)).rightDerived q).obj
        ((smallEtalePullbackAb b).obj FY))) :=
    h1.of_iso ((smallEtaleStalkAb z).mapIso
      (asIso ((higherBaseChangeMapAb φ jY (jX ∣_ V) b sq2.w q).app FY))).symm
  exact h2.of_iso ((smallEtaleStalkAb z).mapIso
    (((smallEtalePushforwardAb (jX ∣_ V)).rightDerived q).mapIso e))

/-- The projection `𝔸^t ⟶ 𝔸^m` onto the first `m` coordinates is smooth
(`𝔸^{m+r} ≅ 𝔸^r_{𝔸^m}`). -/
theorem smooth_reindex_castLE (K : Type u) [Field K] {m t : ℕ} (hm : m ≤ t) :
    Smooth (AffineSpace.reindex (n := ULift.{u} (Fin t)) (m := ULift.{u} (Fin m))
      (fun k => ⟨Fin.castLE hm k.down⟩) (Spec (.of K))) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  let ε : ULift.{u} (Fin (m + r)) ≃ ULift.{u} (Fin r) ⊕ ULift.{u} (Fin m) :=
    Equiv.ulift.trans (finSumFinEquiv.symm.trans
      ((Equiv.sumCongr Equiv.ulift.symm Equiv.ulift.symm).trans (Equiv.sumComm _ _)))
  have hi : (fun k : ULift.{u} (Fin m) => (⟨Fin.castLE hm k.down⟩ : ULift.{u} (Fin (m + r)))) =
      ε.symm ∘ Sum.inr := by
    funext k
    obtain ⟨k⟩ := k
    apply ε.injective
    simp [ε]
    have : Fin.castLE hm k = Fin.castAdd r k := rfl
    rw [this, finSumFinEquiv_symm_apply_castAdd]
    rfl
  have key : AffineSpace.reindex (n := ULift.{u} (Fin (m + r))) (m := ULift.{u} (Fin m))
      (fun k => ⟨Fin.castLE hm k.down⟩) (Spec (.of K)) =
      (Stacks.Chow.affineSpaceReindexIso ε (Spec (.of K))).hom ≫
        (Stacks.Chow.affineSpaceSumIso _ _ (Spec (.of K))).hom ≫
        (𝔸(ULift.{u} (Fin r); 𝔸(ULift.{u} (Fin m); Spec (.of K))) ↘
          𝔸(ULift.{u} (Fin m); Spec (.of K))) := by
    rw [Stacks.Chow.affineSpaceSumIso_hom_over, hi]
    exact (Stacks.Chow.affineSpace_reindex_comp _ _ _).symm
  rw [key]
  have : Smooth (𝔸(ULift.{u} (Fin r); 𝔸(ULift.{u} (Fin m); Spec (.of K))) ↘
      𝔸(ULift.{u} (Fin m); Spec (.of K))) :=
    haveI := Stacks.Chow.smoothOfRelativeDimension_affineSpaceOver
      (𝔸(ULift.{u} (Fin m); Spec (.of K))) r
    SmoothOfRelativeDimension.smooth r _
  infer_instance

/-- The projection `𝔸^m ⟶ 𝔸^k` onto the coordinates `e : Fin k → Fin m` (injective) is smooth. -/
theorem smooth_reindex_of_injective (K : Type u) [Field K] {k m : ℕ} (e : Fin k → Fin m)
    (he : Function.Injective e) :
    Smooth (AffineSpace.reindex (n := ULift.{u} (Fin m)) (m := ULift.{u} (Fin k))
      (fun j => ⟨e j.down⟩) (Spec (.of K))) := by
  have hm : k ≤ m := by simpa using Fintype.card_le_of_injective e he
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_smul_eq_embedding (⟨Fin.castLE hm, Fin.castLE_injective hm⟩ :
    Fin k ↪ Fin m) ⟨e, he⟩
  have hσ' : ∀ j, σ (Fin.castLE hm j) = e j := fun j => by
    have := congrArg (fun f : Fin k ↪ Fin m => f j) hσ
    simpa using this
  let σ' : ULift.{u} (Fin m) ≃ ULift.{u} (Fin m) := Equiv.ulift.trans (σ.trans Equiv.ulift.symm)
  have key : AffineSpace.reindex (n := ULift.{u} (Fin m)) (m := ULift.{u} (Fin k))
      (fun j => ⟨e j.down⟩) (Spec (.of K)) =
      (Stacks.Chow.affineSpaceReindexIso σ'.symm (Spec (.of K))).hom ≫
      AffineSpace.reindex (n := ULift.{u} (Fin m)) (m := ULift.{u} (Fin k))
        (fun k => ⟨Fin.castLE hm k.down⟩) (Spec (.of K)) := by
    rw [Stacks.Chow.affineSpaceReindexIso, Stacks.Chow.affineSpace_reindex_comp]
    congr 1
    funext j
    simp [σ', hσ']
  rw [key]
  haveI := smooth_reindex_castLE K hm
  infer_instance

theorem isUnit_of_basicOpen_eq_top {X : Scheme.{u}} (f : Γ(X, ⊤)) (h : X.basicOpen f = ⊤) :
    IsUnit f := by
  refine RingedSpace.isUnit_of_isUnit_germ _ ⊤ f fun x hx => ?_
  have : x ∈ X.basicOpen f := by rw [h]; trivial
  exact (RingedSpace.mem_basicOpen _ _ _ _).1 this

/-- A morphism `f : Y ⟶ A` such that `f^* u` is a unit factors through `D(u)`. -/
theorem exists_lift_basicOpen {A Y : Scheme.{u}} (u : Γ(A, ⊤)) (f : Y ⟶ A)
    (h : IsUnit (f.appTop u)) : ∃ g : Y ⟶ (A.basicOpen u).toScheme, g ≫ (A.basicOpen u).ι = f := by
  have hr : Set.range f.base ⊆ (A.basicOpen u : Set A) := by
    rintro _ ⟨y, rfl⟩
    have : y ∈ f ⁻¹ᵁ A.basicOpen u := by
      rw [Scheme.preimage_basicOpen_top, Scheme.basicOpen_of_isUnit _ h]; trivial
    exact this
  exact ⟨IsOpenImmersion.lift _ f (by rwa [Scheme.Opens.range_ι]), IsOpenImmersion.lift_fac _ _ _⟩

section Tau

open AffineSpace

variable (K : Type u) [Field K] {ι : Type u} [DecidableEq ι] (i0 : ι) (R : Finset ι)

/-- The product of the coordinates in `R`. -/
noncomputable def prodCoord : Γ(𝔸(ι; Spec (.of K)), ⊤) := ∏ i ∈ R, coord (Spec (.of K)) i

/-- The open `D(∏_{i ∈ R} x_i)`. -/
noncomputable abbrev tauV : (𝔸(ι; Spec (.of K))).Opens := (𝔸(ι; Spec (.of K))).basicOpen (prodCoord K R)

/-- The coordinate `x_j` restricted to `tauV`. -/
noncomputable def tauCoord (j : ι) : Γ((tauV K R).toScheme, ⊤) :=
  (tauV K R).ι.appTop (coord (Spec (.of K)) j)

theorem isUnit_tauProd : IsUnit ((tauV K R).ι.appTop (prodCoord K R)) := by
  apply isUnit_of_basicOpen_eq_top
  rw [← Scheme.preimage_basicOpen_top]
  exact Scheme.Opens.ι_preimage_self _

/-- The map `τ : V ⟶ 𝔸^ι`, `x_{i0} ↦ x_{i0} · t`, other coordinates unchanged. -/
noncomputable def tauHom (t : Γ((tauV K R).toScheme, ⊤)) :
    (tauV K R).toScheme ⟶ 𝔸(ι; Spec (.of K)) :=
  homOfVector ((tauV K R).ι ≫ 𝔸(ι; Spec (.of K)) ↘ Spec (.of K))
    (fun j => tauCoord K R j * if j = i0 then t else 1)

theorem tauHom_appTop_coord (t : Γ((tauV K R).toScheme, ⊤)) (j : ι) :
    (tauHom K i0 R t).appTop (coord (Spec (.of K)) j) = tauCoord K R j * if j = i0 then t else 1 :=
  homOfVector_appTop_coord _ _ _

variable {K i0 R}

theorem tauHom_appTop_prod (hR : i0 ∉ R) (t : Γ((tauV K R).toScheme, ⊤)) :
    (tauHom K i0 R t).appTop (prodCoord K R) = (tauV K R).ι.appTop (prodCoord K R) := by
  simp only [prodCoord, map_prod]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [tauHom_appTop_coord, if_neg (fun h => hR (by rw [← h]; exact hi)), mul_one]
  rfl

/-- For `i0 ∉ R` and any section `t` of `𝒪` on `tauV K R`, the shear map `tauHom K i0 t`
(`x_{i0} ↦ x_{i0}·t`, other coordinates fixed) factors through the open immersion `tauV K R ⊆ 𝔸^ι`. -/
theorem exists_tauLift (hR : i0 ∉ R) (t : Γ((tauV K R).toScheme, ⊤)) :
    ∃ g : (tauV K R).toScheme ⟶ (tauV K R).toScheme, g ≫ (tauV K R).ι = tauHom K i0 R t := by
  refine exists_lift_basicOpen _ _ ?_
  rw [tauHom_appTop_prod hR]
  exact isUnit_tauProd K R

/-- The lift of `tauHom` to `V`. -/
noncomputable def tauLift (hR : i0 ∉ R) (t : Γ((tauV K R).toScheme, ⊤)) :
    (tauV K R).toScheme ⟶ (tauV K R).toScheme := (exists_tauLift hR t).choose

theorem tauLift_ι (hR : i0 ∉ R) (t : Γ((tauV K R).toScheme, ⊤)) :
    tauLift hR t ≫ (tauV K R).ι = tauHom K i0 R t := (exists_tauLift hR t).choose_spec

theorem tauLift_appTop_ι (hR : i0 ∉ R) (t : Γ((tauV K R).toScheme, ⊤))
    (r : Γ(𝔸(ι; Spec (.of K)), ⊤)) :
    (tauLift hR t).appTop ((tauV K R).ι.appTop r) = (tauHom K i0 R t).appTop r := by
  rw [← tauLift_ι hR t]; rfl

theorem tauLift_appTop_tauCoord (hR : i0 ∉ R) (t : Γ((tauV K R).toScheme, ⊤)) (j : ι) :
    (tauLift hR t).appTop (tauCoord K R j) = tauCoord K R j * if j = i0 then t else 1 := by
  rw [tauCoord, tauLift_appTop_ι, tauHom_appTop_coord]; rfl

theorem tauLift_appTop_prod (hR : i0 ∉ R) (t : Γ((tauV K R).toScheme, ⊤)) :
    (tauLift hR t).appTop ((tauV K R).ι.appTop (prodCoord K R)) =
      (tauV K R).ι.appTop (prodCoord K R) := by
  rw [tauLift_appTop_ι, tauHom_appTop_prod hR]

theorem tauLift_comp (hR : i0 ∉ R) (t t' : Γ((tauV K R).toScheme, ⊤))
    (ht : (tauLift hR t).appTop t' = t') (htt : t * t' = 1) :
    tauLift hR t ≫ tauLift hR t' = 𝟙 _ := by
  rw [← cancel_mono (tauV K R).ι, Category.assoc, tauLift_ι, Category.id_comp]
  refine AffineSpace.hom_ext ?_ fun j => ?_
  · rw [Category.assoc, tauHom, homOfVector_over, ← Category.assoc, tauLift_ι, tauHom,
      homOfVector_over]
  · 
    change (tauLift hR t).appTop ((tauHom K i0 R t').appTop (coord (Spec (.of K)) j)) = _
    rw [tauHom_appTop_coord, map_mul, tauLift_appTop_tauCoord]
    change _ = tauCoord K R j
    by_cases h : j = i0
    · subst h
      simp only [if_true, ht]
      rw [mul_assoc, htt, mul_one]
    · simp [h, tauLift_appTop_tauCoord]

/-- `tauLift` at the unit `∏_{R} x_i` is an isomorphism. -/
theorem isIso_tauLift (hR : i0 ∉ R) :
    IsIso (tauLift hR (((isUnit_tauProd K R).unit : Γ((tauV K R).toScheme, ⊤)ˣ) :
      Γ((tauV K R).toScheme, ⊤))) := by
  set U := (isUnit_tauProd K R).unit
  have hfix : ∀ t, (tauLift hR t).appTop (U : Γ((tauV K R).toScheme, ⊤)) =
      (U : Γ((tauV K R).toScheme, ⊤)) := fun t => tauLift_appTop_prod hR t
  have hinv : ∀ t, (tauLift hR t).appTop ((U⁻¹ : Γ((tauV K R).toScheme, ⊤)ˣ) :
      Γ((tauV K R).toScheme, ⊤)) = ((U⁻¹ : Γ((tauV K R).toScheme, ⊤)ˣ) :
      Γ((tauV K R).toScheme, ⊤)) := by
    intro t
    apply Units.eq_inv_of_mul_eq_one_left
    conv_lhs => rw [← hfix t]
    rw [← map_mul, U.mul_inv, map_one]
  exact ⟨⟨tauLift hR ((U⁻¹ : Γ((tauV K R).toScheme, ⊤)ˣ) : Γ((tauV K R).toScheme, ⊤)),
    tauLift_comp hR _ _ (hinv _) U.mul_inv, tauLift_comp hR _ _ (hfix _) U.inv_mul⟩⟩

/-- The map `τ : D(∏_R x_i) ⟶ 𝔸^ι`, `x_{i0} ↦ x_{i0} ∏_R x_i`, is smooth (`i0 ∉ R`). -/
theorem smooth_tauHom (hR : i0 ∉ R) :
    Smooth (tauHom K i0 R (((isUnit_tauProd K R).unit : Γ((tauV K R).toScheme, ⊤)ˣ) :
      Γ((tauV K R).toScheme, ⊤))) := by
  haveI := isIso_tauLift (K := K) hR
  rw [← tauLift_ι hR]
  infer_instance

end Tau

/-- For a geometric point `z`, the point lies in `D(r)` iff `z^* r` is a unit. -/
theorem mem_basicOpen_iff_isUnit_appTop {X : Scheme.{u}} (r : Γ(X, ⊤)) {Ω : Type u} [Field Ω]
    (z : Spec (.of Ω) ⟶ X) (p : Spec (.of Ω)) :
    z.base p ∈ X.basicOpen r ↔ IsUnit (z.appTop r) := by
  have h : z.base p ∈ X.basicOpen r ↔ p ∈ (Spec (.of Ω)).basicOpen (z.appTop r) := by
    rw [← Scheme.preimage_basicOpen_top]; rfl
  rw [h]
  constructor
  · intro hp
    refine RingedSpace.isUnit_of_isUnit_germ _ ⊤ _ fun x hx => ?_
    have : x = p := Subsingleton.elim _ _
    subst this
    exact (RingedSpace.mem_basicOpen _ _ _ _).1 hp
  · intro hu
    rw [Scheme.basicOpen_of_isUnit _ hu]; trivial

end ChowlaDraft
