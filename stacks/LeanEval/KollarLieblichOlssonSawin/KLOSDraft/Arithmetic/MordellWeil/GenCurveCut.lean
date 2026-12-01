module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Section16
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Connected
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Serre.Generic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.G.CurveFacts
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.ZeroLocus
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Gen.Tpow
public import StacksFrontier.AlgebraicGeometry.Intersection.TorFormula.IntersectionMultiplicity
public import StacksFrontier.AlgebraicGeometry.Variety.Smooth.SmoothLocus
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.Abhyankar.GaloisCoverDiscreteValuationRing

set_option maxSynthPendingDepth 3

/-!
# Assembly of the Bertini complete-intersection curve through a rational point

For a smooth, proper, geometrically irreducible `k`-scheme `X` (`char k = 0`) of dimension `g ≥ 2`,
an ample `A` and a rational point `x₀`, we build `g - 1` sections of `A^n` vanishing at `x₀`
whose intersection `Z` is a smooth, geometrically irreducible curve through `x₀`.

Construction: induct on the number `c` of sections; the invariant `Inv` says that `Z_c` is smooth
off `x₀` (from `S16.smooth_general_at`, Bertini off a closed subscheme), smooth at `x₀` of local
dimension `g - c` (`bertini_point_step`, via surjectivity of `V_n → 𝔪/𝔪²`), and of dimension
`≤ g - c` (`bertini_dim_step`, general sections miss the generic points of the components).  At the
end `geometricallyConnected_of_ample_sci` (Book 10.2.3, codimension form) gives geometric
connectedness, smooth + connected gives geometric irreducibility, and `dim Z = 1`.

This file contains no `sorry`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample
  Stacks.SectionsVanishingOnSubscheme KLOS.Bertini IsLocalRing

universe u
namespace KLOS.Bertini.CutAsm

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- the image point of a rational point -/
def pt0 (x0 : Spec (.of k) ⟶ X) : X := x0 (genericPoint (Spec (.of k)))

/-- invariant of the inductive construction. -/
def Inv (x0 : Spec (.of k) ⟶ X) (g c : ℕ) (Z : X.IdealSheafData) : Prop :=
  (∀ p : Z.subscheme, Z.subschemeι p ∉ x0.ker.support → SmoothAt (Z.subschemeι ≫ f) p) ∧
  (∃ q : Z.subscheme, Z.subschemeι q = pt0 x0 ∧ SmoothAt (Z.subschemeι ≫ f) q ∧
    ringKrullDim (Z.subscheme.presheaf.stalk q) = ((g - c : ℕ) : WithBot ℕ∞)) ∧
  topologicalKrullDim Z.subscheme ≤ ((g - c : ℕ) : WithBot ℕ∞)

theorem smoothAt_of_smooth {Y : Scheme.{u}} {h : Y ⟶ Spec (.of k)} (hh : Smooth h) (y : Y) :
    SmoothAt h y := ⟨⊤, trivial, by
  haveI : Smooth h := hh
  infer_instance⟩

theorem isClosed_pt0 (x0 : Spec (.of k) ⟶ X) [IsClosedImmersion x0] : IsClosed ({pt0 x0} : Set X) := by
  have : Set.range x0 = {pt0 x0} := by
    ext y
    constructor
    · rintro ⟨a, rfl⟩
      have : a = genericPoint (Spec (.of k)) := Subsingleton.elim _ _
      simp [pt0, this]
    · rintro rfl
      exact ⟨_, rfl⟩
  rw [← this]
  exact x0.isClosedEmbedding.isClosed_range

theorem ringKrullDim_stalk_of_isIso {Y Z : Scheme.{u}} (ι : Y ⟶ Z) [IsIso ι] (y : Y) :
    ringKrullDim (Z.presheaf.stalk (ι y)) = ringKrullDim (Y.presheaf.stalk y) := by
  haveI : IsOpenImmersion ι := inferInstance
  haveI := IsOpenImmersion.instIsIsoCommRingCatStalkMap ι y
  exact (asIso (ι.stalkMap y)).commRingCatIsoToRingEquiv.ringKrullDim

theorem inv_bot [CharZero k] (hX : Smooth f) [IrreducibleSpace X] (g : ℕ)
    (hdim : topologicalKrullDim X = g) (x0 : Spec (.of k) ⟶ X) [IsClosedImmersion x0]
    (hx0 : x0 ≫ f = 𝟙 _) : Inv f x0 g 0 (⊥ : X.IdealSheafData) := by
  haveI : LocallyOfFiniteType f := inferInstance
  set ι := (⊥ : X.IdealSheafData).subschemeι with hι
  haveI : IsIso ι := by
    rw [IsClosedImmersion.isIso_iff_ker_eq_bot]
    exact Scheme.IdealSheafData.ker_subschemeι _
  have hsm : Smooth (ι ≫ f) := by infer_instance
  refine ⟨fun p _ => smoothAt_of_smooth hsm p, ⟨inv ι |>.base (pt0 x0), ?_, smoothAt_of_smooth hsm _, ?_⟩, ?_⟩
  · have h1 : (inv ι ≫ ι) (pt0 x0) = pt0 x0 := by simp
    exact h1
  · have hq : ι ((inv ι).base (pt0 x0)) = pt0 x0 := by
      have h1 : (inv ι ≫ ι) (pt0 x0) = pt0 x0 := by simp
      exact h1
    have e := ringKrullDim_stalk_of_isIso ι ((inv ι).base (pt0 x0))
    rw [hq] at e
    rw [← e]
    have hcl := isClosed_pt0 x0
    rw [← topologicalKrullDimAt_eq_krullDimOfRing_stalk k X f _ hcl,
      topologicalKrullDimAt_eq_of_equidimensional k X f (d := g)
        (TopologicalSpace.Equidimensional.of_preirreducibleSpace _) hdim]
    simp
  · have : topologicalKrullDim (⊥ : X.IdealSheafData).subscheme = topologicalKrullDim X :=
      IsHomeomorph.topologicalKrullDim_eq ι.base ι.homeomorph.isHomeomorph
    rw [this, hdim]; simp


theorem cut_cons {c : ℕ} (T : X.Modules) (t : Γ(T, ⊤)) (s : Fin c → Γ(T, ⊤)) :
    cut ⊥ (fun _ : Fin (c+1) => T) (Fin.cons t s) =
      cut ⊥ (fun _ : Fin c => T) s ⊔ Stacks.Chow.zeroSchemeOfSection X T t := by
  unfold cut
  rw [Fin.univ_succ, Finset.sup_cons, Finset.sup_map]
  simp only [bot_sup_eq, Fin.cons_zero, Function.comp_def, Fin.cons_succ,
    Function.Embedding.coeFn_mk]
  exact sup_comm _ _

theorem cut_zero (T : X.Modules) (s : Fin 0 → Γ(T, ⊤)) :
    cut ⊥ (fun _ : Fin 0 => T) s = ⊥ := by
  simp [cut]

theorem stalk_ker_eq_maximalIdeal (x0 : Spec (.of k) ⟶ X) [IsClosedImmersion x0] :
    IdealSheafData.stalk x0.ker (pt0 x0) = maximalIdeal (X.presheaf.stalk (pt0 x0)) := by
  have h := AlgebraicGeometry.IdealSheafData.stalk_ker_of_isClosedImmersion x0
    (genericPoint (Spec (.of k)))
  have hfield := isField_stalk_genericPoint (Spec (.of k))
  haveI : IsLocalHom (x0.stalkMap (genericPoint (Spec (.of k)))).hom := inferInstance
  change IdealSheafData.stalk x0.ker (x0 (genericPoint (Spec (.of k)))) =
    maximalIdeal (X.presheaf.stalk (x0 (genericPoint (Spec (.of k)))))
  refine h.trans ?_
  ext x
  constructor
  · intro hx
    rw [RingHom.mem_ker] at hx
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have := hu.map (x0.stalkMap (genericPoint (Spec (.of k)))).hom
    rw [hx] at this
    exact not_isUnit_zero this
  · intro hx
    rw [RingHom.mem_ker]
    by_contra hne
    rw [mem_maximalIdeal, mem_nonunits_iff] at hx
    apply hx
    exact IsLocalHom.map_nonunit (f := (x0.stalkMap (genericPoint (Spec (.of k)))).hom) x
      (by
        obtain ⟨y, hy⟩ := hfield.mul_inv_cancel hne
        exact ⟨⟨_, y, hy, (mul_comm _ _).trans hy⟩, rfl⟩)

theorem mem_smoothLocus_iff_regular' [PerfectField k] {Y : Scheme.{u}}
    (g : Y ⟶ Spec (.of k)) [LocallyOfFiniteType g] (y : Y) :
    y ∈ g.smoothLocus ↔ IsRegularLocalRing (Y.presheaf.stalk y) := by
  have h := AlgebraicGeometry.smoothAt_locus_eq_regular_locus k g
  have h1 : y ∈ g.smoothLocus ↔ InfinitesimalLifting.SmoothAt g y :=
    ⟨fun hy => InfinitesimalLifting.formallySmooth_stalkMap_smoothAt g y
        (Scheme.Hom.mem_smoothLocus.1 hy),
      fun hy => Scheme.Hom.mem_smoothLocus.2
        (InfinitesimalLifting.SmoothAt.formallySmooth_stalkMap g y hy)⟩
  rw [h1]
  exact Set.ext_iff.1 h y

theorem dim_pred_of_succ_eq {δ : WithBot ℕ∞} {d : ℕ} (hd : 1 ≤ d)
    (h : δ + 1 = (d : WithBot ℕ∞)) : δ = ((d - 1 : ℕ) : WithBot ℕ∞) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  induction δ using WithBot.recBotCoe with
  | bot =>
    exfalso
    have h2 : ((e + 1 : ℕ) : WithBot ℕ∞) = ⊥ := by push_cast; exact h.symm
    exact absurd h2 (by simp)
  | coe a =>
    simp only [Nat.add_sub_cancel]
    have h' : a + 1 = ((e + 1 : ℕ) : ℕ∞) := by exact_mod_cast h
    have : a = e := by
      induction a using ENat.recTopCoe with
      | top => exact absurd h'.symm (by exact_mod_cast ENat.coe_ne_top (e + 1))
      | coe m =>
        have : m + 1 = e + 1 := by exact_mod_cast h'
        have : m = e := by omega
        simp [this]
    simp [this]

variable {L : X.Modules} [IsInvertibleModule X L]

theorem point_step_general_at (x0 : Spec (.of k) ⟶ X) [IsClosedImmersion x0] (n : ℤ)
    (hgen : Stacks.AmpleEventualGeneration.IsFinGen
      (Stacks.Algebraization.idealPowerMultiple x0.ker 1 (tensorPowModule X L n)).asModules)
    [LocallyOfFiniteType f] [FiniteDimensional k (vanishingSections k f x0.ker L n)]
    (Z : X.IdealSheafData) (d : ℕ) (hd : 1 ≤ d)
    (hZ : pt0 x0 ∈ (Z.support : Set X))
    (hreg : IsRegularLocalRing (X.presheaf.stalk (pt0 x0) ⧸ IdealSheafData.stalk Z (pt0 x0)))
    (hdim : ringKrullDim (X.presheaf.stalk (pt0 x0) ⧸ IdealSheafData.stalk Z (pt0 x0)) =
      (d : WithBot ℕ∞)) :
    IsGeneral (k := k) (V := vanishingSections k f x0.ker L n) (fun s =>
      IsRegularLocalRing (X.presheaf.stalk (pt0 x0) ⧸ IdealSheafData.stalk
        (Z ⊔ zeroSchemeOfSection X (tensorPowModule X L n) (sec s)) (pt0 x0)) ∧
      ringKrullDim (X.presheaf.stalk (pt0 x0) ⧸ IdealSheafData.stalk
        (Z ⊔ zeroSchemeOfSection X (tensorPowModule X L n) (sec s)) (pt0 x0)) =
        ((d - 1 : ℕ) : WithBot ℕ∞)) := by
  set w := pt0 x0 with hw
  set W := x0.ker with hW
  set R := X.presheaf.stalk w with hR
  set 𝔟 := IdealSheafData.stalk Z w with h𝔟
  set M := tensorPowModule X L n with hM
  haveI hinv : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M :=
    (inferInstance : IsInvertibleModule X (tensorPowModule X L n))
  haveI := hreg
  obtain ⟨F⟩ := S16.exists_frame M w
  have h𝔞 : IdealSheafData.stalk W w = maximalIdeal R := stalk_ker_eq_maximalIdeal x0
  have h𝔟m : 𝔟 ≤ maximalIdeal R := (IdealSheafData.stalk_le_maximalIdeal_iff_mem_support Z w).2 hZ
  have hZW : ∀ s : vanishingSections k f W L n,
      IdealSheafData.stalk (zeroSchemeOfSection X M (sec s)) w ≤ maximalIdeal R := fun s =>
    h𝔞 ▸ IdealSheafData.stalk_mono (S16.zeroScheme_le_of_mem_vanishing f W n
      (s : Stacks.Bertini.globalSections k f (tensorPowModule X L n)) s.2) w
  let c : Ideal R := 𝔟 ⊔ maximalIdeal R ^ 2
  let K : Submodule k (vanishingSections k f W L n) :=
    { carrier := {s | F.coord (sec s) ∈ c}
      add_mem' := fun {a b} ha hb => by
        show F.coord (sec (a + b)) ∈ c
        have : sec (a + b) = sec a + sec b := rfl
        rw [this, F.coord_add]
        exact add_mem ha hb
      zero_mem' := by
        show F.coord (sec (0 : vanishingSections k f W L n)) ∈ c
        have : sec (0 : vanishingSections k f W L n) = 0 := rfl
        rw [this, F.coord_zero]
        exact zero_mem _
      smul_mem' := fun a b hb => by
        show F.coord (sec (a • b)) ∈ c
        have : sec (a • b) = (show Γ(X, ⊤) from Stacks.Bertini.baseRingHom k f a) • sec b := rfl
        rw [this, F.coord_smul]
        exact Ideal.mul_mem_left _ _ hb }
  have hK : K ≠ ⊤ := by
    intro hK
    have hm : maximalIdeal R ≤ c := by
      rw [← h𝔞]
      refine (S16.stalk_le_span_coord_aux W w F
        (Set.range fun v : vanishingSections k f W L n => sec v) ?_ hgen).trans
        (Ideal.span_le.2 ?_)
      · intro t
        exact ⟨⟨_, (mem_vanishingSections_iff k f W L n _).2
          (restrictionMap_app_ιModules_eq_zero W (tensorPowModule X L n) t)⟩, rfl⟩
      · rintro - ⟨-, ⟨v, rfl⟩, rfl⟩
        have : v ∈ K := hK ▸ Submodule.mem_top
        exact this
    haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
    haveI : IsNoetherianRing R := inferInstance
    have hmle : maximalIdeal R ≤ 𝔟 := by
      refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal R) (N := 𝔟)
        (N' := maximalIdeal R) (IsNoetherian.noetherian _) (maximalIdeal_le_jacobson _) ?_
      rw [smul_eq_mul, ← sq]; exact hm
    have h1 : 𝔟 = maximalIdeal R := le_antisymm h𝔟m hmle
    haveI : 𝔟.IsMaximal := h1 ▸ maximalIdeal.isMaximal R
    letI : Field (R ⧸ 𝔟) := Ideal.Quotient.field 𝔟
    have h0 := ringKrullDim_eq_zero_of_field (R ⧸ 𝔟)
    rw [hdim] at h0
    have : d = 0 := by exact_mod_cast h0
    omega
  refine (S16.isGeneral_notMem_of_ne_top K hK).mono fun s hs => ?_
  have hcm : F.coord (sec s) ∈ maximalIdeal R := by
    refine hZW s ?_
    rw [F.stalk_zeroScheme (sec s)]
    exact Ideal.subset_span rfl
  have hD : IdealSheafData.stalk (Z ⊔ zeroSchemeOfSection X M (sec s)) w =
      𝔟 ⊔ Ideal.span {F.coord (sec s)} := by
    rw [AlgebraicGeometry.IdealSheafData.stalk_sup, F.stalk_zeroScheme]
  rw [hD]
  let π := Ideal.Quotient.mk 𝔟
  have hπu : ∀ r : R, IsUnit (π r) → IsUnit r := by
    intro r ⟨u, hu⟩
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (u⁻¹ : (R ⧸ 𝔟)ˣ).val
    have h1 : π (r * y - 1) = 0 := by
      rw [map_sub, map_mul, map_one, hy, ← hu, Units.mul_inv, sub_self]
    have h2 : r * y - 1 ∈ 𝔟 := Ideal.Quotient.eq_zero_iff_mem.1 h1
    by_contra hr
    have hrm : r ∈ maximalIdeal R := by rwa [mem_maximalIdeal, mem_nonunits_iff]
    have : (1 : R) ∈ maximalIdeal R := by
      have h3 : r * y ∈ maximalIdeal R := Ideal.mul_mem_right _ _ hrm
      have h4 := sub_mem h3 (h𝔟m h2)
      simpa using h4
    exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 this)
  have hxm : π (F.coord (sec s)) ∈ maximalIdeal (R ⧸ 𝔟) := by
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact (mem_nonunits_iff.1 ((mem_maximalIdeal _).1 hcm)) (hπu _ hu)
  have hmbar : maximalIdeal (R ⧸ 𝔟) ≤ (maximalIdeal R).map π := by
    intro y hy
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine Ideal.mem_map_of_mem _ ?_
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact (mem_nonunits_iff.1 ((mem_maximalIdeal _).1 hy)) (hu.map π)
  have hx2 : π (F.coord (sec s)) ∉ maximalIdeal (R ⧸ 𝔟) ^ 2 := by
    intro hx
    have h1 : π (F.coord (sec s)) ∈ ((maximalIdeal R) ^ 2).map π := by
      rw [Ideal.map_pow]
      exact Ideal.pow_right_mono hmbar 2 hx
    rw [Ideal.mem_quotient_iff_mem_sup] at h1
    exact hs (by
      show F.coord (sec s) ∈ 𝔟 ⊔ maximalIdeal R ^ 2
      rw [sup_comm]; exact h1)
  obtain ⟨hreg', hdim'⟩ := quotient_isRegularLocalRing (R ⧸ 𝔟) (π (F.coord (sec s))) hxm hx2
  let e : ((R ⧸ 𝔟) ⧸ Ideal.span {π (F.coord (sec s))}) ≃+* R ⧸ (𝔟 ⊔ Ideal.span {F.coord (sec s)}) := by
    refine (Ideal.quotEquivOfEq ?_).trans (DoubleQuot.quotQuotEquivQuotSup 𝔟 (Ideal.span {F.coord (sec s)}))
    rw [Ideal.map_span, Set.image_singleton]
  refine ⟨IsRegularLocalRing.of_ringEquiv e, ?_⟩
  rw [← e.ringKrullDim]
  rw [hdim] at hdim'
  exact dim_pred_of_succ_eq hd hdim'



/-- **(EXTERNAL LEAF, Bertini at a rational base point)** Let `x₀ : Spec k → X` be a rational point
of a proper `k`-scheme (`char k = 0`), `L` ample, `V_n = H⁰(X, L^n ⊗ I_{x₀})` the sections vanishing
at `x₀`.  For `n ≫ 0` (independent of `Z`), the map `V_n → 𝔪_{x₀}/𝔪_{x₀}²` is onto (`L^n ⊗ I_{x₀}²`
is globally generated), so for a closed subscheme `Z ∋ x₀` which is smooth at `x₀` of local dimension
`d ≥ 1` and *general* `s ∈ V_n`, the differential `ds(x₀)` is nonzero on the tangent space `T_{x₀}Z`;
hence `Z ∩ Z(s)` is smooth at `x₀` of local dimension `d - 1`.  -/
theorem bertini_point_step [CharZero k] [IsProper f] (hL : Scheme.Modules.IsAmple X L)
    (x0 : Spec (.of k) ⟶ X) [IsClosedImmersion x0] (hx0 : x0 ≫ f = 𝟙 _) :
    ∃ n₀ : ℤ, ∀ n : ℤ, n₀ ≤ n → ∀ [FiniteDimensional k (vanishingSections k f x0.ker L n)]
      (Z : X.IdealSheafData) (d : ℕ), 1 ≤ d → ∀ q : Z.subscheme, Z.subschemeι q = pt0 x0 →
      SmoothAt (Z.subschemeι ≫ f) q →
      ringKrullDim (Z.subscheme.presheaf.stalk q) = (d : WithBot ℕ∞) →
      IsGeneral (k := k) (V := vanishingSections k f x0.ker L n) (fun s =>
        ∃ q' : (Z ⊔ zeroSchemeOfSection X (tensorPowModule X L n) (sec s)).subscheme,
          (Z ⊔ zeroSchemeOfSection X (tensorPowModule X L n) (sec s)).subschemeι q' = pt0 x0 ∧
          SmoothAt ((Z ⊔ zeroSchemeOfSection X (tensorPowModule X L n) (sec s)).subschemeι ≫ f) q' ∧
          ringKrullDim ((Z ⊔ zeroSchemeOfSection X (tensorPowModule X L n)
            (sec s)).subscheme.presheaf.stalk q') = ((d - 1 : ℕ) : WithBot ℕ∞)) := by
  haveI : LocallyOfFiniteType f := inferInstance
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  haveI : IsNoetherian X := {}
  obtain ⟨n₀, hn₀⟩ := exists_isFinGen_idealPowerMultiple_tensorPowModule x0.ker L
    ((Stacks.AmpleBridge.isAmple_iff_isAmple X L).2 hL)
  refine ⟨n₀, fun n hn _ Z d hd q hq hqs hqd => ?_⟩
  have hregq : IsRegularLocalRing (Z.subscheme.presheaf.stalk q) :=
    (mem_smoothLocus_iff_regular' _ q).1 ((S16.smoothAt_iff_mem_smoothLocus _ q).1 hqs)
  have hZ : pt0 x0 ∈ (Z.support : Set X) := by
    rw [← hq, ← Scheme.IdealSheafData.range_subschemeι]; exact ⟨q, rfl⟩
  have hreg : IsRegularLocalRing (X.presheaf.stalk (pt0 x0) ⧸ IdealSheafData.stalk Z (pt0 x0)) := by
    have := S16.regular_quotient_of_isRegular Z q hregq
    rwa [hq] at this
  have hdim : ringKrullDim (X.presheaf.stalk (pt0 x0) ⧸ IdealSheafData.stalk Z (pt0 x0)) =
      (d : WithBot ℕ∞) := by
    obtain ⟨e⟩ := S16.stalk_equiv_quotient Z q
    have h1 : ringKrullDim (X.presheaf.stalk (Z.subschemeι q) ⧸
        IdealSheafData.stalk Z (Z.subschemeι q)) = (d : WithBot ℕ∞) := by
      rw [e.ringKrullDim]; exact hqd
    rwa [hq] at h1
  refine (point_step_general_at f x0 n (hn₀ n hn) Z d hd hZ hreg hdim).mono fun s ⟨hr, hdm⟩ => ?_
  set D := Z ⊔ zeroSchemeOfSection X (tensorPowModule X L n) (sec s) with hD
  have hwD : pt0 x0 ∈ (D.support : Set X) := by
    refine (IdealSheafData.stalk_le_maximalIdeal_iff_mem_support D _).1 ?_
    rw [hD, AlgebraicGeometry.IdealSheafData.stalk_sup]
    refine sup_le ((IdealSheafData.stalk_le_maximalIdeal_iff_mem_support Z _).2 hZ) ?_
    rw [← stalk_ker_eq_maximalIdeal x0]
    exact IdealSheafData.stalk_mono (S16.zeroScheme_le_of_mem_vanishing f x0.ker n
      (s : Stacks.Bertini.globalSections k f (tensorPowModule X L n)) s.2) _
  obtain ⟨q', hq'⟩ : pt0 x0 ∈ Set.range D.subschemeι := by
    rw [Scheme.IdealSheafData.range_subschemeι]; exact hwD
  have hr' : IsRegularLocalRing (X.presheaf.stalk (D.subschemeι q') ⧸
      IdealSheafData.stalk D (D.subschemeι q')) := by rw [hq']; exact hr
  have hregq' := S16.isRegular_of_quotient D q' hr'
  refine ⟨q', hq', (S16.smoothAt_iff_mem_smoothLocus _ q').2
    ((mem_smoothLocus_iff_regular' (D.subschemeι ≫ f) q').2 hregq'), ?_⟩
  obtain ⟨e'⟩ := S16.stalk_equiv_quotient D q'
  have h2 : ringKrullDim (X.presheaf.stalk (D.subschemeι q') ⧸
      IdealSheafData.stalk D (D.subschemeι q')) = ((d - 1 : ℕ) : WithBot ℕ∞) := by
    rw [hq']; exact hdm
  rw [← e'.ringKrullDim]; exact h2

theorem supp_ker_eq (x0 : Spec (.of k) ⟶ X) [IsClosedImmersion x0] :
    (x0.ker.support : Set X) = {pt0 x0} := by
  rw [Scheme.Hom.support_ker]
  have : Set.range x0 = {pt0 x0} := by
    ext y
    constructor
    · rintro ⟨a, rfl⟩
      have : a = genericPoint (Spec (.of k)) := Subsingleton.elim _ _
      simp [pt0, this]
    · rintro rfl
      exact ⟨_, rfl⟩
  rw [this]
  exact (isClosed_pt0 x0).closure_eq

theorem coheight_le_pred_of_generic {P Q : Type*} [Preorder P] [Preorder Q] (j : P → Q)
    (hj : StrictMono j) (d : ℕ) (hd : 1 ≤ d) (hQ : ∀ y : Q, Order.coheight y ≤ d)
    (H : ∀ p : P, (∀ z : Q, ¬ j p < z) → ∀ p' : P, ¬ p' < p) (p : P) :
    Order.coheight p ≤ ((d - 1 : ℕ) : ℕ∞) := by
  refine Order.coheight_le fun σ hσ => ?_
  by_cases hex : ∃ z : Q, j σ.last < z
  · obtain ⟨z, hz⟩ := hex
    let τ := (σ.map j hj).snoc z (by simpa [LTSeries.last_map] using hz)
    have h1 : (τ.length : ℕ∞) ≤ Order.coheight (j p) :=
      Order.length_le_coheight (by simp [τ, RelSeries.head_snoc, hσ])
    have h2 := h1.trans (hQ (j p))
    have h3 : σ.length + 1 ≤ d := by
      have : (τ.length : ℕ∞) = σ.length + 1 := by simp [τ]
      rw [this] at h2
      exact_mod_cast h2
    have : σ.length ≤ d - 1 := by omega
    exact_mod_cast this
  · have hex' : ∀ z : Q, ¬ j σ.last < z := fun z hz => hex ⟨z, hz⟩
    by_cases h0 : σ.length = 0
    · simp [h0]
    · exfalso
      have hlt : σ.head < σ.last := by
        have := σ.strictMono (show (0 : Fin (σ.length + 1)) < Fin.last _ from by
          rw [Fin.lt_def]; simp; omega)
        exact this
      exact H σ.last hex' σ.head hlt

open Scheme.IdealSheafData (inclusion inclusion_subschemeι)

theorem dim_le_pred_of_generic {X : Scheme.{u}} (Z T : X.IdealSheafData) (hZT : Z ≤ T) (d : ℕ)
    (hd : 1 ≤ d) (hdim : topologicalKrullDim Z.subscheme ≤ (d : WithBot ℕ∞))
    (hmax : ∀ w : X, w ∈ (Z.support : Set X) →
      (∀ w' ∈ (Z.support : Set X), w ∈ closure {w'} → w' = w) →
      w ∈ (T.support : Set X) → closure ({w} : Set X) = {w}) :
    topologicalKrullDim T.subscheme ≤ ((d - 1 : ℕ) : WithBot ℕ∞) := by
  set j := (inclusion hZT).base with hj
  have hjι : ∀ p, Z.subschemeι.base (j p) = T.subschemeι.base p := fun p =>
    congrArg (fun g : T.subscheme ⟶ X => g.base p) (inclusion_subschemeι hZT)
  have hind : Topology.IsInducing j := by
    have : Topology.IsInducing (Z.subschemeι.base ∘ j) := by
      have : (Z.subschemeι.base ∘ j) = T.subschemeι.base := funext hjι
      rw [this]; exact T.subschemeι.isEmbedding.isInducing
    exact Topology.IsInducing.of_comp (inclusion hZT).continuous Z.subschemeι.continuous this
  have hjmono : StrictMono j := by
    refine strictMono_of_le_iff_le fun a b => ?_
    rw [Scheme.le_iff_specializes, Scheme.le_iff_specializes]
    exact (hind.specializes_iff).symm
  rw [AlgebraicGeometry.topologicalKrullDim_eq_iSup_krullDimOfRing_stalk]
  refine iSup_le fun p => ?_
  rw [AlgebraicGeometry.ringKrullDim_stalk_eq_coheight]
  have hQ : ∀ y : Z.subscheme, Order.coheight y ≤ d := by
    intro y
    have h1 : ringKrullDim (Z.subscheme.presheaf.stalk y) ≤ (d : WithBot ℕ∞) := by
      refine le_trans ?_ hdim
      rw [AlgebraicGeometry.topologicalKrullDim_eq_iSup_krullDimOfRing_stalk]
      exact le_iSup (fun z : Z.subscheme => ringKrullDim (Z.subscheme.presheaf.stalk z)) y
    rw [AlgebraicGeometry.ringKrullDim_stalk_eq_coheight] at h1
    exact_mod_cast h1
  have H : ∀ p : T.subscheme, (∀ z : Z.subscheme, ¬ j p < z) → ∀ p' : T.subscheme, ¬ p' < p := by
    intro p hp p' hlt
    have hgen : Z.subschemeι.base (j p) ∈ (Z.support : Set X) ∧
        ∀ w' ∈ (Z.support : Set X), Z.subschemeι.base (j p) ∈ closure {w'} →
          w' = Z.subschemeι.base (j p) := by
      refine ⟨by rw [← Z.range_subschemeι]; exact ⟨_, rfl⟩, ?_⟩
      intro w' hw' hcl
      rw [← Z.range_subschemeι] at hw'
      obtain ⟨z, rfl⟩ := hw'
      have hsp : Z.subschemeι.base z ⤳ Z.subschemeι.base (j p) :=
        specializes_iff_mem_closure.2 hcl
      have : z ⤳ j p := (Z.subschemeι.isEmbedding.isInducing.specializes_iff).1 hsp
      have hle : j p ≤ z := Scheme.le_iff_specializes.2 this
      have : z = j p := by
        by_contra hne
        refine hp z (lt_of_le_not_ge hle fun h => hne ?_)
        exact ((Scheme.le_iff_specializes.1 h).antisymm this).eq.symm
      rw [this]
    have hclosed := hmax _ hgen.1 hgen.2 (by rw [hjι, ← T.range_subschemeι]; exact ⟨p, rfl⟩)
    rw [hjι] at hclosed
    have hsp : p ⤳ p' := Scheme.le_iff_specializes.1 hlt.le
    have h2 : T.subschemeι.base p ⤳ T.subschemeι.base p' := hsp.map T.subschemeι.continuous
    have h3 : T.subschemeι.base p' ∈ closure ({T.subschemeι.base p} : Set X) :=
      specializes_iff_mem_closure.1 h2
    rw [hclosed] at h3
    have : p' = p := T.subschemeι.isEmbedding.injective (by simpa using h3)
    exact hlt.ne this
  have := coheight_le_pred_of_generic j hjmono d hd hQ H p
  exact (WithBot.coe_le_coe.2 this).trans (le_of_eq (by norm_cast))

theorem nonvanishing_general_at (W : X.IdealSheafData) (n : ℤ)
    (hgen : GeneratesOffSupport k f W L n)
    [FiniteDimensional k (vanishingSections k f W L n)] (y : X) (hy : y ∉ (W.support : Set X)) :
    IsGeneral (k := k) (V := vanishingSections k f W L n) (fun s =>
      y ∉ ((zeroSchemeOfSection X (tensorPowModule X L n) (sec s)).support : Set X)) := by
  set M := tensorPowModule X L n with hM
  haveI hinv : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M :=
    (inferInstance : IsInvertibleModule X (tensorPowModule X L n))
  obtain ⟨F⟩ := S16.exists_frame M y
  let m : Ideal (X.presheaf.stalk y) := maximalIdeal (X.presheaf.stalk y)
  let K : Submodule k (vanishingSections k f W L n) :=
    { carrier := {s | F.coord (sec s) ∈ m}
      add_mem' := fun {a b} ha hb => by
        show F.coord (sec (a + b)) ∈ m
        have : sec (a + b) = sec a + sec b := rfl
        rw [this, F.coord_add]
        exact add_mem ha hb
      zero_mem' := by
        show F.coord (sec (0 : vanishingSections k f W L n)) ∈ m
        have : sec (0 : vanishingSections k f W L n) = 0 := rfl
        rw [this, F.coord_zero]
        exact zero_mem _
      smul_mem' := fun a b hb => by
        show F.coord (sec (a • b)) ∈ m
        have : sec (a • b) = (show Γ(X, ⊤) from Stacks.Bertini.baseRingHom k f a) • sec b := rfl
        rw [this, F.coord_smul]
        exact Ideal.mul_mem_left _ _ hb }
  have hK : K ≠ ⊤ := by
    intro hK
    obtain ⟨v, hv⟩ := Stacks.StalkwiseGeneration.exists_mem_nvOpen_of_span_eq_top M
      (fun v : vanishingSections k f W L n => sec v) y (hgen y hy)
    have hv' : y ∈ Stacks.Ample.nonvanishingLocus M (sec v) := by
      have h2 := Stacks.NonvanishingOpen.coe_nonvanishingOpen X M (sec v)
      have h1 : y ∈ ((Stacks.NonvanishingOpen.nonvanishingOpen X M (sec v) : X.Opens) : Set X) := hv
      exact h2 ▸ h1
    have hnot := (AlgebraicGeometry.mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme
      M (sec v) y).1 hv'
    have hvK : v ∈ K := hK ▸ Submodule.mem_top
    apply hnot
    have hsup : y ∈ (zeroSchemeOfSection X M (sec v)).support :=
      (IdealSheafData.stalk_le_maximalIdeal_iff_mem_support _ y).1 (by
        rw [F.stalk_zeroScheme, Ideal.span_le, Set.singleton_subset_iff]; exact hvK)
    rw [Stacks.Chow.zeroSchemeOfSection_eq_zeroScheme] at hsup
    exact hsup
  refine (S16.isGeneral_notMem_of_ne_top K hK).mono fun s hs hy' => ?_
  apply hs
  show F.coord (sec s) ∈ m
  have := (IdealSheafData.stalk_le_maximalIdeal_iff_mem_support
    (zeroSchemeOfSection X M (sec s)) y).2 hy'
  rw [F.stalk_zeroScheme] at this
  exact this (Ideal.subset_span rfl)

/-- **Bertini dimension drop at a rational base point.**  For `n ≫ 0` and *general* `s ∈ V_n`
(`V_n = H⁰(X, L^n ⊗ I_{x₀})`), the section `s` does not vanish at the generic point of any irreducible
component of a closed subscheme `Z` except possibly the (closed) point `x₀` itself, because `V_n`
generates `L^n` off `x₀`; hence every chain of generizations in `Z ∩ Z(s)` extends inside `Z`, and
`dim Z ≤ d` gives `dim (Z ∩ Z(s)) ≤ d - 1`. -/
theorem bertini_dim_step [CharZero k] [IsProper f] (hL : Scheme.Modules.IsAmple X L)
    (x0 : Spec (.of k) ⟶ X) [IsClosedImmersion x0] :
    ∃ n₀ : ℤ, ∀ n : ℤ, n₀ ≤ n → ∀ [FiniteDimensional k (vanishingSections k f x0.ker L n)]
      (Z : X.IdealSheafData) (d : ℕ), 1 ≤ d → topologicalKrullDim Z.subscheme ≤ (d : WithBot ℕ∞) →
      IsGeneral (k := k) (V := vanishingSections k f x0.ker L n) (fun s =>
        topologicalKrullDim (Z ⊔ zeroSchemeOfSection X (tensorPowModule X L n) (sec s)).subscheme ≤
          ((d - 1 : ℕ) : WithBot ℕ∞)) := by
  haveI : LocallyOfFiniteType f := inferInstance
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  haveI : IsNoetherian X := {}
  obtain ⟨n₀, hn₀⟩ := exists_bound_generatesOffSupport k f x0.ker L
    ((Stacks.AmpleBridge.isAmple_iff_isAmple X L).2 hL)
  refine ⟨n₀, fun n hn _ Z d hd hdim => ?_⟩
  have hfin := S16.finite_maximal_points (X := X) (Z.support : Set X) Z.support.isClosed
  haveI : Finite {w : X | w ∈ (Z.support : Set X) ∧
      ∀ w' ∈ (Z.support : Set X), w ∈ closure {w'} → w' = w} := hfin.to_subtype
  have hgenl := IsGeneral.forall_finite (k := k)
    (V := vanishingSections k f x0.ker L n)
    (P := fun (w : {w : X | w ∈ (Z.support : Set X) ∧
      ∀ w' ∈ (Z.support : Set X), w ∈ closure {w'} → w' = w}) s =>
      w.1 ≠ pt0 x0 →
        w.1 ∉ ((zeroSchemeOfSection X (tensorPowModule X L n) (sec s)).support : Set X)) (fun w : {w : X | w ∈ (Z.support : Set X) ∧
      ∀ w' ∈ (Z.support : Set X), w ∈ closure {w'} → w' = w} => by
      by_cases hw : w.1 = pt0 x0
      · exact isGeneral_true _ fun s h => absurd hw h
      · have hwW : w.1 ∉ (x0.ker.support : Set X) := by
          rw [supp_ker_eq x0]; exact hw
        exact (nonvanishing_general_at f x0.ker n (hn₀ n hn) w.1 hwW).mono
          fun s hs _ => hs)
  refine hgenl.mono fun s hs => ?_
  refine dim_le_pred_of_generic Z _ le_sup_left d hd hdim ?_
  intro w hwZ hmax hwT
  have hwT' : w ∈ ((zeroSchemeOfSection X (tensorPowModule X L n) (sec s)).support : Set X) := by
    have : w ∈ ((Z ⊔ zeroSchemeOfSection X (tensorPowModule X L n) (sec s)).support : Set X) := hwT
    rw [Scheme.IdealSheafData.support_sup] at this
    exact this.2
  have hw : w = pt0 x0 := by
    by_contra hne
    exact hs ⟨w, hwZ, hmax⟩ hne hwT'
  rw [hw]
  exact (isClosed_pt0 x0).closure_eq

theorem exists_step [CharZero k] [IsProper f] (hL : Scheme.Modules.IsAmple X L)
    (x0 : Spec (.of k) ⟶ X) [IsClosedImmersion x0] (hx0 : x0 ≫ f = 𝟙 _) :
    ∃ n₀ : ℤ, ∀ n : ℤ, n₀ ≤ n → ∀ (g c : ℕ), c < g → ∀ Z : X.IdealSheafData, Inv f x0 g c Z →
      ∃ t : vanishingSections k f x0.ker L n,
        Inv f x0 g (c + 1) (Z ⊔ zeroSchemeOfSection X (tensorPowModule X L n) (sec t)) := by
  haveI : Infinite k := CharZero.infinite k
  obtain ⟨n₁, hn₁⟩ := bertini_point_step f hL x0 hx0
  obtain ⟨n₃, hn₃⟩ := bertini_dim_step f hL x0
  obtain ⟨n₂, hn₂⟩ := exists_bound_generatesOffSupport k f x0.ker L
    ((Stacks.AmpleBridge.isAmple_iff_isAmple X L).2 hL)
  refine ⟨max (max n₁ n₂) n₃, fun n hn g c hc Z hZ => ?_⟩
  haveI hinv := S16.isInvertible_of_module (tensorPowModule X L n)
  haveI : FiniteDimensional k (Stacks.Bertini.globalSections k f (tensorPowModule X L n)) :=
    KLOS.Serre.finiteDimensional_globalSections_invertible f _
  haveI : FiniteDimensional k (vanishingSections k f x0.ker L n) := inferInstance
  obtain ⟨ha, ⟨q, hq, hqs, hqd⟩, hZdim⟩ := hZ
  have h1 := S16.smooth_general_at f x0.ker Z n (hn₂ n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn))
  have h2 := hn₁ n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn) Z (g - c) (by omega) q hq hqs hqd
  have h3 := hn₃ n (le_trans (le_max_right _ _) hn) Z (g - c) (by omega) hZdim
  obtain ⟨t, ⟨ht1, q', hq', hq's, hq'd⟩, ht3⟩ := ((h1.and h2).and h3).exists
  refine ⟨t, ?_, ⟨q', hq', hq's, ?_⟩, ?_⟩
  · intro p hp
    have hmem : (Z ⊔ zeroSchemeOfSection X (tensorPowModule X L n) (sec t)).subschemeι p ∈
        ((Z ⊔ zeroSchemeOfSection X (tensorPowModule X L n) (sec t)).support : Set X) := by
      rw [← Scheme.IdealSheafData.range_subschemeι]; exact ⟨p, rfl⟩
    have hle : (Z ⊔ zeroSchemeOfSection X (tensorPowModule X L n) (sec t)).support ≤ Z.support := by
      rw [Scheme.IdealSheafData.support_sup]; exact inf_le_left
    have hmem' : (Z ⊔ zeroSchemeOfSection X (tensorPowModule X L n) (sec t)).subschemeι p ∈ Set.range Z.subschemeι := by
      rw [Scheme.IdealSheafData.range_subschemeι]; exact hle hmem
    obtain ⟨q₁, hq₁⟩ := hmem'
    exact ht1 p hp q₁ hq₁ (ha q₁ (by rw [hq₁]; exact hp))
  · have : g - c - 1 = g - (c + 1) := by omega
    rw [hq'd, this]
  · have : g - c - 1 = g - (c + 1) := by omega
    rw [← this]; exact ht3


theorem exists_cut [CharZero k] [IsProper f] (hL : Scheme.Modules.IsAmple X L) (hX : Smooth f)
    [IrreducibleSpace X] (g : ℕ) (hdim : topologicalKrullDim X = g)
    (x0 : Spec (.of k) ⟶ X) [IsClosedImmersion x0] (hx0 : x0 ≫ f = 𝟙 _) :
    ∃ n₀ : ℤ, ∀ n : ℤ, n₀ ≤ n → ∀ c : ℕ, c ≤ g →
      ∃ s : Fin c → vanishingSections k f x0.ker L n,
        Inv f x0 g c (cut ⊥ (fun _ : Fin c => tensorPowModule X L n) (fun i => sec (s i))) := by
  obtain ⟨n₀, hn₀⟩ := exists_step f hL x0 hx0
  refine ⟨n₀, fun n hn c => ?_⟩
  induction c with
  | zero =>
    intro _
    refine ⟨Fin.elim0, ?_⟩
    rw [cut_zero]
    exact inv_bot f hX g hdim x0 hx0
  | succ c ih =>
    intro hc
    obtain ⟨s, hs⟩ := ih (by omega)
    obtain ⟨t, ht⟩ := hn₀ n hn g c (by omega) _ hs
    refine ⟨Fin.cons t s, ?_⟩
    have : (fun i => sec ((Fin.cons t s : Fin (c+1) → vanishingSections k f x0.ker L n) i)) =
        Fin.cons (sec t) (fun i => sec (s i)) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    rw [this, cut_cons]
    exact ht


theorem exists_lift (x0 : Spec (.of k) ⟶ X) [IsClosedImmersion x0] (Z : X.IdealSheafData)
    (h : pt0 x0 ∈ (Z.support : Set X)) : ∃ σ : Spec (.of k) ⟶ Z.subscheme, σ ≫ Z.subschemeι = x0 := by
  have hW : x0.ker.radical = x0.ker := AlgebraicGeometry.radical_eq_of_isReduced _
  have hsub : x0.ker.support ≤ Z.support := by
    intro y hy
    have : y = pt0 x0 := by
      have := supp_ker_eq x0 ▸ (show y ∈ (x0.ker.support : Set X) from hy)
      exact this
    rw [this]; exact h
  have h2 := Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.1 hsub
  rw [Scheme.IdealSheafData.vanishingIdeal_support, hW] at h2
  refine ⟨IsClosedImmersion.lift Z.subschemeι x0 ?_, IsClosedImmersion.lift_fac _ _ _⟩
  rw [Scheme.IdealSheafData.ker_subschemeι]
  exact h2

theorem isNoetherian_of_fin {k : Type u} [Field k] {Y : Scheme.{u}} (g : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType g] [QuasiCompact g] : IsNoetherian Y := by
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian g
  haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace g
  exact {}

theorem final_props {k : Type u} [Field k] {Z : Scheme.{u}} (g : Z ⟶ Spec (.of k)) [Smooth g]
    [IsProper g] (hc : GeometricallyConnected g) (q : Z) (hq : ringKrullDim (Z.presheaf.stalk q) = 1)
    (hqc : IsClosed ({q} : Set Z)) :
    IsIntegral Z ∧ GeometricallyIrreducible g ∧ topologicalKrullDim Z = 1 := by
  haveI : IsNoetherian Z := isNoetherian_of_fin g
  have hirr : ∀ ⦃K : Type u⦄ [Field K] (y : Spec (.of K) ⟶ Spec (.of k)) ⦃Z' : Scheme.{u}⦄ (fst : Z' ⟶ Z)
      (snd : Z' ⟶ Spec (.of K)), CategoryTheory.IsPullback fst snd g y → IrreducibleSpace Z' := by
    intro K _ y Z' fst snd hP
    haveI : ConnectedSpace Z' := hc.geometrically_connectedSpace y fst snd hP
    haveI : Smooth snd := MorphismProperty.of_isPullback hP inferInstance
    haveI : LocallyOfFiniteType snd := inferInstance
    haveI : QuasiCompact snd := MorphismProperty.of_isPullback hP inferInstance
    haveI : IsNoetherian Z' := isNoetherian_of_fin snd
    exact AlgebraicGeometry.Abhyankar.irreducibleSpace_of_smooth_of_connectedSpace snd
  haveI : ConnectedSpace Z := hc.geometrically_connectedSpace (𝟙 _) (𝟙 Z) g
    (IsPullback.of_horiz_isIso ⟨by simp⟩)
  haveI : IrreducibleSpace Z := AlgebraicGeometry.Abhyankar.irreducibleSpace_of_smooth_of_connectedSpace g (k := k)
  haveI : IsNormal (Spec (.of k)) := isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed k)
  haveI : IsNormal Z := isNormal_of_smooth g
  haveI : IsReduced Z := inferInstance
  haveI : IsIntegral Z := isIntegral_of_irreducibleSpace_of_isReduced Z
  refine ⟨inferInstance, ⟨fun K _ y Z' fst snd hP => hirr y fst snd hP⟩, ?_⟩
  rw [← topologicalKrullDimAt_eq_topologicalKrullDim_of_equidimensional k Z g
    (TopologicalSpace.Equidimensional.of_preirreducibleSpace _) q,
    topologicalKrullDimAt_eq_krullDimOfRing_stalk k Z g q hqc, hq]


theorem lofp_of_lft {Y : Scheme.{u}} (g : Y ⟶ Spec (.of k)) [LocallyOfFiniteType g] :
    LocallyOfFinitePresentation g := by
  haveI := LocallyOfFiniteType.isLocallyNoetherian g
  infer_instance

theorem core_props [CharZero k] [IsProper f] (hX : Smooth f) (hirr : GeometricallyIrreducible f) (g : ℕ) (hg : 2 ≤ g)
    (hdim : topologicalKrullDim X = g)
    (A : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]
    [IsInvertibleModule X A]
    (hA : Scheme.Modules.IsAmple X A) (x0 : Spec (.of k) ⟶ X) [IsClosedImmersion x0]
    (n : ℕ) (hnpos : 0 < n) (t : Fin (g - 1) → Γ(tensorPowModule X A (n : ℤ), ⊤))
    (h : Inv f x0 g (g - 1) (cut ⊥ (fun _ : Fin (g - 1) => tensorPowModule X A (n : ℤ)) t)) :
    IsIntegral (cut ⊥ (fun _ : Fin (g - 1) => tensorPowModule X A (n : ℤ)) t).subscheme ∧
      Smooth ((cut ⊥ (fun _ : Fin (g - 1) => tensorPowModule X A (n : ℤ)) t).subschemeι ≫ f) ∧
      GeometricallyIrreducible
        ((cut ⊥ (fun _ : Fin (g - 1) => tensorPowModule X A (n : ℤ)) t).subschemeι ≫ f) ∧
      topologicalKrullDim
        (cut ⊥ (fun _ : Fin (g - 1) => tensorPowModule X A (n : ℤ)) t).subscheme = 1 ∧
      ∃ σ : Spec (.of k) ⟶
          (cut ⊥ (fun _ : Fin (g - 1) => tensorPowModule X A (n : ℤ)) t).subscheme,
        σ ≫ (cut ⊥ (fun _ : Fin (g - 1) => tensorPowModule X A (n : ℤ)) t).subschemeι = x0 := by
  set Zc := cut ⊥ (fun _ : Fin (g - 1) => tensorPowModule X A (n : ℤ)) t with hZc
  obtain ⟨ha, ⟨q, hq, hqs, hqd⟩, hZdim⟩ := h
  have hsm : Smooth (Zc.subschemeι ≫ f) := by
    haveI : LocallyOfFiniteType (Zc.subschemeι ≫ f) := inferInstance
    haveI := lofp_of_lft (Zc.subschemeι ≫ f)
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, eq_top_iff]
    rintro p -
    rw [← S16.smoothAt_iff_mem_smoothLocus]
    by_cases hp : Zc.subschemeι p ∈ x0.ker.support
    · have h1 : Zc.subschemeι p = pt0 x0 := by
        have := supp_ker_eq x0
        have hp' : Zc.subschemeι p ∈ (x0.ker.support : Set X) := hp
        rw [this] at hp'
        exact hp'
      have : p = q := Zc.subschemeι.isEmbedding.injective (h1.trans hq.symm)
      rw [this]; exact hqs
    · exact ha p hp
  have hampT : Scheme.Modules.IsAmple X (tensorPowModule X A (n : ℤ)) :=
    (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X _).2
      (KLOS.Link.Lift.isAmple_tensorPowModule A
        ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X A).1 hA) hnpos)
  haveI : IsProper (Zc.subschemeι ≫ f) := inferInstance
  have hqc : IsClosed ({q} : Set Zc.subscheme) := by
    rw [Zc.subschemeι.isClosedEmbedding.isClosed_iff_image_isClosed, Set.image_singleton, hq]
    exact isClosed_pt0 x0
  have hq1 : ringKrullDim (Zc.subscheme.presheaf.stalk q) = 1 := by
    rw [hqd]
    have : g - (g - 1) = 1 := by omega
    rw [this]; simp
  have hZ1 : topologicalKrullDim Zc.subscheme = 1 := by
    refine le_antisymm ?_ ?_
    · have : g - (g - 1) = 1 := by omega
      rw [this] at hZdim
      simpa using hZdim
    · have h1 := topologicalKrullDimAt_eq_krullDimOfRing_stalk k Zc.subscheme (Zc.subschemeι ≫ f) q hqc
      rw [hq1] at h1
      exact h1.symm.le.trans (_root_.topologicalKrullDimAt_le_topologicalKrullDim q)
  haveI : IsNormal (Spec (.of k)) := isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed k)
  haveI : IsNormal X := isNormal_of_smooth f
  have hconn : GeometricallyConnected (Zc.subschemeι ≫ f) := by
    refine geometricallyConnected_of_ample_sci f hirr
      (fun _ : Fin (g - 1) => tensorPowModule X A (n : ℤ)) (fun _ => hampT) t ?_ ?_
    · rw [hZ1]; exact zero_lt_one
    · rw [hZ1, hdim]
      have : g - 1 + 1 = g := by omega
      exact_mod_cast this
  obtain ⟨hint, hgi, hd⟩ := final_props (Zc.subschemeι ≫ f) hconn q hq1 hqc
  refine ⟨hint, hsm, hgi, hd, ?_⟩
  exact exists_lift x0 Zc (by
    rw [← hq]
    have : Zc.subschemeι q ∈ Set.range Zc.subschemeι := ⟨q, rfl⟩
    rwa [Scheme.IdealSheafData.range_subschemeι] at this)

theorem exists_ci_cut_general [CharZero k] [IsProper f] (hX : Smooth f)
    (hirr : GeometricallyIrreducible f) (g : ℕ) (hg : 2 ≤ g) (hdim : topologicalKrullDim X = g)
    (A : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]
    (hA : Scheme.Modules.IsAmple X A) (x0 : Spec (.of k) ⟶ X) [IsClosedImmersion x0]
    (hx0 : x0 ≫ f = 𝟙 _) :
    ∃ (n : ℕ) (_ : 0 < n) (s : Fin (g - 1) → Γ(KLOS.tpow X A n, ⊤)),
      IsIntegral (cut ⊥ (fun _ : Fin (g - 1) => KLOS.tpow X A n) s).subscheme ∧
      Smooth ((cut ⊥ (fun _ : Fin (g - 1) => KLOS.tpow X A n) s).subschemeι ≫ f) ∧
      GeometricallyIrreducible ((cut ⊥ (fun _ : Fin (g - 1) => KLOS.tpow X A n) s).subschemeι ≫ f) ∧
      topologicalKrullDim (cut ⊥ (fun _ : Fin (g - 1) => KLOS.tpow X A n) s).subscheme = 1 ∧
      ∃ σ : Spec (.of k) ⟶ (cut ⊥ (fun _ : Fin (g - 1) => KLOS.tpow X A n) s).subscheme,
        σ ≫ (cut ⊥ (fun _ : Fin (g - 1) => KLOS.tpow X A n) s).subschemeι = x0 := by
  haveI : IsInvertibleModule X A :=
    inferInstanceAs (SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A)
  haveI : IrreducibleSpace X := hirr.geometrically_irreducibleSpace (𝟙 _) (𝟙 X) f
    (IsPullback.of_horiz_isIso ⟨by simp⟩)
  obtain ⟨n₀, hn₀⟩ := exists_cut f hA hX g hdim x0 hx0
  set n : ℕ := max n₀.toNat 1 with hn_def
  have hnpos : 0 < n := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hn : n₀ ≤ (n : ℤ) := by
    have := Int.self_le_toNat n₀
    have h2 : n₀.toNat ≤ n := le_max_left _ _
    omega
  obtain ⟨s, hs⟩ := hn₀ n hn (g - 1) (by omega)
  have hcore := core_props f hX hirr g hg hdim A hA x0 n hnpos (fun i => sec (s i)) hs
  have hcut : cut ⊥ (fun _ : Fin (g - 1) => KLOS.tpow X A n)
      (fun i => (KLOS.Gen.tpowIso A n).inv.app ⊤ (sec (s i))) =
      cut ⊥ (fun _ : Fin (g - 1) => tensorPowModule X A (n : ℤ)) (fun i => sec (s i)) := by
    unfold cut
    congr 2
    funext i
    exact KLOS.GProofs.zeroSchemeOfSection_iso (KLOS.Gen.tpowIso A n).symm (sec (s i))
  refine ⟨n, hnpos, fun i => (KLOS.Gen.tpowIso A n).inv.app ⊤ (sec (s i)), ?_⟩
  rw [hcut]
  exact hcore

end KLOS.Bertini.CutAsm

end
