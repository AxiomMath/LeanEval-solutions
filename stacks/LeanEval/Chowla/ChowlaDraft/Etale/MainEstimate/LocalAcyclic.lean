module

public import LeanEval.Chowla.ChowlaDraft.Etale.MainEstimate.Boundary
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.ULA
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.ChartIndependent

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# N1-data, d3: local acyclicity of `f'` rel. `K` off the bad points

At a point of the special fibre outside `badSetZ`, the morphism `f' : X ⟶ S` is locally acyclic relative
to `K`.  Proof sketch (SS21 Lemma 2.4, BLUEPRINT-N1.md d3): at a point `(h₀, c)` of the affine chart with
`#{α : c₁f(α) + h₀(α) + c₂α^t = 0} ≤ t` the linear forms `h ↦ h(α)` are independent (Vandermonde,
`evalOn_injective`), at infinity use Lemma 2.4; this gives étale-local coordinates in which the
boundary is a union of coordinate hyperplanes, hence ULA (`ula_coordinate_model`, pointwise version of
`Pencil.pencil_local_isUniversallyLocallyAcyclicRelative`), then base change to `S` and
`Pencil.isLocallyAcyclicRelative_of_isUniversallyLocallyAcyclicRelative`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology

universe u

namespace ChowlaDraft
namespace LocalModel
namespace PencilData

attribute [local instance] HasDerivedCategory.standard

variable (k : Type u) [Field k] [IsAlgClosed k] (αs : Multiset k) (f : Polynomial k) (t : ℕ) (ℓ : ℕ)
  [Fact ℓ.Prime]

open scoped Classical in
/-- **Monotonicity of pre-charts in the base open.** A pre-chart over `V` through `x` gives one over any
larger `V' ⊇ V` (compose `φ` and `ρ` with the open immersions `homOfLE`). -/
noncomputable def _root_.ChowlaDraft.Pencil.PencilChartPre.mono {f g : Polynomial k} {t : ℕ}
    {C : Pencil.PencilCompactification k f g t} {V V' : (Pencil.pencilBase k).Opens}
    (hVV : V ≤ V') {x : ↥(C.π ⁻¹ᵁ V)} (c : Pencil.PencilChartPre C V x) :
    Pencil.PencilChartPre C V' ⟨x.1, C.π.preimage_mono hVV x.2⟩ where
  R := c.R
  r := c.r
  A := c.A
  isUnit_two := c.isUnit_two
  φ := c.φ ≫ C.Xbar.homOfLE (C.π.preimage_mono hVV)
  ψ := c.ψ
  ρ := c.ρ ≫ (Pencil.pencilBase k).homOfLE hVV
  mem_range := by
    obtain ⟨y, hy⟩ := c.mem_range
    refine ⟨y, ?_⟩
    obtain ⟨x, hx⟩ := x
    have : (c.φ ≫ C.Xbar.homOfLE (C.π.preimage_mono hVV)) y =
        C.Xbar.homOfLE (C.π.preimage_mono hVV) (c.φ y) := rfl
    rw [this, hy]
    exact Scheme.homOfLE_apply' _ _ _
  comm := by
    rw [Category.assoc, ← morphismRestrict_homOfLE, ← Category.assoc, c.comm]
    simp
    exact hVV
  T := c.T
  q := c.q
  p := c.p
  e := c.e
  isPullback_q := by simpa using c.isPullback_q
  isPullback_e := c.isPullback_e
  I := c.I
  u := c.u
  s := c.s
  norm_eq := c.norm_eq

open scoped Classical in
/-- **(S2, affine core, non-good part)** The case of `exists_pencilChartPre_famC` where `π x` lies outside
a good open `V` (i.e. over the non-good parameters, e.g. the fibre over `(1, 0)`).  In the chart
through `(h₀, c)` the forms `h ↦ h(α)`, `f(α) + h₀(α) = 0` (at most `t` of them as `x` is not bad) are
independent (Vandermonde, `Pencil/Linear.lean`); at infinity use `H_α|_{x₀=0} = {h(α)=0}`, plus `H_∞`. -/
theorem exists_pencilChartPre_famC_of_not_mem_good (hk : ringChar k ≠ 2) (hnd : αs.Nodup)
    (V : (Pencil.pencilBase k).Opens) (hV : Pencil.IsGoodOpen k f (gOf k αs) t V)
    (x : (pencilC k αs f t).Xbar) (hx : ∀ h₀ : BadSet αs f t, x ≠ badXbar k αs f t h₀)
    (hxV : (pencilC k αs f t).π x ∉ V)
    (hpi : (pencilC k αs f t).π x ∈ Set.range (specialPoint k ≫ baseToPencilBase k)) :
    Nonempty (Pencil.PencilChartPre (pencilC k αs f t) ⊤
      (⟨x, trivial⟩ : ↥((pencilC k αs f t).π ⁻¹ᵁ ⊤))) := by
  by_cases hx0 : (pencilC k αs f t).e.hom.base x ∈
      Proj.basicOpen (Pencil.projGrading k t) (MvPolynomial.X 0)
  · exact exists_pencilChartPre_famC_affine k αs f t hk hnd x hx hpi hx0
  · exact exists_pencilChartPre_famC_infty k αs f t hk hnd x hx hpi hx0

open scoped Classical in
/-- **(S2, affine core)** An affine SNC chart with unit multiplier of the compactified family
`ℙ^t_{𝔸²}` through any point `x` off the bad points `badXbar h₀`, over `V = ⊤`.  This generalizes
`Pencil.exists_pencilChartPre` (which is for the good open `V`): over the good open use that; the only
non-good fibre is over `(1,0)`, where in the affine chart through `(h₀, c)` the forms `h ↦ h(α)`,
`f(α) + h₀(α) = 0`, are independent as soon as there are `≤ t` of them (Vandermonde,
`evalOn_surjective`), and at infinity (`x₀ = 0`) the `H_α` restrict to `{h(α) = 0} ⊂ ℙ^{t-1}` plus `H_∞`. -/
theorem exists_pencilChartPre_famC (hk : ringChar k ≠ 2) (hnd : αs.Nodup)
    (x : (pencilC k αs f t).Xbar) (hx : ∀ h₀ : BadSet αs f t, x ≠ badXbar k αs f t h₀)
    (hpi : (pencilC k αs f t).π x ∈ Set.range (specialPoint k ≫ baseToPencilBase k)) :
    Nonempty (Pencil.PencilChartPre (pencilC k αs f t) ⊤
      (⟨x, trivial⟩ : ↥((pencilC k αs f t).π ⁻¹ᵁ ⊤))) := by
  classical
  obtain ⟨V, hV⟩ := Pencil.exists_goodOpen k f (gOf k αs) t (rootPoly_monic αs).ne_zero
  by_cases hxV : (pencilC k αs f t).π x ∈ V
  · have h2 : (2 : k) ≠ 0 := Ring.two_ne_zero hk
    obtain ⟨c⟩ := Pencil.exists_pencilChartPre (rootPoly_monic αs) h2 (pencilC k αs f t) V hV
      ⟨x, hxV⟩
    exact ⟨Pencil.PencilChartPre.mono k le_top c⟩
  · exact exists_pencilChartPre_famC_of_not_mem_good k αs f t hk hnd V hV x hx hxV hpi

open scoped Classical in
/-- **(S2)** The SNC chart (norm `u² · x₁ ⋯ x_r`) of `ℙ^t_{𝔸²}` through any point off the bad points. -/
theorem exists_pencilChart_famC (hk : ringChar k ≠ 2) (hnd : αs.Nodup)
    (x : (pencilC k αs f t).Xbar) (hx : ∀ h₀ : BadSet αs f t, x ≠ badXbar k αs f t h₀)
    (hpi : (pencilC k αs f t).π x ∈ Set.range (specialPoint k ≫ baseToPencilBase k)) :
    Nonempty (Pencil.PencilChart (pencilC k αs f t) ⊤
      (⟨x, trivial⟩ : ↥((pencilC k αs f t).π ⁻¹ᵁ ⊤))) := by
  obtain ⟨c⟩ := exists_pencilChartPre_famC k αs f t hk hnd x hx hpi
  exact c.nonempty_pencilChart

/-- **Pointwise étale locality of ULA** (the argument of `Pencil.ula_of_etale_cover`, at one point):
if `φ : W ⟶ X` is étale, `φ ≫ f` is universally locally acyclic relative to `φ⁻¹K`, then the base change
`pullback.snd f g` of `f` along any `g : S' ⟶ S` is locally acyclic relative to `pullback.fst⁻¹ K` at
every geometric point of `X ×_S S'` lying over a point of `φ(W)`. -/
theorem isLocallyAcyclicAt_pullback_of_etale {X S S' : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S)
    (K : smallEtaleDerivedCategory X) {W : Scheme.{u}} (φ : W ⟶ X) [Etale φ]
    (h : IsUniversallyLocallyAcyclicRelative (φ ≫ f) ((smallEtaleDerivedPullbackAb φ).obj K))
    (B : BigEtaleSite.{u}) (hX' : B.Contains (pullback f g)) (hS' : B.Contains S')
    (x' : GeometricPoint (pullback f g))
    (hx : pullback.fst f g (x'.hom.base (IsLocalRing.closedPoint x'.residueField)) ∈ Set.range φ.base) :
    IsLocallyAcyclicAt B hX' hS' (pullback.snd f g)
      ((smallEtaleDerivedPullbackAb (pullback.fst f g)).obj K) x' := by
  set p := x'.hom.base (IsLocalRing.closedPoint x'.residueField)
  let φ' : pullback (φ ≫ f) g ⟶ pullback f g :=
    pullback.lift (pullback.fst _ _ ≫ φ) (pullback.snd _ _) (by simp [pullback.condition])
  have hφ'fst : φ' ≫ pullback.fst f g = pullback.fst _ _ ≫ φ := pullback.lift_fst _ _ _
  have hφ'snd : φ' ≫ pullback.snd f g = pullback.snd _ _ := pullback.lift_snd _ _ _
  have hpb : IsPullback (pullback.fst (φ ≫ f) g) φ' φ (pullback.fst f g) :=
    IsPullback.of_bot (by rw [hφ'snd]; exact IsPullback.of_hasPullback (φ ≫ f) g)
      hφ'fst.symm (IsPullback.of_hasPullback f g)
  haveI : Etale φ' := MorphismProperty.of_isPullback hpb inferInstance
  obtain ⟨q, hq⟩ : ∃ q, φ'.base q = p := by
    obtain ⟨w, hw⟩ := hx
    obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback w p
      hw
    refine ⟨hpb.isoPullback.inv.base z, ?_⟩
    rw [← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_snd]
    exact hz
  obtain ⟨w', hw'⟩ := Pencil.exists_geometricPoint_map_etale φ' x' ⟨q, hq⟩
  have : Small.{u} ({pullback f g, S', pullback (φ ≫ f) g} : Set Scheme.{u}) := inferInstance
  let B' := BigEtaleSite.ofSet ({pullback f g, S', pullback (φ ≫ f) g} : Set Scheme.{u})
  have hX'' : B'.Contains (pullback f g) := BigEtaleSite.contains_ofSet _ (by simp)
  have hS'' : B'.Contains S' := BigEtaleSite.contains_ofSet _ (by simp)
  have hW'' : B'.Contains (pullback (φ ≫ f) g) := BigEtaleSite.contains_ofSet _ (by simp)
  rw [Pencil.isLocallyAcyclicAt_siteIndependent _ _ x' B B' hX' hS' hX'' hS'']
  have hW := h S' g B' hW'' hS'' w'
  rw [← hw']
  refine Pencil.isLocallyAcyclicAt_of_etale B' hW'' hX'' hS'' φ' (pullback.snd f g)
    (pullback.snd (φ ≫ f) g) hφ'snd _ _ ?_ w' hW
  exact ((smallEtaleDerivedPullbackAbCompIsoQhLift
      (smallEtalePullbackAbCompIso φ' (pullback.fst f g))).app K ≪≫
    eqToIso (congrArg (fun m => (smallEtaleDerivedPullbackAb m).obj K) hφ'fst) ≪≫
    ((smallEtaleDerivedPullbackAbCompIsoQhLift
      (smallEtalePullbackAbCompIso (pullback.fst (φ ≫ f) g) φ)).app K).symm)

/-- **(S1)** A point of the special fibre `Z` not in `badSetZ` maps to a point of `ℙ^t_{𝔸²}` which is not
one of the bad points `badXbar h₀` (the map `Z ⟶ ℙ^t_{𝔸²}` is injective: `Z` is `ℙ^t_{κ}` over the
closed point `(1,0)` of `𝔸²`, and `badPointZ h₀` is the unique point of `Z` over `badXbar h₀`). -/
theorem fst_famι_not_badXbar (z : GeometricPoint (famZ k αs f t))
    (hz : Disjoint (Set.range z.hom) (badSetZ k αs f t)) (h₀ : BadSet αs f t) :
    pullback.fst (pencilC k αs f t).π (baseToPencilBase k)
        ((famι k αs f t) (z.hom.base (IsLocalRing.closedPoint z.residueField))) ≠
      badXbar k αs f t h₀ := by
  intro hq
  have hc : specialPoint k ≫ baseToLine k = (zeroPoint k).hom :=
    geometricPointToStrictHenselization_comp (lineSite k) (Kummer.affLine k) (lineSite_contains k)
      (zeroPoint k)
  have hm : specialPoint k ≫ baseToPencilBase k =
      Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := k) (S₁ := Polynomial k)
        ![1, Polynomial.X]).toRingHom ≫ CommRingCat.ofHom (Polynomial.evalRingHom (0 : k))) := by
    rw [baseToPencilBase, ← Category.assoc, hc, Spec.map_comp]
    rfl
  haveI : IsClosedImmersion (specialPoint k ≫ baseToPencilBase k) := by
    rw [hm]
    refine IsClosedImmersion.spec_of_surjective _ fun a => ⟨MvPolynomial.C a, ?_⟩
    simp
  haveI : UniversallyInjective (specialPoint k ≫ baseToPencilBase k) := inferInstance
  have hpb : IsPullback (famι k αs f t ≫ pullback.fst (pencilC k αs f t).π (baseToPencilBase k))
      (pullback.snd (famF k αs f t) (specialPoint k)) (pencilC k αs f t).π
      (specialPoint k ≫ baseToPencilBase k) :=
    IsPullback.paste_horiz (IsPullback.of_hasPullback (famF k αs f t) (specialPoint k))
      (IsPullback.of_hasPullback (pencilC k αs f t).π (baseToPencilBase k)) |>.flip.flip
  haveI : UniversallyInjective (famι k αs f t ≫
      pullback.fst (pencilC k αs f t).π (baseToPencilBase k)) :=
    MorphismProperty.of_isPullback hpb.flip inferInstance
  have hinj := Scheme.Hom.injective (famι k αs f t ≫
      pullback.fst (pencilC k αs f t).π (baseToPencilBase k))
  have h1 : (famι k αs f t ≫ pullback.fst (pencilC k αs f t).π (baseToPencilBase k))
      (z.hom.base (IsLocalRing.closedPoint z.residueField)) =
      (famι k αs f t ≫ pullback.fst (pencilC k αs f t).π (baseToPencilBase k))
        (badPointZ k αs f t h₀) := by
    rw [badPointZ_map_Xbar, Scheme.Hom.comp_apply]; exact hq
  exact Set.disjoint_left.1 hz ⟨_, rfl⟩ ⟨h₀, (hinj h1).symm⟩

/-- A point of the special fibre `Z` maps to a point of `ℙ^t_{𝔸²}` over the special point `(1, 0)`. -/
theorem fst_famι_mem_range_specialPoint (z : famZ k αs f t) :
    (pencilC k αs f t).π (pullback.fst (pencilC k αs f t).π (baseToPencilBase k) ((famι k αs f t) z)) ∈
      Set.range (specialPoint k ≫ baseToPencilBase k) := by
  have hpb : IsPullback (famι k αs f t ≫ pullback.fst (pencilC k αs f t).π (baseToPencilBase k))
      (pullback.snd (famF k αs f t) (specialPoint k)) (pencilC k αs f t).π
      (specialPoint k ≫ baseToPencilBase k) :=
    IsPullback.paste_horiz (IsPullback.of_hasPullback (famF k αs f t) (specialPoint k))
      (IsPullback.of_hasPullback (pencilC k αs f t).π (baseToPencilBase k)) |>.flip.flip
  refine ⟨pullback.snd (famF k αs f t) (specialPoint k) z, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← hpb.w, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]

/-- **(S3) ULA of `K₀ = j_! L` from an SNC chart over `V = ⊤`.** `Pencil.ula_of_pencilChart` applies
verbatim: `famK₀ = j_! L` with `L = kummerSheafComplex (pencilNorm)` (the retraction `j_! L ◁ π_* Λ` is
`Pencil.exists_retract_coordSquare`).  The chart lives over `π⁻¹⊤ ⊂ ℙ^t_{𝔸²}`, so we compose with the open
immersions `(π⁻¹⊤).ι` and `⊤.ι`. -/
theorem ula_famK₀_of_pencilChart (hℓ2 : ℓ ≠ 2) (hk : ringChar k ≠ 2) (hℓK : IsUnit (ℓ : k))
    (x : ↥((pencilC k αs f t).π ⁻¹ᵁ ⊤))
    (c : Pencil.PencilChart (pencilC k αs f t) ⊤ x) :
    IsUniversallyLocallyAcyclicRelative (c.φ ≫ ((pencilC k αs f t).π ⁻¹ᵁ ⊤).ι ≫ (pencilC k αs f t).π)
      ((smallEtaleDerivedPullbackAb (c.φ ≫ ((pencilC k αs f t).π ⁻¹ᵁ ⊤).ι)).obj (famK₀ k αs f t ℓ)) := by
  classical
  have h2 : (2 : k) ≠ 0 := fun h => hk (by
    haveI : CharP k 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).2 (by simpa using h)
    exact ringChar.eq k 2)
  have hK : Pencil.IsExtensionByZero (pencilC k αs f t).j (famK₀ k αs f t ℓ)
      (Pencil.kummerSheafComplex (algebraMap (Pencil.FibreRing k t) (Pencil.AffineRing k f (gOf k αs) t)
        (Pencil.pencilNorm k f (gOf k αs) t)) ℓ) :=
    Pencil.isExtensionByZero_derivedExtensionByZeroAb _ _
  have hu := Pencil.ula_of_pencilChart k f (gOf k αs) t ℓ h2 hℓ2 hℓK (pencilC k αs f t)
    (famK₀ k αs f t ℓ) hK ⊤ x c
  have h3 := Pencil.isUniversallyLocallyAcyclicRelative_comp_isOpenImmersion _ (⊤ : (Pencil.pencilBase k).Opens).ι _ hu
  have h4 : c.φ ≫ (pencilC k αs f t).π ∣_ ⊤ ≫ (⊤ : (Pencil.pencilBase k).Opens).ι =
      c.φ ≫ ((pencilC k αs f t).π ⁻¹ᵁ ⊤).ι ≫ (pencilC k αs f t).π := by
    rw [morphismRestrict_ι]
  rw [Category.assoc, h4] at h3
  refine (Pencil.isUniversallyLocallyAcyclicRelative_congr_iso _ ?_).1 h3
  exact ((smallEtaleDerivedPullbackAbCompIsoQhLift
      (smallEtalePullbackAbCompIso c.φ ((pencilC k αs f t).π ⁻¹ᵁ ⊤).ι)).app (famK₀ k αs f t ℓ))

/-- **(S2 + S3) Étale-local ULA of `K₀ = j_! L` off the bad points** (SS21 Lemmas 2.4, 2.5, pointwise version
of `Pencil.pencil_local_isUniversallyLocallyAcyclicRelative`, over the whole of `𝔸²` instead of the good open).
Every point `x` of `ℙ^t_{𝔸²}` other than the bad points `badXbar h₀` has an étale neighbourhood
`φ : W ⟶ ℙ^t_{𝔸²}` with `φ ≫ π` universally locally acyclic relative to `φ⁻¹ K₀`.
Sub-steps (to be handed out, cf. `Pencil.PencilChart`, `Pencil.exists_pencilChart`, `Pencil.ula_of_pencilChart`):
* (S2) an SNC chart `Pencil.PencilChart (pencilC) ⊤ x` for `x` off the bad points: the forms `h ↦ h(α)`,
  `α ∈ αs`, `f(α) + h₀(α) + c₂α^t = 0` are independent when `≤ t` of them vanish (Vandermonde,
  `evalOn_surjective`), and at infinity use `H_∞`; so the boundary is relative SNC over the `c`-line;
* (S3) ULA from the chart for `j_!L` (not `j_!(cover_*Λ)`): `ula_coordinate_model` for `kummerPushforward`
  plus the summand/triangle lemma `0 → Λ → cover_*Λ → L → 0` (split since `ℓ ≠ 2`), `j_!Λ` being ULA by the
  same coordinate model. -/
theorem exists_etale_ula_famK₀ (hℓ2 : ℓ ≠ 2) (hk : ringChar k ≠ 2) (hℓK : IsUnit (ℓ : k))
    (hnd : αs.Nodup) (x : (pencilC k αs f t).Xbar) (hx : ∀ h₀ : BadSet αs f t, x ≠ badXbar k αs f t h₀)
    (hpi : (pencilC k αs f t).π x ∈ Set.range (specialPoint k ≫ baseToPencilBase k)) :
    ∃ (W : Scheme.{u}) (φ : W ⟶ (pencilC k αs f t).Xbar) (_ : Etale φ), x ∈ Set.range φ.base ∧
      IsUniversallyLocallyAcyclicRelative (φ ≫ (pencilC k αs f t).π)
        ((smallEtaleDerivedPullbackAb φ).obj (famK₀ k αs f t ℓ)) := by
  obtain ⟨c⟩ := exists_pencilChart_famC k αs f t hk hnd x hx hpi
  refine ⟨c.W, c.φ ≫ ((pencilC k αs f t).π ⁻¹ᵁ ⊤).ι, inferInstance, ?_, ?_⟩
  · obtain ⟨w, hw⟩ := c.mem_range
    refine ⟨w, ?_⟩
    rw [Scheme.Hom.comp_apply, hw]
    rfl
  · have h := ula_famK₀_of_pencilChart k αs f t ℓ hℓ2 hk hℓK _ c
    exact h

/-- **d3. Local acyclicity off the bad points.** -/
theorem famK_isLocallyAcyclicAt {k : Type u} [Field k] [IsAlgClosed k] {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ2 : ℓ ≠ 2) (hk : ringChar k ≠ 2) (hℓK : IsUnit (ℓ : k))
    {αs : Multiset k} (hnd : αs.Nodup) (f : Polynomial k) {t : ℕ} (htd : t ≤ Multiset.card αs)
    (z : GeometricPoint (famZ k αs f t)) (hz : Disjoint (Set.range z.hom) (badSetZ k αs f t)) :
    IsLocallyAcyclicAt (famSite k αs f t) (famSite_containsX k αs f t) (famSite_containsS k αs f t)
      (famF k αs f t) (famK k αs f t ℓ) (z.map (famι k αs f t)) := by
  obtain ⟨W, φ, hφ, hxW, hula⟩ := exists_etale_ula_famK₀ k αs f t ℓ hℓ2 hk hℓK hnd _
    (fst_famι_not_badXbar k αs f t z hz) (fst_famι_mem_range_specialPoint k αs f t _)
  haveI := hφ
  exact isLocallyAcyclicAt_pullback_of_etale (pencilC k αs f t).π (baseToPencilBase k)
    (famK₀ k αs f t ℓ) φ hula (famSite k αs f t) (famSite_containsX k αs f t)
    (famSite_containsS k αs f t) (z.map (famι k αs f t)) hxW

end PencilData
end LocalModel
end ChowlaDraft
