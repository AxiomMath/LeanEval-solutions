module

public import LeanEval.Chowla.ChowlaDraft.Etale.MainEstimate.Boundary
public import LeanEval.Chowla.ChowlaDraft.Etale.MainEstimate.MilnorChart

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# N1-data, d7: the bad point lies in the chart

`chartAffineX (ρ (badPoint h₀)) = badXbar h₀` (comparison of homogeneous primes), and hence the
bad point `badPointX h₀` of `X` has a preimage in the chart `C = 𝔸^{t+1} ×_{𝔸¹} S`
(`exists_milnorChart_point`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace ChowlaDraft
namespace LocalModel
namespace PencilData

variable (k : Type u) [Field k] [IsAlgClosed k] (αs : Multiset k) (f : Polynomial k) (t : ℕ)

/-- `eval_{(h₀,0)} ∘ ρ♯ ∘ dehom = badEval`. -/
theorem eval_badPoint_comp_chartRho_comp_dehom (h₀ : Fin t → k) :
    ((MvPolynomial.eval (badPoint h₀)).comp (chartRho k t)).comp
        (ChowlaDraft.Pencil.dehom (Pencil.BaseRing k) t) = badEval k t h₀ := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · have hb : (MvPolynomial.eval (badPoint h₀)).comp (chartBase k t) = MvPolynomial.eval ![1, 0] := by
      refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
      · simp [chartBase]
      · fin_cases i <;> simp [chartBase, badPoint]
    have := RingHom.congr_fun hb r
    simpa [ChowlaDraft.Pencil.dehom, ChowlaDraft.Pencil.dehomCoord, chartRho, badEval] using this
  · refine Fin.cases ?_ (fun j => ?_) i
    · simp [ChowlaDraft.Pencil.dehom, ChowlaDraft.Pencil.dehomCoord, badEval]
    · simp [ChowlaDraft.Pencil.dehom, ChowlaDraft.Pencil.dehomCoord, chartRho, badEval, badPoint]

open ProjectiveSpectrum HomogeneousLocalization in
/-- The image of the point `(1, 0, h₀)` of `𝔸^t × 𝔸²` in the chart is the bad point `badXbar h₀`. -/
theorem chartAffineX_chartRhoSpec_closedPt (h₀ : BadSet αs f t) :
    chartAffineX k αs f t (chartRhoSpec k t (Kummer.closedPt t (badPoint h₀.1))) =
      badXbar k αs f t h₀ := by
  classical
  set hh := h₀.1 with hhh
  let 𝒜 := Pencil.projGrading k t
  have hX0 : (MvPolynomial.X 0 : MvPolynomial (Fin (t + 1)) (Pencil.BaseRing k)) ∈ 𝒜 1 :=
    ChowlaDraft.Pencil.X_zero_mem_gr _ _
  let y := chartRhoSpec k t (Kummer.closedPt t (badPoint hh))
  let y'' := Spec.map (CommRingCat.ofHom (ChowlaDraft.Pencil.chartEquiv (Pencil.BaseRing k) t).toRingHom) y
  let q := (Proj.basicOpenIsoSpec 𝒜 (MvPolynomial.X 0) hX0 one_pos).inv y''
  have hq : Proj.basicOpenToSpec 𝒜 (MvPolynomial.X 0) q = y'' := by
    have h := (Proj.basicOpenIsoSpec 𝒜 (MvPolynomial.X 0) hX0 one_pos).inv_hom_id
    calc Proj.basicOpenToSpec 𝒜 (MvPolynomial.X 0) q
        = ((Proj.basicOpenIsoSpec 𝒜 (MvPolynomial.X 0) hX0 one_pos).inv ≫
          (Proj.basicOpenIsoSpec 𝒜 (MvPolynomial.X 0) hX0 one_pos).hom) y'' := rfl
      _ = y'' := by rw [h]; rfl
  have hP1 : chartAffineX k αs f t y = q.1 := rfl
  rw [hP1]
  refine ProjectiveSpectrum.ext (HomogeneousIdeal.ext' fun i x hx => ?_)
  let Z : NumDenSameDeg 𝒜 (Submonoid.powers (MvPolynomial.X 0 : MvPolynomial (Fin (t + 1)) (Pencil.BaseRing k))) :=
    ⟨i, ⟨x, hx⟩, ⟨MvPolynomial.X 0 ^ i, by simpa using SetLike.pow_mem_graded i hX0⟩, ⟨i, rfl⟩⟩
  have hq' : (ProjectiveSpectrum.Proj.toSpec 𝒜 (MvPolynomial.X 0)).base q = y'' := hq
  have h1 := ProjectiveSpectrum.Proj.mk_mem_toSpec_base_apply 𝒜 q Z
  rw [hq'] at h1
  have h2 : (HomogeneousLocalization.mk Z ∈ y''.asIdeal) ↔ badEval k t hh x = 0 := by
    have hmk : ChowlaDraft.Pencil.chartEquiv (Pencil.BaseRing k) t (HomogeneousLocalization.mk Z) =
        ChowlaDraft.Pencil.dehom (Pencil.BaseRing k) t x :=
      ChowlaDraft.Pencil.chartEquiv_mk (Pencil.BaseRing k) t i x hx
    show ChowlaDraft.Pencil.chartEquiv (Pencil.BaseRing k) t (HomogeneousLocalization.mk Z) ∈
      (Kummer.closedPt t (badPoint hh)).asIdeal.comap (chartRho k t) ↔ _
    rw [hmk]
    show chartRho k t (ChowlaDraft.Pencil.dehom (Pencil.BaseRing k) t x) ∈ RingHom.ker (MvPolynomial.eval (badPoint hh)) ↔ _
    rw [RingHom.mem_ker]
    have := RingHom.congr_fun (eval_badPoint_comp_chartRho_comp_dehom k t hh) x
    simp only [RingHom.comp_apply] at this
    rw [this]
  have h3 : x ∈ (badXbar k αs f t h₀).asHomogeneousIdeal ↔ badEval k t hh x = 0 := by
    constructor
    · intro hx'
      exact badHomogeneousIdeal_le_ker k t hh hx'
    · intro hx'
      exact Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨i, hx⟩ hx'
  rw [h3, ← h2, h1]

/-- The closed point `(h₀, 0)` of `𝔸^{t+1}` and the closed point of `S` have the same image in `𝔸¹`. -/
theorem pencilMap_closedPt_badPoint (h₀ : Fin t → k) :
    Kummer.pencilMap t k (Kummer.closedPt t (badPoint h₀)) =
      baseToLine k (specialPoint k (default : Spec (CommRingCat.of k))) := by
  have hc : specialPoint k ≫ baseToLine k = (zeroPoint k).hom :=
    geometricPointToStrictHenselization_comp (lineSite k) (Kummer.affLine k) (lineSite_contains k)
      (zeroPoint k)
  have h1 : baseToLine k (specialPoint k (default : Spec (CommRingCat.of k))) =
      (zeroPoint k).hom (default : Spec (CommRingCat.of k)) := by
    rw [← hc]; rfl
  rw [h1]
  refine PrimeSpectrum.ext (Ideal.ext fun p => ?_)
  have hp : (default : Spec (CommRingCat.of k)).asIdeal = ⊥ := by
    haveI := (default : Spec (CommRingCat.of k)).isPrime
    exact Ideal.eq_bot_of_prime _
  change Polynomial.aeval (R := k) (MvPolynomial.X (Fin.last t) : MvPolynomial (Fin (t + 1)) k) p ∈
      RingHom.ker (MvPolynomial.eval (badPoint h₀)) ↔
    Polynomial.eval 0 p ∈ (default : Spec (CommRingCat.of k)).asIdeal
  rw [hp, RingHom.mem_ker, Ideal.mem_bot]
  have : (MvPolynomial.eval (badPoint h₀)).comp
      (Polynomial.aeval (R := k) (MvPolynomial.X (Fin.last t) : MvPolynomial (Fin (t + 1)) k)).toRingHom =
      Polynomial.evalRingHom 0 := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_ <;> simp [badPoint]
  have h2 := RingHom.congr_fun this p
  rw [show (MvPolynomial.eval (badPoint h₀)) ((Polynomial.aeval (MvPolynomial.X (Fin.last t))) p) =
    Polynomial.eval 0 p by simpa using h2]

/-- `Z ⟶ X ⟶ ℙ^t_{𝔸²}` is injective on points. -/
theorem injective_famι_comp_fst :
    Function.Injective (famι k αs f t ≫ pullback.fst (pencilC k αs f t).π (baseToPencilBase k)) := by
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
  exact Scheme.Hom.injective (famι k αs f t ≫
      pullback.fst (pencilC k αs f t).π (baseToPencilBase k))

/-- The bad point lies in the chart `C = 𝔸^{t+1} ×_{𝔸¹} S`: there is `w ∈ C` over it, mapping to
`badPoint h₀ ∈ 𝔸^{t+1}`. -/
theorem exists_milnorChart_point (h₀ : BadSet αs f t) :
    ∃ w : milnorChart k t, milnorChartHom k αs f t w = badPointX k αs f t h₀ ∧
      pullback.fst (Kummer.pencilMap t k) (baseToLine k) w = Kummer.closedPt t (badPoint h₀.1) := by
  obtain ⟨w, hw1, hw2⟩ := Scheme.Pullback.exists_preimage_pullback (Kummer.closedPt t (badPoint h₀.1))
    (specialPoint k (default : Spec (CommRingCat.of k))) (pencilMap_closedPt_badPoint k t h₀.1)
  refine ⟨w, ?_, hw1⟩
  have hF : famF k αs f t (milnorChartHom k αs f t w) =
      specialPoint k (default : Spec (CommRingCat.of k)) := by
    rw [← Scheme.Hom.comp_apply, milnorChartHom_comp_famF]; exact hw2
  have hfst : pullback.fst (pencilC k αs f t).π (baseToPencilBase k) (milnorChartHom k αs f t w) =
      badXbar k αs f t h₀ := by
    rw [← Scheme.Hom.comp_apply, milnorChartHom_comp_fst_eq, Scheme.Hom.comp_apply, hw1]
    exact chartAffineX_chartRhoSpec_closedPt k αs f t h₀
  obtain ⟨z1, hz1, -⟩ := Scheme.Pullback.exists_preimage_pullback (milnorChartHom k αs f t w)
    (default : Spec (CommRingCat.of k)) hF
  have : z1 = badPointZ k αs f t h₀ := by
    refine injective_famι_comp_fst k αs f t ?_
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hz1, hfst, badPointZ_fst, badPointX_fst]
  rw [← hz1, this, badPointZ_fst]

end PencilData
end LocalModel
end ChowlaDraft
