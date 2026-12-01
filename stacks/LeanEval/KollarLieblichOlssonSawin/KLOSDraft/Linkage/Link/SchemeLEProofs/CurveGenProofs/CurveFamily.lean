module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.ZeroLocus
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.SchemeLEProofs.CurveGenProofs.CurveFamilyLin
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.SchemeLEProofs.CurveGenProofs.CurveFamilyAlg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.SchemeLEProofs.CurveGenProofs.CurveFamilyChart

set_option maxSynthPendingDepth 3

/-!
# Hyperplane sections of an abstract proper curve (the Hilbert-irreducibility geometry)

Let `Y` be an integral proper `k`-curve (`char k = 0`), `N` an invertible module on `Y` without a
nowhere vanishing global section, and `e₀, e₁, …, eₙ ∈ Γ(Y, N)` sections without common zero.  Over
the affine space `𝔸ⁿ` of parameters `a`, consider the sections `e₀ + Σ aᵢ eᵢ`.  The incidence
variety `{(y, a) : (e₀ + Σ aᵢ eᵢ)(y) = 0} ⊂ Y × 𝔸ⁿ` is integral and generically finite over `𝔸ⁿ`;
its function field is generated over `k(a)` by a primitive element with minimal polynomial `Φ`, and
over a dense open of `𝔸ⁿ` the zero locus of the section is `Spec k[X]/Φ(a, X)`: a single point as
soon as `Φ(a, X)` is irreducible.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample

universe u

namespace KLOS.Link.SLE.Gen

open KLOS.Link.Lift

variable {k : Type u} [Field k]

/-- **Curve leaf.**  See the module docstring.  `N` having no nowhere vanishing global section is
the form in which "`φ_V` is nonconstant" is used (an ample `N` on a proper curve has none). -/
theorem exists_family_curve [CharZero k] {Y : Scheme.{u}} (g : Y ⟶ Spec (.of k)) [IsIntegral Y]
    [IsProper g] (hdim : topologicalKrullDim Y = 1) (N : Y.Modules) [IsInvertibleModule Y N]
    {n : ℕ} (e₀ : Stacks.Bertini.globalSections k g N) (e : Fin n → Stacks.Bertini.globalSections k g N)
    (hbpf : ∀ y : Y, y ∈ Stacks.Ample.nonvanishingLocus N (secA e₀) ∨
      ∃ i, y ∈ Stacks.Ample.nonvanishingLocus N (secA (e i)))
    (hnc : ∀ u : Γ(N, ⊤), Stacks.Ample.nonvanishingLocus N u ≠ Set.univ) :
    ∃ (Φ : Polynomial (MvPolynomial (Fin n) k)) (G : MvPolynomial (Fin n) k),
      Irreducible Φ ∧ 0 < Φ.natDegree ∧ G ≠ 0 ∧
      ∀ a : Fin n → k, MvPolynomial.eval a G ≠ 0 → Irreducible (Φ.map (MvPolynomial.eval a)) →
        ∃ y : Y, KLOS.Bertini.zeroLocus N (secA (e₀ + ∑ i, a i • e i)) = {y} := by
  classical
  -- some `eⱼ ≠ 0`
  by_cases hex : ∃ j, e j ≠ 0
  swap
  · exfalso
    push Not at hex
    apply hnc (secA e₀)
    refine Set.eq_univ_of_forall fun y => ?_
    rcases hbpf y with h | ⟨i, hi⟩
    · exact h
    · exfalso
      rw [hex i] at hi
      have h0 : secA (0 : Stacks.Bertini.globalSections k g N) = (0 : Γ(N, ⊤)) := rfl
      rw [h0, Stacks.Ample.nonvanishingLocus_zero] at hi
      exact hi
  obtain ⟨j, hj⟩ := hex
  have hnvZ : ∀ (s : Stacks.Bertini.globalSections k g N) (y : Y),
      y ∈ Stacks.Ample.nonvanishingLocus N (secA s) ↔
        y ∉ KLOS.Bertini.zeroLocus N (secA s) := by
    intro s y
    rw [← compl_nonvanishingLocus_eq N (secA s)]; simp
  obtain ⟨B, _, _, _, _, σ, φ, htr, hφj, hfin, hz⟩ := exists_chart g hdim N (e j) hj
  -- the finitely many points outside the chart
  have hΔ : ∀ y : Y, ∃ g : MvPolynomial (Fin n) k, g ≠ 0 ∧ ∀ a : Fin n → k,
      MvPolynomial.eval a g ≠ 0 → y ∉ KLOS.Bertini.zeroLocus N (secA (e₀ + ∑ i, a i • e i)) := by
    intro y
    obtain ⟨V, _, _, ev, hev⟩ := exists_fibre_functional g N y
    have hne : ev e₀ ≠ 0 ∨ ∃ i, ev (e i) ≠ 0 := by
      rcases hbpf y with h | ⟨i, hi⟩
      · left
        exact fun h0 => (hnvZ e₀ y).1 h ((hev e₀).2 h0)
      · right
        exact ⟨i, fun h0 => (hnvZ (e i) y).1 hi ((hev (e i)).2 h0)⟩
    obtain ⟨g', hg', hg'a⟩ := exists_poly_ne_zero_of_family (k := k) (ev e₀) (fun i => ev (e i)) hne
    refine ⟨g', hg', fun a ha hy => hg'a a ha ?_⟩
    have : ev (e₀ + ∑ i, a i • e i) = ev e₀ + ∑ i, a i • ev (e i) := by
      rw [map_add, map_sum]; simp only [map_smul]
    rw [← this]
    exact (hev _).1 hy
  choose gΔ hgΔ hgΔa using hΔ
  let Δ : Finset Y := hfin.toFinset
  let GΔ : MvPolynomial (Fin n) k := ∏ y ∈ Δ, gΔ y
  have hGΔ : GΔ ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun y _ => hgΔ y)
  have hlin : ∀ a : Fin n → k, φ (e₀ + ∑ i, a i • e i) = φ e₀ + ∑ i, a i • φ (e i) := by
    intro a
    rw [map_add, map_sum]; simp only [map_smul]
  -- zero locus of the member `a` off the chart
  have hoff : ∀ a : Fin n → k, MvPolynomial.eval a GΔ ≠ 0 → ∀ y : Y, y ∉ Set.range σ →
      y ∉ KLOS.Bertini.zeroLocus N (secA (e₀ + ∑ i, a i • e i)) := by
    intro a ha y hy
    have hyΔ : y ∈ Δ := hfin.mem_toFinset.mpr hy
    have : MvPolynomial.eval a (gΔ y) ≠ 0 := by
      have := ha
      simp only [GΔ, map_prod] at this
      exact (Finset.prod_ne_zero_iff.mp this) y hyΔ
    exact hgΔa y a this
  -- if the member is a unit on the chart it is nowhere vanishing
  have hcov : ∀ a : Fin n → k, MvPolynomial.eval a GΔ ≠ 0 →
      IsUnit (φ e₀ + ∑ i, a i • φ (e i)) → False := by
    intro a hGa hu
    apply hnc (secA (e₀ + ∑ i, a i • e i))
    refine Set.eq_univ_of_forall fun y => (hnvZ _ y).2 ?_
    by_cases hy : y ∈ Set.range σ
    · obtain ⟨p, rfl⟩ := hy
      intro hzp
      rw [hz, hlin] at hzp
      exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hzp hu)
    · exact hoff a hGa y hy
  have hnu : ∀ h : MvPolynomial (Fin n) k, h ≠ 0 →
      ∃ a : Fin n → k, MvPolynomial.eval a h ≠ 0 ∧ ¬ IsUnit (φ e₀ + ∑ i, a i • φ (e i)) := by
    intro h hh
    by_contra hcon
    push Not at hcon
    have hprod : h * GΔ ≠ 0 := mul_ne_zero hh hGΔ
    obtain ⟨a, ha⟩ : ∃ a : Fin n → k, MvPolynomial.eval a (h * GΔ) ≠ 0 := by
      by_contra hcon'
      push Not at hcon'
      exact hprod (MvPolynomial.funext (fun x => by simpa using hcon' x))
    rw [map_mul] at ha
    exact hcov a (right_ne_zero_of_mul ha) (hcon a (left_ne_zero_of_mul ha))
  obtain ⟨Φ, G, hΦ, hd, hG, hspec⟩ := exists_irreducible_poly_of_family htr (φ e₀)
    (fun i => φ (e i)) j hφj hnu
  refine ⟨Φ, G * GΔ, hΦ, hd, mul_ne_zero hG hGΔ, fun a ha hirr => ?_⟩
  rw [map_mul] at ha
  obtain ⟨p, hp⟩ := hspec a (left_ne_zero_of_mul ha) hirr
  refine ⟨σ p, ?_⟩
  ext y
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hy
    by_cases hyr : y ∈ Set.range σ
    · obtain ⟨q, rfl⟩ := hyr
      rw [hz, hlin] at hy
      have : q ∈ {q : PrimeSpectrum B | φ e₀ + ∑ i, a i • φ (e i) ∈ q.asIdeal} := hy
      rw [hp] at this
      rw [Set.mem_singleton_iff.mp this]
    · exact absurd hy (hoff a (right_ne_zero_of_mul ha) y hyr)
  · rintro rfl
    rw [hz, hlin]
    have : p ∈ {q : PrimeSpectrum B | φ e₀ + ∑ i, a i • φ (e i) ∈ q.asIdeal} := by
      rw [hp]; rfl
    exact this

end KLOS.Link.SLE.Gen

end
