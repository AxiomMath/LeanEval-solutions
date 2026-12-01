module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeEisensteinIntegration
public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeEisensteinKernel
public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeRamanujanSeries

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FrickeEisensteinFourier
open Complex MeasureTheory PoincareSeries PoincareFourier NonholomorphicEisenstein
open FrickeEisensteinIndex FrickeEisensteinKernel FrickeEisensteinIntegration
open EisensteinNonzeroKernel
variable {q : ℕ} [NeZero q]

omit [NeZero q] in
lemma sum_factor (χ : DirichletCharacter ℂ q) (s : ℂ) (n : ℤ) (d : Modulus q) :
    (∑ a : (ZMod (d.val:ℕ))ˣ, factor χ s n d a) =
      (q:ℂ)^(-s)*((χ⁻¹)^2) ((d.val:ℕ):ZMod q)*FrickeRamanujan.ordinary d.val n := by
  simp only [factor,FrickeRamanujan.ordinary,Finset.mul_sum]

/-- Every actual signed Fourier integral, after the true primitive-row bijection. -/
theorem coefficient_geometric (χ : DirichletCharacter ℂ q) (hq : q≠1)
    {s : ℂ} (hs : 1<s.re) (n : ℤ) (y : ℝ) (hy : 0<y) :
    FrickeEisensteinIntegration.coefficient χ s n y hy =
      ∑' d : Modulus q, ((q:ℂ)^(-s)*((χ⁻¹)^2) ((d.val:ℕ):ZMod q)*
        FrickeRamanujan.ordinary d.val n)*∫ v : ℝ, powerFourierKernel s (d.val:ℝ) y n v := by
  let F := summandIntegral χ s n y hy
  have hF : Summable F := summable_summandIntegral χ hs n y hy
  have hI : Summable (fun u : Index q => F (equiv hq u)) := hF.comp_injective (equiv hq).injective
  rw [coefficient_eq_tsum χ hs n y hy,←(equiv hq).tsum_eq F]
  change (∑' u : Index q, F (equiv hq u))=_
  rw [hI.tsum_sigma]
  apply tsum_congr
  intro d
  have hd := hI.sigma_factor d
  rw [hd.tsum_prod,tsum_fintype]
  have he (a : (ZMod (d.val:ℕ))ˣ) (k : ℤ) : F (equiv hq ⟨d,a,k⟩) =
      ∫ x : ℝ in 0..1,
        PoincareSeries.matrixTerm (χ⁻¹) 0 (heightPower s)
          (FrickeEisensteinRows.representative (indexRow ⟨d,a,k⟩))
          (FrickeMatrix.W q • point x y hy)*phase (-(n:ℝ)*x) := by
    dsimp only [F,summandIntegral,integrand]
    have hu : equiv hq ⟨d,a,k⟩=coset (FrickeEisensteinRows.representative (indexRow ⟨d,a,k⟩)) := rfl
    simp only [hu,summand,term_coset]
  simp_rw [he,(hasSum_row_integrals χ (s:=s) (by linarith) n d _ y hy).tsum_eq]
  rw [←Finset.sum_mul,sum_factor]

omit [NeZero q] in
lemma term_zero_of_not_coprime (θ : DirichletCharacter ℂ q) (n : ℤ) (z : ℂ)
    (d : ℕ+) (hd : ¬Nat.Coprime q (d:ℕ)) : FrickeRamanujanSeries.term θ n z d=0 := by
  have ht : θ ((d:ℕ):ZMod q)=0 := by
    apply θ.map_nonunit
    intro h
    have hcop : IsCoprime (q:ℤ) ((d:ℕ):ℤ) :=
      (ZMod.coe_int_isUnit_iff_isCoprime _ _).mp (by simpa only [Int.cast_natCast] using h)
    exact hd hcop.natCoprime
  simp [FrickeRamanujanSeries.term,ht]

/-- Noncoprime moduli contribute zero; no bad prime factor has been discarded. -/
lemma modulus_series (θ : DirichletCharacter ℂ q) {n : ℤ} (hn : n≠0)
    {z : ℂ} (hz : 1<z.re) :
    (∑' d : Modulus q, FrickeRamanujanSeries.term θ n z d.val) =
      FrickeRamanujanSeries.divisorPolynomial θ n z/θ.LFunction z := by
  rw [←FrickeRamanujanSeries.series_eq θ hn hz]
  apply tsum_subtype_eq_of_support_subset (s := {d : ℕ+ | Nat.Coprime q (d:ℕ)})
  intro d hd
  by_contra hc
  exact hd (term_zero_of_not_coprime θ n z d hc)

/-- Exact cusp-zero arithmetic factor; the level power is q^(-s). -/
def arithmeticFactor (χ : DirichletCharacter ℂ q) (n : ℤ) (s : ℂ) : ℂ :=
  (q:ℂ)^(-s)*FrickeRamanujanSeries.divisorPolynomial ((χ⁻¹)^2) n (2*s)/((χ⁻¹)^2).LFunction (2*s)

/-- The actual nonzero Fourier coefficient has no Gauss factor, at every permitted level. -/
theorem coefficient_nonzero (χ : DirichletCharacter ℂ q) (hq : q≠1)
    {s : ℂ} (hs : 1<s.re) {n : ℤ} (hn : n≠0) (y : ℝ) (hy : 0<y) :
    FrickeEisensteinIntegration.coefficient χ s n y hy =
      (2*(Real.pi:ℂ)^s/Gamma s)*((|(n:ℝ)|:ℝ):ℂ)^(s-1/2)*
        (Real.sqrt y:ℂ)*BesselK.K (s-1/2) (2*Real.pi*|(n:ℝ)| * y)*arithmeticFactor χ n s := by
  have he : FrickeEisensteinIntegration.coefficient χ s n y hy =
      ((2*(Real.pi:ℂ)^s/Gamma s)*((|(n:ℝ)|:ℝ):ℂ)^(s-1/2)*
        (Real.sqrt y:ℂ)*BesselK.K (s-1/2) (2*Real.pi*|(n:ℝ)| * y)*(q:ℂ)^(-s))*
      ∑' d : Modulus q, FrickeRamanujanSeries.term ((χ⁻¹)^2) n (2*s) d.val := by
    rw [coefficient_geometric χ hq hs n y hy,←tsum_mul_left]
    apply tsum_congr
    intro d
    have hd : (0:ℝ)<d.val := by exact_mod_cast d.val.pos
    rw [integral_powerFourierKernel (by linarith) hd hy (by exact_mod_cast hn)]
    simp only [FrickeRamanujanSeries.term,ofReal_natCast]
    ring
  rw [he,modulus_series _ hn (by simp; linarith)]
  unfold arithmeticFactor
  ring

end DirichletWeylBound.FrickeEisensteinFourier
