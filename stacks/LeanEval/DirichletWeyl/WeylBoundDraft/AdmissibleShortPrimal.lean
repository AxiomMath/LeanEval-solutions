module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortTransform
public import LeanEval.DirichletWeyl.WeylBoundDraft.UncutPrimalTerms
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortModulusScalar

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortPrimal
open Complex CoupledPoissonWeight UncutPrimalTerms MultidimensionalPoisson KloostermanPoisson

/-- Both original sign transforms, with their own exact constants and reciprocal square root. -/
def spatial {q : ℕ} (χ : DirichletCharacter ℂ q) (b : Bool) (T Δ d c : ℝ) (n : Fin 3→ℕ+) : ℂ :=
  AdmissibleShortTransform.transform χ b T Δ (firstVariable q (point n))
    (secondVariable q d (point n)) (besselArgument c (point n))/
      (Real.sqrt (point n 0*point n 1*point n 2):ℂ)

/-- Literal dyadic weight for the new test; no Poisson transfer is presumed. -/
def dyadicWeight {q : ℕ} (χ : DirichletCharacter ℂ q) (b : Bool) (T Δ d c : ℝ)
    (s : DyadicSeries.Scale) (x : Space) : ℂ :=
  ((DyadicPoisson.value s x/Real.sqrt (x 0*x 1*x 2):ℝ):ℂ)*
    AdmissibleShortTransform.transform χ b T Δ (firstVariable q x) (secondVariable q d x) (besselArgument c x)

lemma dyadic_sample {q : ℕ} (χ : DirichletCharacter ℂ q) (b : Bool) (T Δ d c : ℝ)
    (s : DyadicSeries.Scale) (n : Fin 3→ℕ+) :
    dyadicWeight χ b T Δ d c s (point n)=(DyadicPoisson.value s (point n):ℂ)*spatial χ b T Δ d c n := by
  simp only [dyadicWeight,spatial,Complex.ofReal_div]
  ring

/-- Actual old arithmetic weights, coprimality, 1/c and the external 2/d coefficient. -/
def fixedTerm {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (b : Bool) (T Δ : ℝ) (v : PrimalPositiveLattice.Index) : ℂ :=
  if v.1.val.Coprime q then (PrimalOuterDecay.coefficient v.1.val:ℂ)*
    ((if b then weightMinus (r:=r) χ (frequencyVector (integerPoint v.2))
      else weightPlus (r:=r) χ (frequencyVector (integerPoint v.2)))*
      spatial χ b T Δ v.1 ((q*r:ℕ):ℝ) v.2/((q*r:ℕ):ℂ)) else 0

/-- Joint lattice of every positive modulus multiple, d, and three original primal indices. -/
def term {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (b : Bool) (T Δ : ℝ) (v : PositivePowerLattice.Index) : ℂ := by
  letI : NeZero v.1.val := ⟨v.1.ne_zero⟩
  exact fixedTerm (r:=v.1.val) χ b T Δ v.2

lemma norm_fixedTerm_le {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (b : Bool) (T Δ : ℝ) (v : PrimalPositiveLattice.Index) :
    ‖fixedTerm (r:=r) χ b T Δ v‖≤(2/(v.1:ℝ))*‖spatial χ b T Δ v.1 ((q*r:ℕ):ℝ) v.2‖ := by
  have hc : (0:ℝ)<(q*r:ℕ) := by exact_mod_cast NeZero.pos (q*r)
  have hw : ‖if b then weightMinus (r:=r) χ (frequencyVector (integerPoint v.2))
      else weightPlus (r:=r) χ (frequencyVector (integerPoint v.2))‖≤((q*r:ℕ):ℝ) := by
    cases b
    · exact PrimalBlockSupport.norm_weightPlus_le χ _
    · exact PrimalBlockSupport.norm_weightMinus_le χ _
  unfold fixedTerm
  split
  · rw [norm_mul,norm_div,norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (PrimalOuterDecay.coefficient_nonneg _)]
    have he : PrimalOuterDecay.coefficient v.1.val=2/(v.1:ℝ) := by unfold PrimalOuterDecay.coefficient;ring
    rw [he]
    calc
      _ ≤ (2/(v.1:ℝ))*(((q*r:ℕ):ℝ)*‖spatial χ b T Δ v.1 ((q*r:ℕ):ℝ) v.2‖/((q*r:ℕ):ℝ)) := by gcongr
      _ = _ := by field_simp
  · simp only [norm_zero]
    positivity

/-- Exact spatial decay c^(-3/2), d^(-4) and each primal coordinate to power -7/4. -/
theorem exists_spatial_bound : ∃C : ℝ,0<C ∧ ∀{q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)
    (b : Bool)(T Δ d c : ℝ)(n : Fin 3→ℕ+),1≤Δ → Δ≤T → 0<d → 0<c →
    ‖spatial χ b T Δ d c n‖≤C*Δ*T^9*(q:ℝ)^6/d^4*
      ((n 0:ℝ)^(-7/4:ℝ)*(n 1:ℝ)^(-7/4:ℝ)*(n 2:ℝ)^(-7/4:ℝ))/c^(3/2:ℝ) := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortTransform.exists_bound
  refine ⟨C*(4*Real.pi)^(3/2:ℝ),by positivity,?_⟩
  intro q _ χ b T Δ d c n hΔ hDT hd hc
  have hx : point n∈positive := fun i => zero_lt_one.trans_le (point_one_le n i)
  have hp : 0<point n 0*point n 1*point n 2 := mul_pos (mul_pos (hx 0) (hx 1)) (hx 2)
  have hs : 0<Real.sqrt (point n 0*point n 1*point n 2) := Real.sqrt_pos.mpr hp
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  rw [spatial,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
  calc
    _ ≤ (C*Δ*T^9*(firstVariable q (point n))^(-2:ℝ)*(secondVariable q d (point n))^(-2:ℝ)*
        (besselArgument c (point n))^(3/2:ℝ))/Real.sqrt (point n 0*point n 1*point n 2) :=
      div_le_div_of_nonneg_right (hb χ b T Δ _ _ _ hΔ hDT (firstVariable_pos hx)
        (secondVariable_pos hd hx) (besselArgument_pos hc hx)) hs.le
    _ = _ := by
      unfold besselArgument firstVariable secondVariable
      have he := WideBesselScalar.normalization_power hp hc
      have hn := NaturalModulusPowers.natural_power_eq hq hd (hx 0) (hx 1) (hx 2)
      calc
        _ = C*Δ*T^9*((point n 0/q)^(-2:ℝ)*(d^2*point n 1*point n 2/(q:ℝ)^2)^(-2:ℝ))*
            ((1/Real.sqrt (point n 0*point n 1*point n 2))*(4*Real.pi*Real.sqrt (point n 0*point n 1*point n 2)/c)^(3/2:ℝ)) := by ring
        _ = (C*(4*Real.pi)^(3/2:ℝ))*Δ*T^9*
            ((point n 0/q)^(-2:ℝ)*(d^2*point n 1*point n 2/(q:ℝ)^2)^(-2:ℝ)*(point n 0*point n 1*point n 2)^(1/4:ℝ))/c^(3/2:ℝ) := by rw [he];ring
        _ = _ := by rw [hn];dsimp only [point];ring

/-- The literal summand gains d^(-5) after its original outer coefficient. -/
theorem exists_fixed_bound : ∃C : ℝ,0<C ∧ ∀{q r : ℕ}[NeZero q][NeZero r](χ : DirichletCharacter ℂ q)
    (b : Bool)(T Δ : ℝ),1≤Δ → Δ≤T → ∀v : PrimalPositiveLattice.Index,
    ‖fixedTerm (r:=r) χ b T Δ v‖≤C*Δ*T^9*(q:ℝ)^6/(v.1:ℝ)^5*
      ((v.2 0:ℝ)^(-7/4:ℝ)*(v.2 1:ℝ)^(-7/4:ℝ)*(v.2 2:ℝ)^(-7/4:ℝ))/((q*r:ℕ):ℝ)^(3/2:ℝ) := by
  obtain ⟨C,hC,hb⟩ := exists_spatial_bound
  refine ⟨2*C,by positivity,?_⟩
  intro q r _ _ χ b T Δ hΔ hDT v
  have hc : (0:ℝ)<(q*r:ℕ) := by exact_mod_cast NeZero.pos (q*r)
  apply (norm_fixedTerm_le χ b T Δ v).trans
  apply (mul_le_mul_of_nonneg_left (hb χ b T Δ v.1 _ v.2 hΔ hDT (by positivity) hc) (by positivity)).trans_eq
  ring

/-- Both signs are bounded on the full five-variable lattice by one summable product. -/
theorem exists_term_bound : ∃C : ℝ,0<C ∧ ∀{q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)
    (b : Bool)(T Δ : ℝ),1≤Δ → Δ≤T → ∀v : PositivePowerLattice.Index,
    ‖term χ b T Δ v‖≤C*Δ*T^9*(q:ℝ)^6*PositivePowerLattice.weight (3/2) (7/4) v := by
  obtain ⟨C,hC,hb⟩ := exists_fixed_bound
  refine ⟨C,hC,?_⟩
  intro q _ χ b T Δ hΔ hDT v
  let : NeZero v.1.val := ⟨v.1.ne_zero⟩
  have hq : (1:ℝ)≤q := by exact_mod_cast NeZero.pos q
  have hd : (1:ℝ)≤v.2.1 := by exact_mod_cast v.2.1.property
  have hp : 0≤(v.2.2 0:ℝ)^(-7/4:ℝ)*(v.2.2 1:ℝ)^(-7/4:ℝ)*(v.2.2 2:ℝ)^(-7/4:ℝ) := by positivity
  have hT : 0<T := zero_lt_one.trans_le (hΔ.trans hDT)
  have hm := ShortModulusScalar.majorant hq hd (show (0:ℝ)<v.1 by positivity) hp
  calc
    _ ≤ C*Δ*T^9*(q:ℝ)^6/(v.2.1:ℝ)^5*
        ((v.2.2 0:ℝ)^(-7/4:ℝ)*(v.2.2 1:ℝ)^(-7/4:ℝ)*(v.2.2 2:ℝ)^(-7/4:ℝ))/((q*v.1.val:ℕ):ℝ)^(3/2:ℝ) :=
      hb χ b T Δ hΔ hDT v.2
    _ = (C*Δ*T^9)*((q:ℝ)^6/(v.2.1:ℝ)^5*
        ((v.2.2 0:ℝ)^(-7/4:ℝ)*(v.2.2 1:ℝ)^(-7/4:ℝ)*(v.2.2 2:ℝ)^(-7/4:ℝ))/((q:ℝ)*(v.1:ℝ))^(3/2:ℝ)) := by rw [Nat.cast_mul];ring
    _ ≤ (C*Δ*T^9)*((q:ℝ)^6*((v.1:ℝ)^(-3/2:ℝ)*((v.2.1:ℝ)^(-7/4:ℝ)*
        ((v.2.2 0:ℝ)^(-7/4:ℝ)*(v.2.2 1:ℝ)^(-7/4:ℝ)*(v.2.2 2:ℝ)^(-7/4:ℝ))))) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by
      simp only [PositivePowerLattice.weight,PositivePowerLattice.primal,PositivePowerLattice.coordinate,Fin.prod_univ_three]
      ring

end DirichletWeylBound.AdmissibleShortPrimal
