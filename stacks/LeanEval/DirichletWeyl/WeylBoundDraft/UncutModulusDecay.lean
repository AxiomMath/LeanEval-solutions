module

public import LeanEval.DirichletWeyl.WeylBoundDraft.UncutPrimalTerms
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoupledPlusGlobalBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoupledMinusSmallArgument
public import LeanEval.DirichletWeyl.WeylBoundDraft.NaturalModulusPowers
public import LeanEval.DirichletWeyl.WeylBoundDraft.PositivePowerLattice

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.UncutModulusDecay
open Complex UncutPrimalTerms CoupledPoissonWeight

/-- Both genuine uncut spatial weights decay in the modulus and each positive primal coordinate. -/
theorem exists_spatial_pair_bound : ∃C : ℝ,0<C ∧
    ∀{q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d c : ℝ) (n : Fin 3 → ℕ+),
      1≤T → 0<d → 0<c →
      ‖plus χ T d c n‖+‖minus χ T d c n‖≤
        C*T^9*(q:ℝ)^6/d^4*((n 0:ℝ)^(-7/4:ℝ)*(n 1:ℝ)^(-7/4:ℝ)*(n 2:ℝ)^(-7/4:ℝ))/c^(3/2:ℝ) := by
  obtain ⟨C₁,hC₁,hb₁⟩ := CoupledPlusGlobalBound.exists_transform_bound
  obtain ⟨C₂,hC₂,hb₂⟩ := CoupledMinusSmallArgument.exists_transform_global_bound
  refine ⟨(C₁+C₂)*(4*Real.pi)^(3/2:ℝ),by positivity,?_⟩
  intro q _ χ T d c n hT hd hc
  have hx : point n∈positive := fun i => zero_lt_one.trans_le (point_one_le n i)
  have hp : 0<point n 0*point n 1*point n 2 := mul_pos (mul_pos (hx 0) (hx 1)) (hx 2)
  have hs : 0<Real.sqrt (point n 0*point n 1*point n 2) := Real.sqrt_pos.mpr hp
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hy₁ := firstVariable_pos (q:=q) hx
  have hy₂ := secondVariable_pos (q:=q) hd hx
  have harg := besselArgument_pos hc hx
  have hpow : T^8≤T^9 := pow_le_pow_right₀ hT (by norm_num)
  have hpair : ‖CoupledPlusInterior.transform χ T (firstVariable q (point n)) (secondVariable q d (point n)) (besselArgument c (point n))‖+
      ‖CoupledMinusDecay.transform χ T (firstVariable q (point n)) (secondVariable q d (point n)) (besselArgument c (point n))‖≤
      (C₁+C₂)*T^9*(firstVariable q (point n))^(-2:ℝ)*(secondVariable q d (point n))^(-2:ℝ)*(besselArgument c (point n))^(3/2:ℝ) := by
    have hp₁ := hb₁ χ T _ _ _ hT hy₁ hy₂ harg
    have hp₂ := hb₂ χ T _ _ _ hT hy₁ hy₂ harg
    calc
      _ ≤ C₁*T^9*(firstVariable q (point n))^(-2:ℝ)*(secondVariable q d (point n))^(-2:ℝ)*(besselArgument c (point n))^(3/2:ℝ)+
          C₂*T^9*(firstVariable q (point n))^(-2:ℝ)*(secondVariable q d (point n))^(-2:ℝ)*(besselArgument c (point n))^(3/2:ℝ) := by
        apply add_le_add (hp₁.trans ?_) hp₂
        gcongr
      _ = _ := by ring
  have hnorm : ‖plus χ T d c n‖+‖minus χ T d c n‖≤
      (1/Real.sqrt (point n 0*point n 1*point n 2))*(
        ‖CoupledPlusInterior.transform χ T (firstVariable q (point n)) (secondVariable q d (point n)) (besselArgument c (point n))‖+
        ‖CoupledMinusDecay.transform χ T (firstVariable q (point n)) (secondVariable q d (point n)) (besselArgument c (point n))‖) := by
    unfold plus minus
    simp only [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,norm_ofNat,norm_I,mul_one]
    have h := div_le_div_of_nonneg_left (norm_nonneg
      (CoupledPlusInterior.transform χ T (firstVariable q (point n)) (secondVariable q d (point n)) (besselArgument c (point n)))) hs (by linarith : Real.sqrt (point n 0*point n 1*point n 2)≤Real.sqrt (point n 0*point n 1*point n 2)*2)
    calc
      _ ≤ ‖CoupledPlusInterior.transform χ T (firstVariable q (point n)) (secondVariable q d (point n)) (besselArgument c (point n))‖/Real.sqrt (point n 0*point n 1*point n 2)+
          ‖CoupledMinusDecay.transform χ T (firstVariable q (point n)) (secondVariable q d (point n)) (besselArgument c (point n))‖/Real.sqrt (point n 0*point n 1*point n 2) := add_le_add h le_rfl
      _ = _ := by ring
  calc
    _ ≤ (1/Real.sqrt (point n 0*point n 1*point n 2))*
        ((C₁+C₂)*T^9*(firstVariable q (point n))^(-2:ℝ)*(secondVariable q d (point n))^(-2:ℝ)*(besselArgument c (point n))^(3/2:ℝ)) :=
      hnorm.trans (mul_le_mul_of_nonneg_left hpair (by positivity))
    _ = _ := by
      unfold besselArgument firstVariable secondVariable
      have he := WideBesselScalar.normalization_power hp hc
      have hn := NaturalModulusPowers.natural_power_eq hq hd (hx 0) (hx 1) (hx 2)
      calc
        _ = (C₁+C₂)*T^9*((point n 0/q)^(-2:ℝ)*(d^2*point n 1*point n 2/(q:ℝ)^2)^(-2:ℝ))*
            ((1/Real.sqrt (point n 0*point n 1*point n 2))*(4*Real.pi*Real.sqrt (point n 0*point n 1*point n 2)/c)^(3/2:ℝ)) := by ring
        _ = ((C₁+C₂)*(4*Real.pi)^(3/2:ℝ))*T^9*
            ((point n 0/q)^(-2:ℝ)*(d^2*point n 1*point n 2/(q:ℝ)^2)^(-2:ℝ)*(point n 0*point n 1*point n 2)^(1/4:ℝ))/c^(3/2:ℝ) := by rw [he];ring
        _ = _ := by rw [hn];dsimp only [point];ring

/-- The literal original summand on the joint positive modulus/d/primal lattice. -/
def term {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) (b : Bool)
    (v : PositivePowerLattice.Index) : ℂ := by
  letI : NeZero v.1.val := ⟨v.1.ne_zero⟩
  exact UncutPrimalTerms.term (r:=v.1.val) χ T b v.2

/-- Actual separate-sign norm mass has a summable five-variable polynomial majorant. -/
theorem exists_term_pair_bound : ∃C : ℝ,0<C ∧
    ∀{q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ),1≤T →
      ∀v : PositivePowerLattice.Index,
      ‖term χ T false v‖+‖term χ T true v‖≤
        C*T^9*(q:ℝ)^6*PositivePowerLattice.weight (3/2) (7/4) v := by
  obtain ⟨C,hC,hb⟩ := exists_spatial_pair_bound
  refine ⟨2*C,by positivity,?_⟩
  intro q _ χ T hT v
  let : NeZero v.1.val := ⟨v.1.ne_zero⟩
  have hq : (1:ℝ)≤q := by exact_mod_cast NeZero.pos q
  have hd : (1:ℝ)≤v.2.1 := by exact_mod_cast v.2.1.property
  have hr : (0:ℝ)<v.1 := by positivity
  have hc : (0:ℝ)<(q*v.1.val:ℕ) := by exact_mod_cast NeZero.pos (q*v.1.val)
  have hp : 0≤(v.2.2 0:ℝ)^(-7/4:ℝ)*(v.2.2 1:ℝ)^(-7/4:ℝ)*(v.2.2 2:ℝ)^(-7/4:ℝ) := by positivity
  have hs := hb χ T v.2.1 ((q*v.1.val:ℕ):ℝ) v.2.2 hT (by positivity) hc
  have hm := NaturalModulusPowers.majorant hq hd hr hp
  calc
    _ ≤ 2*(‖plus χ T v.2.1 ((q*v.1.val:ℕ):ℝ) v.2.2‖+
        ‖minus χ T v.2.1 ((q*v.1.val:ℕ):ℝ) v.2.2‖) := norm_term_pair_le χ T v.2
    _ ≤ 2*(C*T^9*(q:ℝ)^6/(v.2.1:ℝ)^4*
        ((v.2.2 0:ℝ)^(-7/4:ℝ)*(v.2.2 1:ℝ)^(-7/4:ℝ)*(v.2.2 2:ℝ)^(-7/4:ℝ))/((q*v.1.val:ℕ):ℝ)^(3/2:ℝ)) := mul_le_mul_of_nonneg_left hs (by norm_num)
    _ = (2*C*T^9)*((q:ℝ)^6/(v.2.1:ℝ)^4*
        ((v.2.2 0:ℝ)^(-7/4:ℝ)*(v.2.2 1:ℝ)^(-7/4:ℝ)*(v.2.2 2:ℝ)^(-7/4:ℝ))/((q:ℝ)*(v.1:ℝ))^(3/2:ℝ)) := by rw [Nat.cast_mul];ring
    _ ≤ (2*C*T^9)*((q:ℝ)^6*((v.1:ℝ)^(-3/2:ℝ)*((v.2.1:ℝ)^(-7/4:ℝ)*
        ((v.2.2 0:ℝ)^(-7/4:ℝ)*(v.2.2 1:ℝ)^(-7/4:ℝ)*(v.2.2 2:ℝ)^(-7/4:ℝ))))) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by
      simp only [PositivePowerLattice.weight,PositivePowerLattice.primal,PositivePowerLattice.coordinate,Fin.prod_univ_three]
      ring

end DirichletWeylBound.UncutModulusDecay
