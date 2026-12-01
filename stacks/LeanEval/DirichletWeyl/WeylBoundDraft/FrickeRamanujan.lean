module

public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinTwistedRamanujan
public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinTwistedMoebius

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FrickeRamanujan
open Complex ArithmeticFunction EisensteinResidueSums EisensteinTwistedMoebius

/-- The ordinary finite Ramanujan sum, with the same positive additive phase. -/
def ordinary (r : ℕ) [NeZero r] (n : ℤ) : ℂ :=
  ∑ a : (ZMod r)ˣ, ZMod.stdAddChar ((n : ZMod r)*(a : ZMod r))

lemma one_modOne (a : ZMod 1) : (1 : DirichletCharacter ℂ 1) a = 1 := by
  rw [Subsingleton.elim a 1,map_one]

lemma gauss_one (n : ℤ) : gaussTransform (1 : DirichletCharacter ℂ 1) n = 1 := by
  simp only [gaussTransform,Fintype.sum_unique,one_modOne,one_mul]
  calc
    _ = ZMod.stdAddChar (0 : ZMod 1) := congrArg (ZMod.stdAddChar (N := 1)) (Subsingleton.elim _ _)
    _ = 1 := AddChar.map_zero_eq_one _

lemma ordinary_eq (r : ℕ) [NeZero r] (n : ℤ) :
    ordinary r n = EisensteinTwistedRamanujan.ramanujan (r := r)
      (1 : DirichletCharacter ℂ 1) n := by
  unfold ordinary EisensteinTwistedRamanujan.ramanujan
  simp only [one_modOne,one_mul]
  change ordinary r n = ordinary (1*r) n
  congr 1
  omega

/-- The ordinary finite identity holds for every signed frequency, including zero. -/
theorem divisor_formula (r : ℕ) [NeZero r] (n : ℤ) :
    ordinary r n = ∑ ell ∈ r.divisors, if ell ∣ n.natAbs then
      (ell : ℂ)*(moebius (r/ell) : ℂ) else 0 := by
  rw [ordinary_eq,EisensteinTwistedRamanujan.ramanujan_divisor_formula]
  simp only [gauss_one,mul_one,one_modOne]

/-- Finite arithmetic coefficient for the cusp-zero channel, without a Gauss transform. -/
def divisorAF {q : ℕ} (θ : DirichletCharacter ℂ q) (n : ℤ) : ArithmeticFunction ℂ :=
  ⟨fun ell => if ell ∈ n.natAbs.divisors then (ell : ℂ)*θ (ell : ZMod q) else 0,
    by simp⟩

/-- Genuine character-weighted Ramanujan coefficients are the actual Dirichlet convolution. -/
theorem convolution {q : ℕ} (θ : DirichletCharacter ℂ q) (r : ℕ) [NeZero r]
    {n : ℤ} (hn : n ≠ 0) :
    θ (r : ZMod q)*ordinary r n = (divisorAF θ n * mobiusTwist θ) r := by
  classical
  rw [divisor_formula,Finset.mul_sum,ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b => divisorAF θ n a*mobiusTwist θ b)]
  apply Finset.sum_congr rfl
  intro ell hell
  have hN : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn
  have he := Nat.dvd_of_mem_divisors hell
  change θ (r : ZMod q)*(if ell ∣ n.natAbs then _ else 0) =
    (if ell ∈ n.natAbs.divisors then _ else 0)*((moebius (r/ell) : ℂ)*θ ((r/ell : ℕ) : ZMod q))
  by_cases heN : ell ∣ n.natAbs
  · rw [ite_eq_left heN,ite_eq_left (Nat.mem_divisors.mpr ⟨heN,hN⟩)]
    have ht : θ (ell : ZMod q)*θ ((r/ell : ℕ) : ZMod q)=θ (r : ZMod q) := by
      rw [←map_mul,←Nat.cast_mul,Nat.mul_div_cancel' he]
    rw [show (ell:ℂ)*θ (ell:ZMod q)*((moebius (r/ell):ℂ)*θ ((r/ell:ℕ):ZMod q)) =
      (ell:ℂ)*(moebius (r/ell):ℂ)*(θ (ell:ZMod q)*θ ((r/ell:ℕ):ZMod q)) by ring,ht]
    ring
  · rw [ite_eq_right heN,ite_eq_right (fun h => heN (Nat.dvd_of_mem_divisors h)),mul_zero,zero_mul]

end DirichletWeylBound.FrickeRamanujan
