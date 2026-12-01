module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddFinite
public import Mathlib.NumberTheory.DirichletCharacter.Bounds

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaRamifiedOddFinite
open Matrix UpperHalfPlane Complex CongruenceSubgroup
open TernaryThetaLattice TernaryThetaInvariant TernaryGaussianLattice TernaryThetaOddSchwartz

variable {q : ℕ}

/-- Actual ramified finite coefficient, using the original character and original level-q² lattice. -/
def finite (χ : DirichletCharacter ℂ q) (v : Lattice (q*q)) : ℂ := χ (v.val 0:ZMod q)

lemma finite_norm [NeZero q] (χ : DirichletCharacter ℂ q) (v : Lattice (q*q)) : ‖finite χ v‖≤1 :=
  DirichletCharacter.norm_le_one χ _

/-- Actual arithmetic conjugation at level q² fixes the diagonal residue modulo q. -/
lemma diagonal_residue (g : Gamma0 (q*q)) (v : Lattice (q*q)) :
    ((action g v).val 0:ZMod q)=(v.val 0:ZMod q) := by
  have hq : (q:ℤ)∣((q*q:ℕ):ℤ) := ⟨q,by push_cast;ring⟩
  have hg : (g.val 1 0:ZMod q)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hq.trans (lower_dvd g))
  have hv : (v.val 2:ZMod q)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hq.trans v.property)
  have hd : g.val 0 0*g.val 1 1-g.val 0 1*g.val 1 0=1 := by
    simpa only [Matrix.det_fin_two] using g.val.property
  have hd' : (g.val 0 0:ZMod q)*(g.val 1 1:ZMod q)=1 := by
    have h := congrArg (fun a : ℤ=>(a:ZMod q)) hd
    push_cast at h
    simpa only [hg,mul_zero,sub_zero] using h
  change (((g.val 0 0*g.val 1 1+g.val 0 1*g.val 1 0)*v.val 0+
    g.val 0 1*g.val 1 1*v.val 2-g.val 0 0*g.val 1 0*v.val 1:ℤ):ZMod q)=_
  push_cast
  rw [hg,hv,hd']
  ring

lemma finite_action (χ : DirichletCharacter ℂ q) (g : Gamma0 (q*q)) (v : Lattice (q*q)) :
    finite χ (action g v)=finite χ v := by
  unfold finite
  rw [diagonal_residue]

/-- Literal conductor-supported character times the genuine odd real Schwartz test. -/
def term (χ : DirichletCharacter ℂ q) (z τ : ℍ) (v : Lattice (q*q)) : ℂ :=
  finite χ v*test z τ (real v.val)

lemma summable_term [NeZero q] (χ : DirichletCharacter ℂ q) (z τ : ℍ) : Summable (term χ z τ) := by
  apply Summable.of_norm
  apply (TernaryThetaOddFinite.summable_test (q*q) z τ).norm.of_nonneg_of_le (fun _=>norm_nonneg _)
  intro v
  rw [term,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (finite_norm χ v)

def raw (χ : DirichletCharacter ℂ q) (z τ : ℍ) : ℂ := ∑'v : Lattice (q*q),term χ z τ v

/-- Conventional negative-half-weight scaling of the actual ramified odd test. -/
def normalized (χ : DirichletCharacter ℂ q) (z τ : ℍ) : ℂ :=
  ((τ.im^(3/2:ℝ):ℝ):ℂ)*raw χ z τ

lemma finite_reflection (χ : DirichletCharacter ℂ q) (v : Lattice (q*q)) :
    finite χ (TernaryThetaOddFinite.reflection (q*q) v)=χ (-1)*finite χ v := by
  change χ ((-v.val 0:ℤ):ZMod q)=χ (-1)*χ (v.val 0:ZMod q)
  rw [Int.cast_neg,neg_eq_neg_one_mul,map_mul]

lemma term_reflection (χ : DirichletCharacter ℂ q) (z τ : ℍ) (v : Lattice (q*q)) :
    term χ (J • z) τ (TernaryThetaOddFinite.reflection (q*q) v)=χ (-1)*term χ z τ v := by
  rw [term,finite_reflection,TernaryThetaOddFinite.real_reflection,test_sigma,term,mul_assoc]

/-- Source parity is dictated by the ORIGINAL χ(-1), with no auxiliary character. -/
lemma raw_reflection (χ : DirichletCharacter ℂ q) (z τ : ℍ) :
    raw χ (J • z) τ=χ (-1)*raw χ z τ := by
  unfold raw
  rw [←(TernaryThetaOddFinite.reflection (q*q)).tsum_eq (fun v=>term χ (J • z) τ v)]
  simp_rw [term_reflection,tsum_mul_left]

lemma normalized_reflection (χ : DirichletCharacter ℂ q) (z τ : ℍ) :
    normalized χ (J • z) τ=χ (-1)*normalized χ z τ := by
  rw [normalized,raw_reflection,normalized]
  ring

lemma term_action (χ : DirichletCharacter ℂ q) (g : Gamma0 (q*q)) (z τ : ℍ) (v : Lattice (q*q)) :
    term χ (g.val • z) τ (action g v)=term χ z τ v := by
  rw [term,finite_action]
  have hv : real (action g v).val=TernaryTraceZero.conjugate (realMatrix g.val) (real v.val) :=
    real_conjugate g.val v.val
  rw [hv,←realMatrix_smul,test_invariant]
  rfl

/-- The ramified finite correction preserves the ORIGINAL Gamma0(q²) source group. -/
lemma raw_invariant (χ : DirichletCharacter ℂ q) (g : Gamma0 (q*q)) (z τ : ℍ) :
    raw χ (g.val • z) τ=raw χ z τ := by
  unfold raw
  rw [←(TernaryThetaLattice.reindex g).tsum_eq (fun v=>term χ (g.val • z) τ v)]
  exact tsum_congr (term_action χ g z τ)

lemma normalized_invariant (χ : DirichletCharacter ℂ q) (g : Gamma0 (q*q)) (z τ : ℍ) :
    normalized χ (g.val • z) τ=normalized χ z τ := by
  rw [normalized,raw_invariant,normalized]

end DirichletWeylBound.TernaryThetaRamifiedOddFinite
