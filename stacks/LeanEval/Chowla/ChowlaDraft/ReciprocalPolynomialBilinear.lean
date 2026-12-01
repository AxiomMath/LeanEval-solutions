import Mathlib
import LeanEval.Chowla.ChowlaDraft.MobiusDegreeSum
import LeanEval.Chowla.ChowlaDraft.ProgressionBall
import LeanEval.Chowla.ChowlaDraft.ReciprocalFourthMoment

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Bilinear form for reciprocals of monic polynomials

Fibre-counting lemmas for the map from monic polynomials (units of `AdjoinRoot M`) to their reciprocal phase, giving the bilinear fourth-moment bound `monic_reciprocal_bilinear_fourth_moment_le`.
-/

section

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial
open scoped Polynomial BigOperators Classical

noncomputable section

section FiniteMap
variable {R X : Type*} [CommRing R] [Finite X]

/-- Unit scaling and inversion do not enlarge any fiber of a unit-valued map. -/
theorem card_unit_inverse_mul_fiber_le (π : X → R) (hπ : ∀ x, IsUnit (π x))
    (a : R) (ha : IsUnit a) (K : ℕ)
    (hK : ∀ r : R, Nat.card {x : X // π x=r}≤ K) (r : R) :
    Nat.card {x : X // a*Ring.inverse (π x)=r}≤ K := by
  let S := {x : X // a*Ring.inverse (π x)=r}
  by_cases hs : Nonempty S
  · obtain ⟨x₀⟩ := hs
    let f : S → {x : X // π x=π x₀.val} := fun x => ⟨x.val,by
      have hi := ha.mul_left_cancel (x.property.trans x₀.property.symm)
      have he := congrArg Ring.inverse hi
      simpa only [Ring.inverse_inverse (hπ x.val),Ring.inverse_inverse (hπ x₀.val)] using he⟩
    have hf : Function.Injective f := by
      intro x y hxy
      have he := congrArg (fun z : {x : X // π x=π x₀.val} => z.val) hxy
      exact Subtype.ext he
    exact (Nat.card_le_card_of_injective f hf).trans (hK _)
  · let : IsEmpty S := not_nonempty_iff.mp hs
    change Nat.card S≤ K
    simp
end FiniteMap

variable {F : Type*} [Field F] [Finite F]

omit [Finite F] in
/-- The monic shell is the affine degree ball centered at its leading monomial. -/
theorem monic_degree_sub_X_pow_lt {s : ℕ} (f : MonicDegree F s) :
    (f.val-X^s).degree<(s : WithBot ℕ) := by
  have hf : f.val.degree=(s : WithBot ℕ) := by
    rw [degree_eq_natDegree f.property.1.ne_zero,f.property.2]
  have hd : f.val.degree=(X^s : F[X]).degree := by rw [hf,degree_X_pow]
  simpa only [degree_X_pow] using degree_sub_lt_right hd
    (pow_ne_zero s X_ne_zero) (by rw [f.property.1.leadingCoeff,(monic_X_pow s).leadingCoeff])

/-- Every monic quotient fiber has the expected upper bound, including short shells. -/
theorem card_monic_quotient_fiber_le {M : F[X]} (hM : M≠0) (s : ℕ) (r : AdjoinRoot M) :
    Nat.card {f : MonicDegree F s // AdjoinRoot.mk M f.val=r}≤ Nat.card F^(s-M.natDegree) := by
  obtain ⟨a,rfl⟩ := AdjoinRoot.mk_surjective r
  let S := {f : F[X] // (f-X^s).degree<(s : WithBot ℕ) ∧ M∣f-a}
  let : Finite (degreeLT F s) := Finite.of_equiv (Fin s → F) (degreeLTEquiv F s).toEquiv.symm
  let g : S → degreeLT F s := fun f => ⟨f.val-X^s,mem_degreeLT.mpr f.property.1⟩
  have hg : Function.Injective g := by
    intro f g hfg
    exact Subtype.ext (sub_left_injective (congrArg Subtype.val hfg))
  let : Finite S := Finite.of_injective g hg
  let f : {f : MonicDegree F s // AdjoinRoot.mk M f.val=AdjoinRoot.mk M a} → S :=
    fun f => ⟨f.val.val,monic_degree_sub_X_pow_lt f.val,AdjoinRoot.mk_eq_mk.mp f.property⟩
  have hf : Function.Injective f := by
    intro x y hxy
    have he := congrArg (fun z : S => z.val) hxy
    exact Subtype.ext (Subtype.ext he)
  exact (Nat.card_le_card_of_injective f hf).trans (card_progression_ball_le s a (X^s) M hM)

/-- Monic polynomials whose residue classes are units. All support restrictions remain in the index. -/
abbrev UnitMonicDegree (M : F[X]) (s : ℕ) :=
  {f : MonicDegree F s // IsUnit (AdjoinRoot.mk M f.val)}

/-- The unit-monic support is no larger than the full monic shell. -/
theorem card_unitMonicDegree_le (M : F[X]) (s : ℕ) :
    Nat.card (UnitMonicDegree M s)≤ Nat.card F^s := by
  exact (Nat.card_le_card_of_injective (fun f : UnitMonicDegree M s => f.val)
    Subtype.val_injective).trans_eq (card_monic_natDegree s)

/-- The reciprocal phase attached to a unit-monic outer index. -/
def unitMonicReciprocalPhase {M : F[X]} {s : ℕ} (a : AdjoinRoot M)
    (f : UnitMonicDegree M s) : AdjoinRoot M :=
  a*Ring.inverse (AdjoinRoot.mk M f.val.val)

/-- Inverting a unit residue and multiplying by a unit keeps the exact shell multiplicity bound. -/
theorem card_unitMonicReciprocalPhase_fiber_le {M : F[X]} (hM : M≠0) (s : ℕ)
    (a : AdjoinRoot M) (ha : IsUnit a) (r : AdjoinRoot M) :
    Nat.card {f : UnitMonicDegree M s // unitMonicReciprocalPhase a f=r}≤
      Nat.card F^(s-M.natDegree) := by
  apply card_unit_inverse_mul_fiber_le (fun f : UnitMonicDegree M s => AdjoinRoot.mk M f.val.val)
    (fun f => f.property) a ha (Nat.card F^(s-M.natDegree)) _ r
  intro z
  let f : {f : UnitMonicDegree M s // AdjoinRoot.mk M f.val.val=z} →
      {f : MonicDegree F s // AdjoinRoot.mk M f.val=z} := fun x => ⟨x.val.val,x.property⟩
  have hf : Function.Injective f := by
    intro x y hxy
    have he := congrArg (fun x : {f : MonicDegree F s // AdjoinRoot.mk M f.val=z} => x.val) hxy
    exact Subtype.ext (Subtype.ext he)
  exact (Nat.card_le_card_of_injective f hf).trans (card_monic_quotient_fiber_le hM s z)

/-- The polynomial reciprocal bilinear inequality, with an arbitrary finite second support.
No squarefree assumption or analytic energy bound is required. -/
theorem monic_reciprocal_bilinear_fourth_moment_le {M : F[X]} (hM : M≠0)
    (ψ : AddChar (AdjoinRoot M) ℂ) (hψ : ψ.IsPrimitive) (a : AdjoinRoot M) (ha : IsUnit a)
    (s : ℕ) {Y : Type*} [Fintype Y] (b : Y → AdjoinRoot M)
    (α : UnitMonicDegree M s → ℂ) (β : Y → ℂ)
    (hα : ∀ x, ‖α x‖≤1) (hβ : ∀ y, ‖β y‖≤1) :
    ‖∑' x : UnitMonicDegree M s, α x*∑ y : Y, β y*ψ (unitMonicReciprocalPhase a x*b y)‖^4 ≤
      (Nat.card F : ℝ)^(3*s+max M.natDegree s)*(finiteAdditiveEnergy b : ℝ) := by
  let : FiniteDimensional F (AdjoinRoot M) := (AdjoinRoot.powerBasis hM).finite
  let : Finite (AdjoinRoot M) := Module.finite_of_finite F
  let := Fintype.ofFinite (AdjoinRoot M)
  let := Fintype.ofFinite (UnitMonicDegree M s)
  have hX : (Fintype.card (UnitMonicDegree M s) : ℝ)≤(Nat.card F : ℝ)^s := by
    exact_mod_cast (by simpa only [Nat.card_eq_fintype_card] using card_unitMonicDegree_le M s)
  have hR : (Fintype.card (AdjoinRoot M) : ℝ)≤(Nat.card F : ℝ)^M.natDegree := by
    have hh : Nat.card (AdjoinRoot M)=Nat.card F^M.natDegree := by
      change (Ideal.span {M}).cardQuot=Nat.card F^M.natDegree
      exact cardQuot_span_eq_pow_natDegree hM
    exact_mod_cast (by simpa only [Nat.card_eq_fintype_card] using hh.le)
  have hL : ∀ r : AdjoinRoot M,
      ((Finset.univ.filter (fun x : UnitMonicDegree M s => unitMonicReciprocalPhase a x=r)).card : ℝ)≤
        (Nat.card F : ℝ)^(s-M.natDegree) := by
    intro r
    have hh := card_unitMonicReciprocalPhase_fiber_le hM s a ha r
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at hh
    exact_mod_cast hh
  simpa only [tsum_fintype] using weighted_bilinear_fourth_moment_le_degree_bound ψ hψ
    (unitMonicReciprocalPhase a) b α β hα hβ (Nat.cast_nonneg _) s M.natDegree hX hR hL

end
end ChowlaAndTwinPrimeOverFqT
