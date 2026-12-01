module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.Localization.InvSubmonoid
public import Mathlib.RingTheory.Smooth.Fiber
public import Mathlib.RingTheory.Unramified.Field
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.ClassGroup
public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.SimpleRing.Principal

set_option maxSynthPendingDepth 3

/-!
# Arithmetic definitions: square classes unramified in codimension one

Let `K` be a field and `R ⊆ K` a subring with fraction field `K` (we use `Subalgebra ℤ K`, so that
"finitely generated `ℤ`-algebra" is `Algebra.FiniteType ℤ R`).  For a prime `p` of `R` the local
ring `R_p ⊆ K` is `localRing R p`.

* `Gsq R ≤ Kˣ`: elements `a` with `a ∈ (R_p)ˣ · (Kˣ)²` for every height-one prime `p`
  (even valuation at every height-one prime; the group `H¹(Spec R, μ₂)` when `2 ∈ Rˣ`).
* `Usq R = image of Rˣ · (Kˣ)²`.
* `UnramifiedInCodimOne R F`: the field extension `F/K` is étale over `R_p` (i.e. the integral
  closure of `R_p` in `F` is finite étale over `R_p`) for every height-one prime `p` of `R`.
-/

@[expose] public noncomputable section

namespace KLOS.MordellWeil.Weak

variable {K : Type*} [Field K] (R : Subalgebra ℤ K)

/-- `R ⊆ K` is a *model* of `K`: a normal finitely generated `ℤ`-algebra with `1/2 ∈ R` and
fraction field `K`. -/
class IsModel (R : Subalgebra ℤ K) : Prop extends IsFractionRing R K, Algebra.FiniteType ℤ R,
    IsIntegrallyClosed R where
  two : IsUnit (2 : R)

/-- The localisation `R_p ⊆ K` of `R` at a prime `p`. -/
def localRing (p : Ideal R) [p.IsPrime] [IsFractionRing R K] : Subalgebra R K :=
  Localization.subalgebra.ofField K p.primeCompl (Ideal.primeCompl_le_nonZeroDivisors p)

/-- The subgroup `(Kˣ)²`. -/
def squares (K : Type*) [Field K] : Subgroup Kˣ := (powMonoidHom 2 : Kˣ →* Kˣ).range

/-- `a ∈ Kˣ` has even valuation at every height-one prime of `R`:
`a = u b²` with `u ∈ (R_p)ˣ`, `b ∈ Kˣ`. -/
def Gsq [IsFractionRing R K] : Subgroup Kˣ where
  carrier := {a | ∀ (p : Ideal R) (_ : p.IsPrime), p.height = 1 →
    ∃ (u : (localRing R p)ˣ) (b : Kˣ), a = Units.map (localRing R p).val.toMonoidHom u * b ^ 2}
  one_mem' := fun p _ _ => ⟨1, 1, by simp⟩
  mul_mem' := by
    intro a a' ha ha' p hp h1
    obtain ⟨u, b, rfl⟩ := ha p hp h1
    obtain ⟨u', b', rfl⟩ := ha' p hp h1
    exact ⟨u * u', b * b', by simp only [map_mul, mul_pow]; exact mul_mul_mul_comm _ _ _ _⟩
  inv_mem' := by
    intro a ha p hp h1
    obtain ⟨u, b, rfl⟩ := ha p hp h1
    exact ⟨u⁻¹, b⁻¹, by simp only [mul_inv_rev, map_inv, inv_pow]; exact mul_comm _ _⟩

/-- Units of `R`, together with squares. -/
def Usq : Subgroup Kˣ :=
  (Units.map (R.val.toMonoidHom : R →* K)).range ⊔ squares K

/-- A field extension `F/K` (inside `Kb`) is unramified in codimension one over `R`: for every
height-one prime `p` of `R`, the integral closure of `R_p` in `F` is étale over `R_p`. -/
def UnramifiedInCodimOne [IsFractionRing R K] {Kb : Type*} [Field Kb] [Algebra K Kb]
    (F : IntermediateField K Kb) : Prop :=
  ∀ (p : Ideal R) (_ : p.IsPrime), p.height = 1 →
    Algebra.Etale (localRing R p) (integralClosure (localRing R p) F)

end KLOS.MordellWeil.Weak

end
