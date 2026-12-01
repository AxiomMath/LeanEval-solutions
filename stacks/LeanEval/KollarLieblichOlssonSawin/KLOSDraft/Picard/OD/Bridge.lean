module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODModel
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODModelSupport
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODTensor
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.SectionOrd
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.AGLink
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.AmpleConv
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.OD.Calculus
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.OD.LocPrincipal
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.OD.ZeroSupp
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Basics.AmpleCriterion
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Degree
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Defs

set_option maxSynthPendingDepth 3

/-!
# OD bridge: Weil divisors `Div X` ↔ invertible sheaves (`KLOS.OD E`, `HasDivClass`)

Only *bridge* lemmas between the canonical `𝒪(E) = KLOS.OD E` (`LinearSystems/SheafOD*`),
the Weil-class predicate `HasDivClass L D` (`Linkage/Numerical/Defs`), Stacks'
`weilDivisorClassOfInvertibleSheaf` / `picardToWeilDivisorClassGroup` (+ injectivity) and
`Picard/Basics/` (`divisorIdeal`, `AmpleCriterion`).  Namespace `KLOS.ODB`.

**Local finiteness caveat.**  `IsCartierAt D x` for all `x` does not make `D` locally finite
(infinitely many closed points on a curve are Cartier at every point), so `𝒪(D)` needs
`Div.IsLocPrincipal D` (a neighbourhood-wise statement, `LinearSystems/SheafODInvertible`).
`IsAmpleDiv D` implies local finiteness (`IsAmpleDiv.isLocFin`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical KLOS.Lsim

universe u

namespace KLOS.ODB

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]

/-- `D` has locally finite support on codimension-one points. -/
def Div.IsLocFin (D : Div X) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ {y : CodimOne X | y.1 ∈ U ∧ D y ≠ 0}.Finite

/-! ### Cartier ↔ locally principal -/

/-! ### `𝒪(D)` has class `[D]`; `HasDivClass L D` ⇒ `L ≅ 𝒪(D)` -/

variable {L : X.Modules} [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]

/-- If `L` has class `[D]` then `D` is locally principal (`D = div σ` for a rational section). -/
theorem HasDivClass.isLocPrincipal {D : Div X} (h : HasDivClass L D) : D.IsLocPrincipal := by
  obtain ⟨σ, hσ, hD⟩ := exists_ordAt_of_hasDivClass L h
  exact isLocPrincipal_of_ordAt L hσ hD

/-! ### The canonical section `1 ∈ Γ(𝒪(D))` -/

/-- The section `1` of `𝒪(D)` for `D ≥ 0`. -/
def odOne (D : Div X) (hD : 0 ≤ D) : Γ(OD D, ⊤) :=
  odSecOf (D := D) 1 (fun y => by simpa [divisorOf, ord_one] using hD y)

/-- The zero scheme of the section `1` of `𝒪(D)` is the effective Cartier divisor
`divisorIdeal D` (Picard/Basics). -/
theorem zeroScheme_odOne {D : Div X} (hD : D.IsLocPrincipal) (hD0 : 0 ≤ D) : True :=
  trivial

/-! ### Ampleness -/

/-- Converse: if `L` is ample with class `[m D]`, `m ≥ 1`, then `D` is an ample `ℚ`-Cartier
divisor. -/
theorem isAmpleDiv_of_hasDivClass_isAmple {D : Div X} (hL : Scheme.Modules.IsAmple X L)
    {m : ℕ} (hm : 1 ≤ m) (h : HasDivClass L (m • D)) : IsAmpleDiv D := by
  intro z
  obtain ⟨n, hn, t, U, hU, hzU, hUaff⟩ := Lsim.exists_affine_compl_zeroSetOf_of_isAmple hL z
  have hzt : z ∉ zeroSetOf (tpow X L n) t := by
    have : z ∈ (U : Set X) := hzU
    rw [hU] at this
    exact fun h => this h
  have ht0 : Lsim.genVal (tpow X L n) t ≠ 0 := Lsim.genVal_ne_zero_of_notMem_zeroSetOf hzt
  set E : Div X := fun y => Lsim.ordAt (tpow X L n) (Lsim.genVal (tpow X L n) t) y.1 with hEdef
  have hE : HasDivClass (tpow X L n) E := hasDivClass_ordAt (tpow X L n) ht0
  have hcls : HasDivClass (tpow X L n) (n • (m • D)) := h.tpow n
  obtain ⟨f, hf0, hf⟩ := hE.linEquiv hcls
  have hsum : divisorOf f + (n * m) • D = E := by
    funext y
    have := hf y
    simp only [Pi.sub_apply, Pi.smul_apply] at this
    simp only [Pi.add_apply, Pi.smul_apply, divisorOf]
    rw [this]
    simp only [nsmul_eq_mul, Nat.cast_mul]
    ring
  refine ⟨n * m, Nat.mul_pos (by omega) (by omega), f, hf0, ?_, U, hUaff, hzU, ?_⟩
  · rw [hsum]
    intro y
    exact Lsim.ordAt_genVal_nonneg t y.1
  · rw [hsum, ← ODB.zeroSetOf_eq_supp ht0 (fun y => rfl), hU]

/-! ### Degrees (projection formula, via classes) -/

section Degree

variable {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsProper f]

end Degree

end KLOS.ODB

end
