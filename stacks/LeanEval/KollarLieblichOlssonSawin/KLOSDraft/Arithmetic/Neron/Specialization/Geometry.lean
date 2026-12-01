module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Points
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.Nodes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.LangNeron
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.LangNeronGeneral

set_option maxSynthPendingDepth 3

/-!
# Geometric inputs of the Hilbert–Kummer route (nodes JD, LN, KR)

All three are classical and deep, and **not** in StacksDraft; each is a precise theorem (originally
stated sorried, now proved in this directory).  See `blueprint/B-neronSpec.md` for the proof routes and the sub-decomposition.

* `JacobianDatum` / `exists_jacobianDatum` (JD): after shrinking to a basic open `D(f) ⊆ U`, the
  relative `Pic⁰_{T/D(f)}` is an abelian scheme `J` and the degree-zero part `P0` of `Pic(T)`
  maps to its sections `J(A)`, `A = k[X]_f`, compatibly with specialization and with torsion kernel
  (the latter by `ker_genericFibre`, N1).
* `lang_neron_sections_of_datum` (LN): for `k` finitely generated over `ℚ`, `J(A)` is finitely generated
  (Lang–Néron over `K = k(t)` + Mordell–Weil over `k`; `J(A) = J(K)` by properness).
* `KummerRing` / `exists_kummerRing` (KR): the finite étale Galois `A`-domain `B` over which
  `J[ℓ]` is constant and every `ℓ`-division problem `w^ℓ = γ`, `γ ∈ J(A)`, is solvable.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry Polynomial
  Stacks.SheafOfModules

universe u

namespace KLOS.Neron.Spec

variable {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U}

/-- The data produced by the relative Jacobian (node JD): an abelian scheme `J` over the chart
`Spec k[X]_f` of `U`, a subgroup `P0 ≤ Pic T` containing every class that dies on some fibre `T_a`
(`a` a rational point of the chart), and a homomorphism `Φ : P0 → J(A)` such that
* `Φ x = 0 ⇒ x` torsion (`Pic⁰(T_η) ↪ J(K)` and N1: `ker (Pic T → Pic T_η)` is torsion);
* `x|T_a = 0 ⇒ Φ(x)(a) = 0` (specialization of the Picard scheme sections). -/
structure JacobianDatum (j : U ⟶ P1 k) (π : T ⟶ U) where
  f : k[X]
  f_ne_zero : f ≠ 0
  chart : Chart (j ≫ P1.toSpec k) f
  J : Over (Spec (CommRingCat.of (Localization.Away f)))
  [grp : GrpObj J]
  [comm : IsCommMonObj J]
  [abelian : IsAbelianScheme J]
  P0 : AddSubgroup T.picardGroup
  mem_of_trivial : ∀ (a : k) (h : f.eval a ≠ 0) (x : T.picardGroup),
    pullbackPicardHom (fibreι π (chart.pt a h).1) x = 0 → x ∈ P0
  Φ : Multiplicative P0 →* Sections J
  vanishes : ∀ (a : k) (h : f.eval a ≠ 0) (x : P0),
    pullbackPicardHom (fibreι π (chart.pt a h).1) x = 0 →
      VanishesAt J (evalAway f a h).toRingHom (Φ (Multiplicative.ofAdd x))
  picEmbedding : HasPicEmbedding chart π J P0 Φ
  ker_torsion : ∀ x : P0, Φ (Multiplicative.ofAdd x) = 1 → IsOfFinAddOrder (x : T.picardGroup)

attribute [instance] JacobianDatum.grp JacobianDatum.comm JacobianDatum.abelian

/-- (JD) **Relative Jacobian of a smooth projective family of curves.**  Research-level
(relative Picard scheme `Pic_{T/U}` / Raynaud–Murre representability over a Dedekind base; Abel–Jacobi;
specialization of the Picard functor; N1). -/
theorem exists_jacobianDatum [CharZero k] [Infinite k] (h : Setting k U T j π) : Nonempty (JacobianDatum j π) := by
  obtain ⟨f, hf, c, ⟨R⟩⟩ := exists_relJacobian h
  exact ⟨{
    f := f
    f_ne_zero := hf
    chart := c
    J := R.J
    P0 := degZero c π
    mem_of_trivial := fun a ha x hx => mem_degZero_of_trivial h c a ha x hx
    Φ := R.Φ
    vanishes := R.vanishes
    ker_torsion := fun x hx =>
      ker_genericFibre h (x : T.picardGroup) (R.ker_generic x hx)
    picEmbedding := R.picEmbedding }⟩

/-- (LN) **Lang–Néron / Mordell–Weil for abelian schemes over `k[X]_f`**, `k` finitely generated
over `ℚ`: the group of sections `J(A) = J(k(X))` is finitely generated. -/
theorem lang_neron_sections_of_datum [CharZero k] (hk : Algebra.EssFiniteType ℚ k)
    (h : Setting k U T j π) (D : JacobianDatum j π) : Group.FG (Sections D.J) :=
  fg_sections_of_picEmbedding hk h D.f_ne_zero D.chart D.J D.P0 D.Φ D.picEmbedding

/-- (LN, general form; used ONLY by the descent cluster, `Arithmetic/Descent`, NOT by
`neron_specialization`) **Lang–Néron / Mordell–Weil for an arbitrary abelian scheme over
`k[X]_f`**, `k` finitely generated over `ℚ`: `J(A) = J(k(X))` is finitely generated.  For the
Jacobian of a family of curves this is `lang_neron_sections_of_datum`; the general case is Néron's
theorem over finitely generated fields.

Reference: Lang, *Fundamentals of Diophantine Geometry*, Ch. 6, Thm 2; Conrad, *Chow's `K/k`-image and `K/k`-trace, and the Lang–Néron theorem*, Enseign. Math. 52 (2006). -/
theorem lang_neron_sections [CharZero k] (hk : Algebra.EssFiniteType ℚ k) (f : k[X]) (hf : f ≠ 0)
    (J : Over (Spec (CommRingCat.of (Localization.Away f)))) [GrpObj J] [IsCommMonObj J]
    [IsAbelianScheme J] : Group.FG (Sections J) :=
  fg_sections_of_abelianScheme hk f hf J

end KLOS.Neron.Spec

end
