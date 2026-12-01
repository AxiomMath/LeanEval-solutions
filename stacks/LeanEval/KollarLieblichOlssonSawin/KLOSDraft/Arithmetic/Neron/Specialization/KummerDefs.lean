module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Points

set_option maxSynthPendingDepth 3

/-!
# Kummer rings (definition; node KR is `exists_kummerRing` in `Kummer/Asm.lean`)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry Polynomial

universe u

namespace KLOS.Neron.Spec

variable {A : Type u} [CommRing A]

/-- A **Kummer ring** for `(J, ℓ)`: a finite étale Galois `A`-domain `B` (group `G`) such that
* every `γ ∈ J(A)` has an `ℓ`-th root in `J(B)` (`div`);
* reduction `J[ℓ](B) → J(L)` along any ring map `q : B → L` to a field is bijective onto `J(L)[ℓ]`
  (`tors_inj`, `tors_surj`: `J[ℓ]` is a finite étale group scheme of rank `ℓ^(2g)` all of whose points are
  defined over `B`);
* `G`-invariant points of `J(B)` come from `J(A)`, and `J(A) → J(B)` is injective
  (`descent`, `ofSection_injective`: Galois descent for the sheaf of points of `J`). -/
structure KummerRing (ℓ : ℕ) (J : Over (Spec (CommRingCat.of A))) [GrpObj J] where
  B : Type u
  [commRing : CommRing B]
  [algebra : Algebra A B]
  [isDomain : IsDomain B]
  [finite : Module.Finite A B]
  [etale : Algebra.Etale A B]
  G : Type u
  [group : Group G]
  [action : MulSemiringAction G B]
  galois : IsGaloisGroup G A B
  smul_algebraMap : ∀ (g : G) (a : A), g • algebraMap A B a = algebraMap A B a
  div : ∀ γ : Sections J, ∃ w : PtsAt J (algebraMap A B), w ^ ℓ = PtsAt.ofSection J _ γ
  tors_inj : ∀ (L : Type u) [Field L] (q : B →+* L) (w : PtsAt J (algebraMap A B)),
    w ^ ℓ = 1 → PtsAt.map J q rfl w = 1 → w = 1
  tors_surj : ∀ (L : Type u) [Field L] (q : B →+* L) (v : PtsAt J (q.comp (algebraMap A B))),
    v ^ ℓ = 1 → ∃ w : PtsAt J (algebraMap A B), w ^ ℓ = 1 ∧ PtsAt.map J q rfl w = v
  descent : ∀ w : PtsAt J (algebraMap A B),
    (∀ g : G, PtsAt.map J (MulSemiringAction.toRingHom G B g) (RingHom.ext (smul_algebraMap g)) w = w) →
      ∃ s : Sections J, PtsAt.ofSection J _ s = w
  ofSection_injective : Function.Injective (PtsAt.ofSection J (algebraMap A B))

attribute [instance] KummerRing.commRing KummerRing.algebra KummerRing.isDomain KummerRing.finite
  KummerRing.etale KummerRing.group KummerRing.action

end KLOS.Neron.Spec

end
