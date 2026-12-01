module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Bounded
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Criterion
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Uncountable

set_option maxSynthPendingDepth 3

/-!
# Chapter 6 interfaces shared by the uncountable case and chapter 8

* `TPencil.map φ 𝒟`: transport of a family of reduced divisors along a homeomorphism.
* `IsCompatibleFamily`, `IsCompleteFamily`, `IsAmpleFamily` (book Def. 6.4.6), stated
  topologically: compatibility via `tDeg` (book 6.4.2) on curves avoiding the base loci.
* `degreeCompatible_of_pencilFamily` (moved to `Pencils/Degree/Interface.lean`; book 6.4.8 + 6.4.11,
  transport form): an ample, complete,
  compatible family of algebraic t-pencils on `X` whose image under `φ` consists of algebraic
  t-pencils on `Y` yields `φ`-compatible ample degree functions on divisors.
* `isAlgTPencil_of_uncountable` (book 6.3.5).
* `isAlgTPencil_iff_bounded` (repaired criterion N-6.3.4' of book-notes/ch8.md, Gap G2).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

/-- Transport of a family of reduced divisors along a homeomorphism. -/
def TPencil.map {X Y : Scheme.{u}} (φ : X ≃ₜ Y) (𝒟 : Set (Set (CodimOne X))) :
    Set (Set (CodimOne Y)) :=
  (fun S => codimOneEquiv φ '' S) '' 𝒟

variable {X : Scheme.{u}}

/-- A curve: a point whose closure has dimension one. -/
def IsCurvePt (c : X) : Prop := height c = 1

/-- Book 6.4.6: a family of t-pencils is compatible if for any two members `𝒟, 𝒟'` the functions
`tDeg 𝒟`, `tDeg 𝒟'` are similar on the curves missing both base loci. -/
def IsCompatibleFamily (P : Set (Set (Set (CodimOne X)))) : Prop :=
  ∀ 𝒟 ∈ P, ∀ 𝒟' ∈ P, ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ ∀ c : X, IsCurvePt c →
    ∀ B B', IsTPencilWith 𝒟 B → IsTPencilWith 𝒟' B' → Disjoint (closure {c}) (B ∪ B') →
      (a : ℕ∞) * tDeg 𝒟 c = b * tDeg 𝒟' c

/-- Book 6.4.6: complete — for finitely many closed irreducible subsets some member of the family
is in general position for all of them. -/
def IsCompleteFamily (P : Set (Set (Set (CodimOne X)))) : Prop :=
  ∀ Z : Finset X, ∃ 𝒟 ∈ P, ∃ B, IsTPencilWith 𝒟 B ∧ ∀ z ∈ Z, InGeneralPosition 𝒟 B z

/-- Book 6.4.6: ample — for closed points `p ≠ q` some member has `p` but not `q` in its base
locus. -/
def IsAmpleFamily (P : Set (Set (Set (CodimOne X)))) : Prop :=
  ∀ p q : X, IsClosed ({p} : Set X) → IsClosed ({q} : Set X) → p ≠ q →
    ∃ 𝒟 ∈ P, ∃ B, IsTPencilWith 𝒟 B ∧ p ∈ B ∧ q ∉ B

/- `degreeCompatible_of_pencilFamily` (book 6.4.8 + 6.4.11, transport form) now lives in
`KLOSDraft/Pencils/Degree/Interface.lean` (it is proved from the degree cluster; moving it avoids an
import cycle). -/

/-- **N-6.3.4'** (book-notes/ch8.md; repairs Gap G2 of 6.3.4): a t-pencil is algebraic iff
infinitely many of its members (all irreducible) have bounded `L`-degree for an ample `L`. -/
theorem isAlgTPencil_iff_bounded {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
    (hX : NPVar X k f) [IsIntegral X] [IsLocallyNoetherian X] [IsProper f] (d : ℕ)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (hL : Scheme.Modules.IsAmple X L)
    (𝒟 : Set (Set (CodimOne X))) (h𝒟 : IsTPencil 𝒟) :
    IsAlgTPencil f 𝒟 ↔ ∃ N : ℤ, {y : CodimOne X | {y} ∈ 𝒟 ∧ degree k f d L y ≤ N}.Infinite := by
  constructor
  · rintro ⟨F, hF, rfl⟩
    exact exists_bounded_of_pTPencil hX d hdX L hL F hF
  · rintro ⟨N, hN⟩
    obtain ⟨B, hB⟩ := h𝒟
    obtain ⟨F, hF, hinf⟩ := exists_pTPencil_of_bounded hX d hdX L hL hB.codimTwo hN N
      (fun y hy => hy.2) (by
        intro y hy y' hy' hne
        have := hB.inter_subset {y} hy.1 {y'} hy'.1 (by simpa using hne)
        simpa [tSupp] using this)
    refine ⟨F, hF, ?_⟩
    exact eq_pTPencil_of_infinite hX F hF 𝒟 ⟨B, hB⟩ (hinf.mono fun y hy => ⟨hy.1.1, hy.2⟩)

/-- **Book 6.3.5.** Over an uncountable field every t-pencil is algebraic. (Over an uncountable
field there are uncountably many members; the degrees take countably many values, so infinitely
many members have the same degree, and N-6.3.4' applies.) -/
theorem isAlgTPencil_of_uncountable {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
    (hX : NPVar X k f) [IsIntegral X] [IsLocallyNoetherian X] [Uncountable k]
    (𝒟 : Set (Set (CodimOne X))) (h𝒟 : IsTPencil 𝒟) : IsAlgTPencil f 𝒟 := by
  haveI := hX.isProper
  obtain ⟨d, hd⟩ := exists_dim_of_isTPencil hX h𝒟
  obtain ⟨L, hLi, hL⟩ := exists_isAmple hX
  haveI := hLi
  have hnc := not_countable_of_isTPencil hX 𝒟 h𝒟
  obtain ⟨B, hB⟩ := h𝒟
  set S : Set (CodimOne X) := {y | {y} ∈ 𝒟} with hS
  have h1 : ¬ S.Countable := by
    intro hc
    apply hnc
    refine ((hc.image fun y => ({y} : Set (CodimOne X))).union hB.almost_irreducible.countable).mono ?_
    intro D hD
    by_cases hsub : D.Subsingleton
    · obtain ⟨y, hy⟩ := (hB.finite_nonempty D hD).2
      left
      exact ⟨y, by rwa [hS, Set.mem_setOf_eq, ← hsub.eq_singleton_of_mem hy], (hsub.eq_singleton_of_mem hy).symm⟩
    · right
      exact ⟨hD, hsub⟩
  have h2 : ∃ N : ℤ, ¬ {y ∈ S | degree k f d L y = N}.Countable := by
    by_contra h
    push Not at h
    apply h1
    refine (Set.countable_iUnion h).mono ?_
    intro y hy
    exact Set.mem_iUnion.2 ⟨degree k f d L y, hy, rfl⟩
  obtain ⟨N, hN⟩ := h2
  refine (isAlgTPencil_iff_bounded hX d hd L hL 𝒟 ⟨B, hB⟩).2 ⟨N, fun hfin => hN ?_⟩
  exact (hfin.subset fun y hy => ⟨hy.1, hy.2.le⟩).countable

end KLOS

end
