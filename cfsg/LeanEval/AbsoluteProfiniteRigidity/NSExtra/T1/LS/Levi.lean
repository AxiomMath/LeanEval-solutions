module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.TypeA.Cover
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.LieFacts.QuasirandomSub
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.LieFacts.MinDegreeSL

/-!
# T1-LS: quasirandomness of a Lie-type cover from an `SL_k(F)` subgroup of `S/Z(S)`

A nontrivial homomorphism `SL_k(F) → S/Z(S)` lifts to `S` (`SL_k` is centrally closed), hence `S`
is as quasirandom as `SL_k(F)`.

## Main results

* `slDegree`: the Landazuri–Seitz-type degree lower bound for `SL_k(q)`.
* `isQuasirandom_of_SL_hom`: the transfer principle from an `SL_k(F)` subgroup to the cover `S`.

## Blueprint

Node `LS-Levi` of `BLUEPRINT.md` (with `LS/LeviOrth.lean`, `LS/LeviUnitary.lean`).

## References

* V. Landazuri, G. Seitz, J. Algebra 32 (1974).
* N. Nikolov, D. Segal, Ann. Math. 165 (2007) (arXiv 1102.3037).
-/

@[expose] public section

set_option autoImplicit false

namespace NikolovSegal.KeyThm.T1

universe u

open Subgroup

/-- Minimal-degree bound of `SL_k(F)`: `q^(k-1) - 1` for `k ≥ 3`, `(q-1)/2` for `k = 2`. -/
def slDegree (k q : ℕ) : ℕ := if 3 ≤ k then q ^ (k - 1) - 1 else (q - 1) / 2

/-- A nontrivial homomorphism `SL_k(F) → S/Z(S)` (with `S` quasisimple) makes `S` as
quasirandom as `SL_k(F)`. For `k = 2` we need `5 ≤ |F|`, `|F| ≠ 9`. -/
theorem isQuasirandom_of_SL_hom {S : Type u} {G : Type} [Group S] [Finite S] [Group G]
    (hS : IsQuasisimple S) (e : S ⧸ Subgroup.center S ≃* G)
    (F : Type) [Field F] [Fintype F] {k : ℕ} (hk : 2 ≤ k)
    (hexc : ¬ (k = 3 ∧ (Fintype.card F = 2 ∨ Fintype.card F = 4)) ∧ ¬ (k = 4 ∧ Fintype.card F = 2) ∧
      (k = 2 → 5 ≤ Fintype.card F ∧ Fintype.card F ≠ 9))
    (φ : Matrix.SpecialLinearGroup (Fin k) F →* G) (hφ : φ ≠ 1) :
    IsQuasirandom S (slDegree k (Fintype.card F)) := by
  classical
  let π : S →* G := e.toMonoidHom.comp (QuotientGroup.mk' (center S))
  have hπs : Function.Surjective π := e.surjective.comp (QuotientGroup.mk'_surjective _)
  have hπk : ∀ s, π s = 1 → s ∈ center S := by
    intro s hs
    have : QuotientGroup.mk' (center S) s = 1 := e.injective (by simpa [π] using hs)
    exact (QuotientGroup.eq_one_iff s).1 this
  let E : Subgroup (S × Matrix.SpecialLinearGroup (Fin k) F) :=
    (π.comp (MonoidHom.fst _ _)).eqLocus (φ.comp (MonoidHom.snd _ _))
  let p : E →* Matrix.SpecialLinearGroup (Fin k) F := (MonoidHom.snd _ _).comp E.subtype
  have hp : Function.Surjective p := by
    intro A
    obtain ⟨s, hs⟩ := hπs (φ A)
    exact ⟨⟨(s, A), hs⟩, rfl⟩
  have hcen : p.ker ≤ center E := by
    intro x hx
    have hA : x.1.2 = 1 := hx
    have h1 : π x.1.1 = 1 := by
      have : π x.1.1 = φ x.1.2 := x.2
      rw [this, hA, map_one]
    rw [Subgroup.mem_center_iff]
    intro y
    apply Subtype.ext
    apply Prod.ext
    · exact (Subgroup.mem_center_iff.1 (hπk _ h1) y.1.1)
    · change y.1.2 * x.1.2 = x.1.2 * y.1.2
      rw [hA, mul_one, one_mul]
  have hsec : ∃ σ : Matrix.SpecialLinearGroup (Fin k) F →* E, ∀ g, p (σ g) = g := by
    have hF : Nat.card F = Fintype.card F := Nat.card_eq_fintype_card
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    by_cases h1 : m = 1
    · subst h1
      have h5 := hexc.2.2 rfl
      exact CFSG.LieType.Steinberg.CentralExt.SL2Closed.sl2_exists_section_of_central
        (by omega) (by omega) hp hcen
    · refine TypeA.sl_section F (by omega) ?_ ?_ hp hcen
      · rw [hF]; have := hexc.1; have := hexc.2.1; omega
      · rw [hF]; have := hexc.1; omega
  obtain ⟨σ, hσ⟩ := hsec
  let g : Matrix.SpecialLinearGroup (Fin k) F →* S :=
    (MonoidHom.fst _ _).comp (E.subtype.comp σ)
  have hg : ∀ A, π (g A) = φ A := by
    intro A
    have h1 : π (σ A).1.1 = φ (σ A).1.2 := (σ A).2
    have h2 : (σ A).1.2 = A := hσ A
    simp only [g, MonoidHom.comp_apply, MonoidHom.coe_fst, Subgroup.coe_subtype]
    rw [h1, h2]
  have hnc : ¬ g.range ≤ center S := by
    intro hle
    apply hφ
    ext A
    rw [← hg A, MonoidHom.one_apply]
    have : QuotientGroup.mk' (center S) (g A) = 1 :=
      (QuotientGroup.eq_one_iff _).2 (hle ⟨A, rfl⟩)
    show e (QuotientGroup.mk' (center S) (g A)) = 1
    rw [this, map_one]
  unfold slDegree
  by_cases h3 : 3 ≤ k
  · rw [if_pos h3]
    exact IsQuasirandom.of_quasisimple hS (isQuasirandom_SL F h3) g hnc
  · rw [if_neg h3]
    obtain rfl : k = 2 := by omega
    exact IsQuasirandom.of_quasisimple hS (isQuasirandom_SL_two F) g hnc

end NikolovSegal.KeyThm.T1
