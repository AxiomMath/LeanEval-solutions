module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Character
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import CFSG.Alternating.Multipliers.Main
public import CFSG.RankThree.PerfectCover.HopfCover
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.AltZeta.Clifford
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.AltZeta.YoungSum
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.AltZeta.Symmetric

/-!
# T1: alternating groups have bounded `ζ(s)` for large `s`; their covers have centre `≤ 2`

* `exists_sum_characterDegree_alternating_le`: `Σ_{χ ∈ Irr(A_n)} χ(1)^(-s) ≤ C` for some `s, C`
  and all `n`.  Route: irreducible characters of `A_n` are constituents of restrictions of those
  of `S_n` (index 2: `χ(1) ≥ f^λ/2`, at most 2 characters of `A_n` per `λ`), and
  `Σ_{λ ⊢ n} (f^λ)^(-s)` is bounded (hook length formula, TauCeti
  `RepresentationTheory/Symmetric/Specht/HookLength.lean`, `Specht/Orthogonality.lean`; growth of
  `f^λ`: Liebeck–Shalev, *Fuchsian groups, coverings of Riemann surfaces, subgroup growth, random
  quotients and random walks*, J. Algebra 276 (2004) §2, or Lulov's thesis).
* `card_center_le_two_of_alternating`: Schur, `M(A_n) = ℤ/2` for `n ≥ 8` (corpus:
  `CFSG.Alternating.Multipliers.card_hopfMultiplier_alternatingGroup`,
  `CFSG.RankThree.PerfectCover.perfect_central_kernel_quotient_of_hopf_multiplier`).

Blueprint node: T1 (`BLUEPRINT.md`, section "NS and the T1 overlay"), leaf `AltZeta`.

Reference: Liebeck–Shalev, J. Algebra 276 (2004) §2 (growth of `f^λ`); Nikolov–Segal (arXiv:1102.3037) §4.1.6, where `ζ_{A_n}(s)` bounded is needed.
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1

universe u

/-- Bounded Witten zeta function of the alternating groups at some `s`. -/
theorem exists_sum_characterDegree_alternating_le : ∃ s : ℕ, ∃ C : ℝ, ∀ n : ℕ,
    ∑ i, ((TauCeti.characterDegree ℂ (G := alternatingGroup (Fin n)) i : ℝ) ^ s)⁻¹ ≤ C := by
  refine ⟨4, 512, fun n => ?_⟩
  rcases lt_or_ge n 2 with hn | hn
  · haveI : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.2 (by omega)
    haveI : Subsingleton (alternatingGroup (Fin n)) := inferInstance
    haveI : Subsingleton (ConjClasses (alternatingGroup (Fin n))) :=
      (ConjClasses.mk_surjective).subsingleton
    have hcard : Nat.card (ConjClasses (alternatingGroup (Fin n))) = 1 :=
      Nat.card_unique
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans ?_
    · have h1 : (1 : ℝ) ≤ (TauCeti.characterDegree ℂ (G := alternatingGroup (Fin n)) i : ℝ) ^ 4 :=
        one_le_pow₀ (by exact_mod_cast TauCeti.characterDegree_pos ℂ i)
      exact inv_le_one_of_one_le₀ h1
    · rw [Finset.card_univ, Fintype.card_fin, hcard]; norm_num
  · haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
    refine (sum_inv_pow_characterDegree_le_of_index_two (alternatingGroup (Fin n))
      alternatingGroup.index_eq_two 4).trans ?_
    rw [sum_characterDegree_perm_eq]
    have := sum_inv_pow_standardCount_le n
    nlinarith

/-- A quasisimple cover of `A_n` (`n ≥ 8`) has centre of order at most `2`. -/
theorem card_center_le_two_of_alternating {S : Type u} [Group S] [Finite S] (hS : IsQuasisimple S)
    {n : ℕ} (hn : 8 ≤ n) (e : S ⧸ Subgroup.center S ≃* alternatingGroup (Fin n)) :
    Nat.card (Subgroup.center S) ≤ 2 := by
  classical
  haveI : Group.IsPerfect S := ⟨hS.1⟩
  let p : S →* alternatingGroup (Fin n) := (e : S ⧸ Subgroup.center S →* _).comp (QuotientGroup.mk' _)
  have hp : Function.Surjective p := e.surjective.comp (QuotientGroup.mk_surjective)
  have hker : p.ker = Subgroup.center S := by
    ext x
    simp [p, MonoidHom.mem_ker, QuotientGroup.eq_one_iff]
  haveI : Group.IsPerfect (alternatingGroup (Fin n)) :=
    ⟨commutator_alternatingGroup_eq_top (by simp; omega)⟩
  obtain ⟨_, h, -, -, -, -, e', -⟩ :=
    CFSG.RankThree.PerfectCover.perfect_central_kernel_quotient_of_hopf_multiplier
      p hp hker.le
  have h2 := CFSG.Alternating.Multipliers.card_hopfMultiplier_alternatingGroup hn
  haveI : Finite (CFSG.RankThree.PerfectCover.hopfMultiplier (alternatingGroup (Fin n))) :=
    Nat.finite_of_card_ne_zero (by omega)
  rw [← hker, ← Nat.card_congr e'.toEquiv]
  calc _ ≤ Nat.card (CFSG.RankThree.PerfectCover.hopfMultiplier (alternatingGroup (Fin n))) :=
        Nat.card_le_card_of_surjective _ (QuotientGroup.mk_surjective)
    _ = 2 := h2

end NikolovSegal.KeyThm.T1
