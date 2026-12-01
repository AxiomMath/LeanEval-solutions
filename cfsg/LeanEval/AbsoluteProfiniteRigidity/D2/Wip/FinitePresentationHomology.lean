module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7PowerAbelianizationWitness
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Tactic

@[expose] public section

/-!
# Two integral homology directions from presentation deficiency

A presentation with at least two more generators than relators has an
abelian quotient mapping onto two integral coordinates. No asphericity or
geometric realization of the presentation is required.
-/

namespace Submission.FinitePresentationHomology

open Submission.Section7PowerAbelianizationWitness

noncomputable section

/-- An additive group of finite integral rank at least two maps onto `ℤ²`. -/
theorem exists_surjective_two_coordinates (M : Type*) [AddCommGroup M]
    [Module.Finite ℤ M] (hM : 2 ≤ Module.finrank ℤ M) :
    ∃ f : M →+ (Fin 2 → ℤ), Function.Surjective f := by
  let T := Submodule.torsion ℤ M
  let Q := M ⧸ T
  have : Module.Finite ℤ Q := inferInstance
  have : Module.Free ℤ Q := Module.free_iff_isTorsionFree.mpr inferInstance
  have hQ : 2 ≤ Module.finrank ℤ Q := by
    have h := finrank_quotient_eq_of_le_torsion (R := ℤ) (M := M) (M' := T) le_rfl
    change Module.finrank ℤ Q = Module.finrank ℤ M at h
    omega
  let b := Module.finBasis ℤ Q
  let ι : Fin 2 → Fin (Module.finrank ℤ Q) := Fin.castLE hQ
  let f : Q →ₗ[ℤ] (Fin 2 → ℤ) :=
    (LinearMap.pi (fun i ↦ LinearMap.proj (ι i))).comp b.equivFun.toLinearMap
  have hf : Function.Surjective f := by
    intro y
    refine ⟨b.equivFun.symm (Function.extend ι y 0), ?_⟩
    funext i
    change b.equivFun (b.equivFun.symm (Function.extend ι y 0)) (ι i) = y i
    rw [LinearEquiv.apply_symm_apply]
    exact (Fin.castLE_injective hQ).extend_apply y 0 i
  exact ⟨f.toAddMonoidHom.comp T.mkQ.toAddMonoidHom, hf.comp T.mkQ_surjective⟩

/-- Exponent sums of the generators, in a finite integer lattice. -/
def exponent (n : ℕ) : FreeGroup (Fin n) →* Multiplicative (Fin n → ℤ) :=
  FreeGroup.lift (fun i ↦ Multiplicative.ofAdd (Pi.single i 1))

theorem exponent_surjective (n : ℕ) : Function.Surjective (exponent n) := by
  intro v
  refine ⟨(List.ofFn (fun i : Fin n ↦ (FreeGroup.of i) ^ v.toAdd i)).prod, ?_⟩
  apply Multiplicative.toAdd.injective
  simp only [exponent, map_list_prod, List.map_ofFn, toAdd_list_sum]
  rw [List.sum_ofFn]
  funext j
  simp [Finset.sum_apply, Pi.single_apply]

/-- The abelian quotient obtained by imposing all relator exponent vectors. -/
def relationSpan {n r : ℕ} (rels : Fin r → FreeGroup (Fin n)) :
    Submodule ℤ (Fin n → ℤ) :=
  Submodule.span ℤ (Set.range fun i ↦ (exponent n (rels i)).toAdd)

/-- At most `r` relators kill at most `r` integral homology directions. -/
theorem relationQuotient_finrank {n r : ℕ} (rels : Fin r → FreeGroup (Fin n)) :
    n ≤ Module.finrank ℤ ((Fin n → ℤ) ⧸ relationSpan rels) + r := by
  have hS : Module.finrank ℤ (relationSpan rels) ≤ r := by
    simpa only [relationSpan, Set.finrank, Fintype.card_fin] using!
      (finrank_range_le_card (R := ℤ) (fun i ↦ (exponent n (rels i)).toAdd))
  have h := (relationSpan rels).finrank_quotient_add_finrank
  simp only [Module.finrank_pi, Fintype.card_fin] at h
  omega

/-- A finite presentation with deficiency at least two has two integral
homology directions. -/
theorem hasTwoIntegralHomologyDirections_presentedGroup {n r : ℕ}
    (rels : Fin r → FreeGroup (Fin n)) (hdef : r + 2 ≤ n) :
    HasTwoIntegralHomologyDirections (PresentedGroup (Set.range rels)) := by
  let S := relationSpan rels
  let Q := (Fin n → ℤ) ⧸ S
  let expQ : FreeGroup (Fin n) →* Multiplicative Q :=
    (AddMonoidHom.toMultiplicative S.mkQ.toAddMonoidHom).comp (exponent n)
  have hrel : ∀ x ∈ Set.range rels, expQ x = 1 := by
    rintro x ⟨i, rfl⟩
    apply Multiplicative.toAdd.injective
    change S.mkQ (exponent n (rels i)).toAdd = 0
    exact (Submodule.Quotient.mk_eq_zero S).mpr (Submodule.subset_span ⟨i, rfl⟩)
  have hkill : ∀ x ∈ Subgroup.normalClosure (Set.range rels), expQ x = 1 := by
    have hle : Subgroup.normalClosure (Set.range rels) ≤ expQ.ker :=
      Subgroup.normalClosure_le_normal fun x hx ↦ hrel x hx
    exact fun x hx ↦ hle hx
  let q : PresentedGroup (Set.range rels) →* Multiplicative Q :=
    QuotientGroup.lift _ expQ hkill
  have hexpQ : Function.Surjective expQ := by
    intro y
    obtain ⟨z, hz⟩ := S.mkQ_surjective y.toAdd
    obtain ⟨w, hw⟩ := exponent_surjective n (Multiplicative.ofAdd z)
    refine ⟨w, ?_⟩
    apply Multiplicative.toAdd.injective
    change S.mkQ (exponent n w).toAdd = y.toAdd
    simpa only [hw, toAdd_ofAdd] using hz
  have hq : Function.Surjective q :=
    QuotientGroup.lift_surjective_of_surjective _ expQ hexpQ hkill
  have hQ : 2 ≤ Module.finrank ℤ Q := by
    have h := relationQuotient_finrank rels
    change n ≤ Module.finrank ℤ Q + r at h
    omega
  obtain ⟨f, hf⟩ := exists_surjective_two_coordinates Q hQ
  let g : PresentedGroup (Set.range rels) →* Multiplicative (Fin 2 → ℤ) :=
    (AddMonoidHom.toMultiplicative f).comp q
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨z, hz⟩ := hf y.toAdd
    obtain ⟨w, hw⟩ := hq (Multiplicative.ofAdd z)
    exact ⟨w, by change Multiplicative.ofAdd (f (q w).toAdd) = y; rw [hw]; exact congrArg Multiplicative.ofAdd hz⟩
  refine ⟨Abelianization.lift g, ?_⟩
  intro y
  obtain ⟨x, hx⟩ := hg y
  exact ⟨Abelianization.of x, hx⟩

/-- The deficiency bound transfers along an actual finite presentation of a group. -/
theorem hasTwoIntegralHomologyDirections_of_presentation
    (G : Type*) [Group G] {n r : ℕ}
    (rels : Fin r → FreeGroup (Fin n))
    (e : PresentedGroup (Set.range rels) ≃* G) (hdef : r + 2 ≤ n) :
    HasTwoIntegralHomologyDirections G := by
  obtain ⟨q, hq⟩ := hasTwoIntegralHomologyDirections_presentedGroup rels hdef
  let f : G →* Multiplicative (Fin 2 → ℤ) :=
    (q.comp Abelianization.of).comp e.symm.toMonoidHom
  refine ⟨Abelianization.lift f, ?_⟩
  intro y
  obtain ⟨a, ha⟩ := hq y
  obtain ⟨x, hx⟩ := (QuotientGroup.mk_surjective :
    Function.Surjective (Abelianization.of : PresentedGroup (Set.range rels) →* _)) a
  change Abelianization.of x = a at hx
  refine ⟨Abelianization.of (e x), ?_⟩
  change q (Abelianization.of (e.symm (e x))) = y
  simpa only [e.symm_apply_apply, hx] using ha

/-- The positive-relative-rank case of a presentation with one stable letter,
`k` conjugacy relators and `k + l` fibre generators. -/
theorem hasTwoIntegralHomologyDirections_of_positive_relative_rank
    (G : Type*) [Group G] {k l : ℕ}
    (rels : Fin k → FreeGroup (Fin (1 + k + l)))
    (e : PresentedGroup (Set.range rels) ≃* G) (hl : 0 < l) :
    HasTwoIntegralHomologyDirections G :=
  hasTwoIntegralHomologyDirections_of_presentation G rels e (by omega)

end

end Submission.FinitePresentationHomology
