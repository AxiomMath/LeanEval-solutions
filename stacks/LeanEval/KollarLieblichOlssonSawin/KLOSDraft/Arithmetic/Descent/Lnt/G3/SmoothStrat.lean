module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Topology.NoetherianSpace
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.SmoothIrreducibleStratification

set_option maxSynthPendingDepth 3

/-!
# G3/S8: finite smooth stratification of a finite type scheme over a perfect field

Noetherian induction on closed subsets, using
`AlgebraicGeometry.exists_isOpen_inter_isIrreducible_smooth`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Stacks.ZariskiAndSeparation.ReducedInducedLocallyClosed

universe u

namespace KLOS.Descent.Lnt.G3.SmoothStrat

variable {k : Type u} [Field k] [PerfectField k] {W : Scheme.{u}} (g : W ⟶ Spec (.of k))
  [LocallyOfFiniteType g] [NoetherianSpace W]

/-- A locally closed irreducible set whose reduced induced scheme is smooth over `k`. -/
def GoodPiece (L : Set W) : Prop :=
  ∃ h : IsLocallyClosed L, IsIrreducible L ∧ Smooth (reducedInducedInclusion L h ≫ g)

theorem exists_good_pieces_aux (Zc : Closeds W) :
    ∃ S : Finset (Set W), (∀ L ∈ S, GoodPiece g L) ∧ (Zc : Set W) ⊆ ⋃ L ∈ S, L := by
  induction Zc using WellFoundedLT.induction with
  | _ Zc ih =>
    obtain ⟨Z, hZ⟩ := Zc
    change ∀ y : Closeds W, y < ⟨Z, hZ⟩ → _ at ih
    change ∃ S : Finset (Set W), _ ∧ Z ⊆ _
    classical
    by_cases hne : Z.Nonempty
    swap
    · exact ⟨∅, by simp, by simp [Set.not_nonempty_iff_eq_empty.mp hne]⟩
    obtain ⟨V, hV, hirr, -, hsm⟩ := exists_isOpen_inter_isIrreducible_smooth g
      (fun _ : Unit => (Set.univ : Set W)) (fun _ => isClosed_univ.isLocallyClosed)
      (Set.iUnion_const _) hZ hne
    have hlc : IsLocallyClosed (V ∩ Z) := hV.isLocallyClosed.inter hZ.isLocallyClosed
    have hZ' : IsClosed (Z \ V) := hZ.sdiff hV
    have hlt : (⟨Z \ V, hZ'⟩ : Closeds W) < ⟨Z, hZ⟩ := by
      show Z \ V ⊂ Z
      obtain ⟨x, hxV, hxZ⟩ := hirr.nonempty
      exact ⟨Set.diff_subset, fun h => (h hxZ).2 hxV⟩
    obtain ⟨S, hS, hcov⟩ := ih ⟨Z \ V, hZ'⟩ hlt
    refine ⟨insert (V ∩ Z) S, ?_, ?_⟩
    · intro L hL
      rcases Finset.mem_insert.mp hL with rfl | hL
      · exact ⟨hlc, hirr, hsm hlc⟩
      · exact hS L hL
    · intro x hx
      by_cases hxV : x ∈ V
      · exact Set.mem_biUnion (Finset.mem_insert_self _ _) ⟨hxV, hx⟩
      · obtain ⟨L, hL, hxL⟩ := Set.mem_iUnion₂.mp (hcov ⟨hx, hxV⟩)
        exact Set.mem_biUnion (Finset.mem_insert_of_mem hL) hxL

theorem exists_good_pieces (Z : Set W) (hZ : IsClosed Z) :
    ∃ S : Finset (Set W), (∀ L ∈ S, GoodPiece g L) ∧ Z ⊆ ⋃ L ∈ S, L :=
  exists_good_pieces_aux g ⟨Z, hZ⟩

open Stacks.ZariskiAndSeparation.ReducedInducedLocallyClosed in
theorem main [IsAlgClosed k] :
    ∃ (n : ℕ) (V : Fin n → Scheme.{u}) (_ : ∀ i, IsIntegral (V i))
      (j : ∀ i, V i ⟶ W) (_ : ∀ i, IsImmersion (j i))
      (gV : ∀ i, V i ⟶ Spec (.of k)) (_ : ∀ i, j i ≫ g = gV i)
      (_ : ∀ i, Smooth (gV i)),
      ∀ (w : Spec (.of k) ⟶ W), w ≫ g = 𝟙 _ → ∃ i, ∃ w' : Spec (.of k) ⟶ V i, w' ≫ j i = w := by
  classical
  obtain ⟨S, hS, hcov⟩ := exists_good_pieces g Set.univ isClosed_univ
  let e := S.equivFin
  let L : Fin S.card → Set W := fun i => (e.symm i).1
  have hL : ∀ i, GoodPiece g (L i) := fun i => hS _ (e.symm i).2
  choose hlc hirr hsm using hL
  have hint : ∀ i, IsIntegral (reducedInducedScheme (L i) (hlc i)) := fun i => by
    haveI := irreducibleSpace_reducedInducedScheme (L i) (hlc i) (hirr i)
    exact isIntegral_of_irreducibleSpace_of_isReduced _
  refine ⟨S.card, fun i => reducedInducedScheme (L i) (hlc i), hint,
    fun i => reducedInducedInclusion (L i) (hlc i), fun i => ?_,
    fun i => reducedInducedInclusion (L i) (hlc i) ≫ g, fun i => rfl, hsm, ?_⟩
  · exact isImmersion_reducedInducedInclusion (L i) (hlc i)
  · intro w hw
    have : Subsingleton (Spec (.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
    have : Nonempty (Spec (.of k)) := inferInstanceAs (Nonempty (PrimeSpectrum k))
    obtain ⟨x₀⟩ := this
    obtain ⟨M, hM, hwM⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_univ (w x₀)))
    let i : Fin S.card := e ⟨M, hM⟩
    have hi : L i = M := by simp [L, i]
    refine ⟨i, reducedInducedLift (L i) (hlc i) w ?_, reducedInducedLift_inclusion _ _ _ _⟩
    rintro _ ⟨y, rfl⟩
    rw [hi, Subsingleton.elim y x₀]
    exact hwM

end KLOS.Descent.Lnt.G3.SmoothStrat
