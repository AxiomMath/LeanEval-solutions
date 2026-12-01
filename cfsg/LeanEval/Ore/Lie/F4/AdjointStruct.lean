module

public import LeanEval.Ore.Lie.F4.Centraliser
public import CFSG.Blueprint.Catalog

/-!
# Regular torus element, `U`, `V` in the adjoint quotient `AdjointQuotient τ K`

`adjU τ K` (resp. `adjV τ K`) is the image of `posUnipotent` (resp. `negUnipotent`) in
`AdjointQuotient τ K = adjointGroup τ K ⧸ center`.  `regH` is the image of the torus product
`∏ torusElt i (s ^ c i)`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley

variable {τ : Tag} {K : Type*} [Field K]

private local instance instRingEnd'' (τ : Tag) (R : Type*) [CommRing R] :
    Ring (Module.End R (RootModule τ R)) :=
  Module.End.instRing

/-- The list of torus factors `(i, s ^ c i)`. -/
@[expose] def regList (τ : Tag) (K : Type*) [Field K] (c : Fin τ.rank → ℤ) (s : Kˣ) :
    List (Fin τ.rank × Kˣ) :=
  (List.finRange τ.rank).map fun i => (i, s ^ c i)

theorem prod_zpow_sum {ι : Type*} (s : Kˣ) (t : Finset ι) (e : ι → ℤ) :
    ∏ i ∈ t, s ^ e i = s ^ ∑ i ∈ t, e i := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add, ih]

theorem torusChar_regList (c : Fin τ.rank → ℤ) (d : ℤ) (hc : ∀ j, ∑ i, c i * τ.cartan i j = d) (s : Kˣ)
    (w : Fin τ.rank → ℤ) : torusChar τ K (regList τ K c s) w = ((s ^ (d * height w) : Kˣ) : K) := by
  have h1 : torusChar τ K (regList τ K c s) w =
      ((∏ i : Fin τ.rank, (s ^ c i) ^ (∑ j, τ.cartan i j * w j) : Kˣ) : K) := by
    rw [Fin.prod_univ_def, ← Units.coeHom_apply, map_list_prod]
    simp [torusChar, regList, List.map_map, Function.comp_def]
  rw [h1]
  congr 1
  rw [Finset.prod_congr rfl fun i _ => (zpow_mul s (c i) (∑ j, τ.cartan i j * w j)).symm,
    prod_zpow_sum]
  congr 1
  unfold height
  calc ∑ i, c i * ∑ j, τ.cartan i j * w j = ∑ j, (∑ i, c i * τ.cartan i j) * w j := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    _ = d * ∑ j, w j := by simp [hc, Finset.mul_sum]

theorem torusProd_mem_adjointGroup (l : List (Fin τ.rank × Kˣ)) :
    torusProd τ K l ∈ adjointGroup τ K := by
  induction l with
  | nil => rw [torusProd_nil]; exact (adjointGroup τ K).one_mem
  | cons p l ih =>
    rw [torusProd_cons]
    exact (adjointGroup τ K).mul_mem (torusElt_mem_adjointGroup _ _) ih

theorem torusProd_conj_posUnipotent (l : List (Fin τ.rank × Kˣ)) {g : (Module.End K (RootModule τ K))ˣ}
    (hg : g ∈ posUnipotent τ K) : torusProd τ K l * g * (torusProd τ K l)⁻¹ ∈ posUnipotent τ K := by
  have : posUnipotent τ K ≤ (posUnipotent τ K).comap (MulAut.conj (torusProd τ K l)).toMonoidHom := by
    refine iSup₂_le fun α hα => (Subgroup.closure_le _).2 ?_
    rintro _ ⟨c, rfl⟩
    show torusProd τ K l * pinnedX τ K α c * (torusProd τ K l)⁻¹ ∈ posUnipotent τ K
    rw [torusProd_conj l hα.1]
    exact (le_iSup₂ (f := fun α (_ : α ∈ {α | IsRoot τ α ∧ 0 < height α}) => rootSubgroup τ K α)
      α hα) (Subgroup.subset_closure ⟨_, rfl⟩)
  exact this hg

theorem torusProd_conj_negUnipotent (l : List (Fin τ.rank × Kˣ)) {g : (Module.End K (RootModule τ K))ˣ}
    (hg : g ∈ negUnipotent τ K) : torusProd τ K l * g * (torusProd τ K l)⁻¹ ∈ negUnipotent τ K := by
  have : negUnipotent τ K ≤ (negUnipotent τ K).comap (MulAut.conj (torusProd τ K l)).toMonoidHom := by
    refine iSup₂_le fun α hα => (Subgroup.closure_le _).2 ?_
    rintro _ ⟨c, rfl⟩
    show torusProd τ K l * pinnedX τ K α c * (torusProd τ K l)⁻¹ ∈ negUnipotent τ K
    rw [torusProd_conj l hα.1]
    exact (le_iSup₂ (f := fun α (_ : α ∈ {α | IsRoot τ α ∧ height α < 0}) => rootSubgroup τ K α)
      α hα) (Subgroup.subset_closure ⟨_, rfl⟩)
  exact this hg

end CFSG.LeanEval.Ore.Chev
