module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.Algebra.Group.Conj
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset

@[expose] public section

namespace Submission.FreeGroupPeripheralProjection

variable {ι : Type*}

noncomputable section

/-- A peripheral word is conjugate to an integral power of one basis generator. -/
def Peripheral (x : FreeGroup ι) : Prop :=
  ∃ i : ι, ∃ n : ℤ, IsConj x ((FreeGroup.of i) ^ n)

lemma peripheral_one [Nonempty ι] : Peripheral (1 : FreeGroup ι) :=
  ⟨Classical.choice inferInstance, 0, by simp⟩

lemma peripheral_of (i : ι) : Peripheral (FreeGroup.of i) :=
  ⟨i, 1, by simpa only [zpow_one] using IsConj.refl (FreeGroup.of i)⟩

lemma isConj_zpow {G : Type*} [Group G] {x y : G} (h : IsConj x y) (n : ℤ) :
    IsConj (x ^ n) (y ^ n) := by
  obtain ⟨g, hg⟩ := isConj_iff.mp h
  exact isConj_iff.mpr ⟨g, by rw [← conj_zpow, hg]⟩

lemma Peripheral.zpow {x : FreeGroup ι} (h : Peripheral x) (n : ℤ) :
    Peripheral (x ^ n) := by
  obtain ⟨i, m, hm⟩ := h
  exact ⟨i, m * n, by simpa [zpow_mul] using isConj_zpow hm n⟩

lemma Peripheral.of_isConj {x y : FreeGroup ι} (hy : Peripheral y) (h : IsConj x y) :
    Peripheral x := by
  obtain ⟨i, n, hi⟩ := hy
  exact ⟨i, n, h.trans hi⟩

lemma Peripheral.map (f : FreeGroup ι →* FreeGroup ι)
    (hf : ∀ i, Peripheral (f (FreeGroup.of i))) {x : FreeGroup ι}
    (hx : Peripheral x) : Peripheral (f x) := by
  obtain ⟨i, n, hi⟩ := hx
  apply ((hf i).zpow n).of_isConj
  simpa only [map_zpow] using f.map_isConj hi

variable [DecidableEq ι]

/-- Kill generators outside a finite set, without changing the ambient alphabet. -/
def erase (S : Finset ι) : FreeGroup ι →* FreeGroup ι := by
  classical
  exact FreeGroup.lift fun i => if i ∈ S then FreeGroup.of i else 1

@[simp] lemma erase_of (S : Finset ι) (i : ι) :
    erase S (FreeGroup.of i) = if i ∈ S then FreeGroup.of i else 1 := by
  classical
  simp [erase]

lemma peripheral_erase [Nonempty ι] (S : Finset ι) {x : FreeGroup ι} (hx : Peripheral x) :
    Peripheral (erase S x) := by
  apply hx.map (erase S)
  intro i
  classical
  by_cases hi : i ∈ S <;> simp only [erase_of, hi, ite_true, ite_false]
  · exact peripheral_of i
  · exact peripheral_one

lemma erase_comp (S T : Finset ι) : (erase S).comp (erase T) = erase (S ∩ T) := by
  classical
  apply FreeGroup.ext_hom
  intro i
  by_cases hi : i ∈ S <;> by_cases hj : i ∈ T <;> simp [hi, hj]

lemma erase_mono_fix {S T : Finset ι} (hST : S ⊆ T) {x : FreeGroup ι}
    (hx : erase S x = x) : erase T x = x := by
  classical
  rw [← hx, ← MonoidHom.comp_apply, erase_comp, Finset.inter_eq_right.mpr hST, hx]

lemma exists_erase_fix (x : FreeGroup ι) : ∃ S : Finset ι, erase S x = x := by
  classical
  induction x using FreeGroup.induction_on with
  | one => exact ⟨∅, map_one _⟩
  | of i => exact ⟨{i}, by simp⟩
  | inv_of i hi =>
      obtain ⟨S, hS⟩ := hi
      exact ⟨S, by simp [hS]⟩
  | mul x y hx hy =>
      obtain ⟨S, hS⟩ := hx
      obtain ⟨T, hT⟩ := hy
      exact ⟨S ∪ T, by rw [map_mul,
        erase_mono_fix Finset.subset_union_left hS,
        erase_mono_fix Finset.subset_union_right hT]⟩

lemma peripheral_erase_of_card_le_one [Nonempty ι] (S : Finset ι) (hS : S.card ≤ 1)
    (x : FreeGroup ι) : Peripheral (erase S x) := by
  classical
  obtain ⟨i, hi⟩ := Finset.card_le_one_iff_subset_singleton.mp hS
  have hmem : erase S x ∈ Subgroup.zpowers (FreeGroup.of i) := by
    induction x using FreeGroup.induction_on with
    | one => simp
    | of j =>
        by_cases hj : j ∈ S
        · have hji : j = i := Finset.mem_singleton.mp (hi hj)
          subst j
          simp [hj]
        · simp [hj]
    | inv_of j hj => simpa using (Subgroup.zpowers (FreeGroup.of i)).inv_mem hj
    | mul y z hy hz => simpa using (Subgroup.zpowers (FreeGroup.of i)).mul_mem hy hz
  obtain ⟨n, hn⟩ := hmem
  exact ⟨i, n, hn ▸ IsConj.refl _⟩

/-- The projected conjugating automorphism factors through the corresponding
projection of its source. This does not assert literal support invariance. -/
lemma erase_conjugating_factor (σ : Equiv ι ι) (ψ : MulAut (FreeGroup ι))
    (hψ : ∀ i, IsConj (ψ (FreeGroup.of i)) (FreeGroup.of (σ i))) (S : Finset ι) :
    ((erase (S.image σ)).comp ψ.toMonoidHom).comp (erase S) =
      (erase (S.image σ)).comp ψ.toMonoidHom := by
  classical
  apply FreeGroup.ext_hom
  intro i
  by_cases hi : i ∈ S
  · simp [hi]
  · have hnot : σ i ∉ S.image σ := by simpa using hi
    have he : erase (S.image σ) (ψ (FreeGroup.of i)) = 1 := by
      apply isConj_one_left.mp
      simpa [hnot] using (erase (S.image σ)).map_isConj (hψ i)
    simp [hi, he]

lemma peripheral_erase_conjugating [Nonempty ι] (σ : Equiv ι ι) (ψ : MulAut (FreeGroup ι))
    (hψ : ∀ i, IsConj (ψ (FreeGroup.of i)) (FreeGroup.of (σ i)))
    (S : Finset ι) (x : FreeGroup ι) (hx : Peripheral (erase S x)) :
    Peripheral (erase (S.image σ) (ψ x)) := by
  classical
  have hp : Peripheral (ψ (erase S x)) :=
    hx.map ψ.toMonoidHom fun i => (peripheral_of (σ i)).of_isConj (hψ i)
  have he := peripheral_erase (S.image σ) hp
  have hf := DFunLike.congr_fun (erase_conjugating_factor σ ψ hψ S) x
  exact hf ▸ he

omit [DecidableEq ι] in
lemma inverse_basis_conjugating (σ : Equiv ι ι) (ψ : MulAut (FreeGroup ι))
    (hψ : ∀ i, IsConj (ψ (FreeGroup.of i)) (FreeGroup.of (σ i))) (i : ι) :
    IsConj (ψ.symm (FreeGroup.of i)) (FreeGroup.of (σ.symm i)) := by
  have h := ψ.symm.toMonoidHom.map_isConj (hψ (σ.symm i))
  simpa using h.symm

lemma peripheral_erase_conjugating_iff [Nonempty ι] (σ : Equiv ι ι) (ψ : MulAut (FreeGroup ι))
    (hψ : ∀ i, IsConj (ψ (FreeGroup.of i)) (FreeGroup.of (σ i)))
    (S : Finset ι) (x : FreeGroup ι) :
    Peripheral (erase (S.image σ) (ψ x)) ↔ Peripheral (erase S x) := by
  classical
  constructor
  · intro h
    have h' := peripheral_erase_conjugating σ.symm ψ.symm
      (inverse_basis_conjugating σ ψ hψ) (S.image σ) (ψ x) h
    simpa [Finset.image_image] using h'
  · exact peripheral_erase_conjugating σ ψ hψ S x

end

end Submission.FreeGroupPeripheralProjection
