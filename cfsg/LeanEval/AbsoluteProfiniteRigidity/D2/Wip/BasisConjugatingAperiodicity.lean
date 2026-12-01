module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.FreeGroupPeripheralProjection

@[expose] public section

namespace Submission.FreeGroupPeripheralProjection

noncomputable section

variable {ι : Type*} [Nonempty ι] [DecidableEq ι]

omit [Nonempty ι] in
/-- A minimum-size detecting projection cannot contain generators outside a
finite set supporting the original word. -/
lemma minimal_detecting_subset {x : FreeGroup ι} (A S : Finset ι)
    (hA : erase A x = x) (hS : ¬ Peripheral (erase S x))
    (hmin : ∀ T : Finset ι, ¬ Peripheral (erase T x) → S.card ≤ T.card) : S ⊆ A := by
  have he : erase (S ∩ A) x = erase S x := by
    have h := DFunLike.congr_fun (erase_comp S A) x
    simpa only [MonoidHom.comp_apply, hA] using h.symm
  have hd : ¬ Peripheral (erase (S ∩ A) x) := by simpa only [he] using hS
  have heq : S ∩ A = S :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (hmin _ hd)
  rw [← heq]
  exact Finset.inter_subset_right

lemma peripheral_erase_periodic_iff (σ : Equiv ι ι) (ψ : MulAut (FreeGroup ι))
    (hψ : ∀ i, IsConj (ψ (FreeGroup.of i)) (FreeGroup.of (σ i)))
    (x : FreeGroup ι) (hx : IsConj (ψ x) x) (S : Finset ι) :
    Peripheral (erase (S.image σ) x) ↔ Peripheral (erase S x) := by
  have hc := (erase (S.image σ)).map_isConj hx
  constructor
  · intro h
    exact (peripheral_erase_conjugating_iff σ ψ hψ S x).mp (h.of_isConj hc)
  · intro h
    exact ((peripheral_erase_conjugating_iff σ ψ hψ S x).mpr h).of_isConj hc.symm

/-- If basis conjugacy classes have no finite invariant set of size two, every
periodic conjugacy class is a power of one basis class. No literal support
invariance for the conjugating automorphism is assumed. -/
theorem peripheral_of_basis_conjugating (σ : Equiv ι ι) (ψ : MulAut (FreeGroup ι))
    (hψ : ∀ i, IsConj (ψ (FreeGroup.of i)) (FreeGroup.of (σ i)))
    (hσ : ∀ S : Finset ι, S.image σ = S → S.card ≤ 1)
    (x : FreeGroup ι) (hx : IsConj (ψ x) x) : Peripheral x := by
  classical
  by_contra hnot
  obtain ⟨A, hA⟩ := exists_erase_fix x
  have hex : ∃ n : ℕ, ∃ S : Finset ι, S.card = n ∧ ¬ Peripheral (erase S x) :=
    ⟨A.card, A, rfl, by simpa only [hA] using hnot⟩
  let n : ℕ := Nat.find hex
  have hn : ∃ S : Finset ι, S.card = n ∧ ¬ Peripheral (erase S x) := Nat.find_spec hex
  have hmin (S : Finset ι) (hS : ¬ Peripheral (erase S x)) : n ≤ S.card :=
    Nat.find_min' hex ⟨S, rfl, hS⟩
  let F : Finset (Finset ι) := A.powerset.filter fun S => S.card = n ∧ ¬ Peripheral (erase S x)
  have hmem (S : Finset ι) (hc : S.card = n) (hd : ¬ Peripheral (erase S x)) : S ∈ F := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr ?_, hc, hd⟩
    exact minimal_detecting_subset A S hA hd fun T hT => hc ▸ hmin T hT
  have himage (S : Finset ι) (hS : S ∈ F) : S.image σ ∈ F := by
    obtain ⟨_, hc, hd⟩ := Finset.mem_filter.mp hS
    apply hmem
    · rw [Finset.card_image_of_injective _ σ.injective, hc]
    · intro hp
      exact hd ((peripheral_erase_periodic_iff σ ψ hψ x hx S).mp hp)
  let U : Finset ι := F.biUnion id
  have hUSub : U.image σ ⊆ U := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨S, hS, hjS⟩ := Finset.mem_biUnion.mp hj
    apply Finset.mem_biUnion.mpr
    exact ⟨S.image σ, himage S hS, Finset.mem_image.mpr ⟨j, hjS, rfl⟩⟩
  have hUeq : U.image σ = U :=
    Finset.eq_of_subset_of_card_le hUSub (by rw [Finset.card_image_of_injective _ σ.injective])
  have hU : U.card ≤ 1 := hσ U hUeq
  obtain ⟨S, hc, hd⟩ := hn
  have hSU : S ⊆ U := by
    intro i hi
    exact Finset.mem_biUnion.mpr ⟨S, hmem S hc hd, hi⟩
  exact hd (peripheral_erase_of_card_le_one S ((Finset.card_le_card hSU).trans hU) x)

omit [DecidableEq ι] in
/-- Interface with no decidable-equality assumption on the alphabet. -/
theorem isConj_generator_zpow_of_basis_conjugating
    (σ : Equiv ι ι) (ψ : MulAut (FreeGroup ι))
    (hψ : ∀ i, IsConj (ψ (FreeGroup.of i)) (FreeGroup.of (σ i)))
    (hσ : ∀ S : Finset ι, S.map σ.toEmbedding = S → S.card ≤ 1)
    (x : FreeGroup ι) (hx : IsConj (ψ x) x) :
    ∃ i : ι, ∃ n : ℤ, IsConj x ((FreeGroup.of i) ^ n) := by
  classical
  apply peripheral_of_basis_conjugating σ ψ hψ _ x hx
  intro S hS
  exact hσ S (by simpa only [Finset.map_eq_image, Equiv.coe_toEmbedding] using hS)

end

end Submission.FreeGroupPeripheralProjection
