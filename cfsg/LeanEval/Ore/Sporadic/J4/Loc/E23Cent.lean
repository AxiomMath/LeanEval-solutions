module

public import CFSG.LocalAnalysis.QuasithinUnique.Ch1.L239PairsSporJ4CheckInputs
public import CFSG.LocalAnalysis.QuasithinUnique.Ch1.L239PairsSporJ4Data

public section

namespace CFSG.LeanEval.Ore.J4Loc

open CFSG.QuasithinUnique.Vol2Native.L239.J4Pairs Equiv

theorem tau0_fix : tauOf 0 16 = 16 := by decide +kernel

theorem tau0_uniq : ∀ y : Fin 24, tauOf 0 y = y → y = 16 := by decide +kernel

theorem tau0_cover : ∀ y : Fin 24, y ≠ 16 → ∃ k : Fin 23, ((tauOf 0) ^ (k : ℕ)) 0 = y := by
  decide +kernel

/-- the centraliser of a permutation with a regular cycle and one fixed point is small -/
theorem card_centralizer_le_of_cycle {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) (a f : α)
    (hf : σ f = f) (huniq : ∀ y, σ y = y → y = f) (haf : a ≠ f)
    (hcov : ∀ y, y ≠ f → ∃ k : ℕ, (σ ^ k) a = y) :
    Nat.card (Subgroup.centralizer ({σ} : Set (Perm α))) ≤ Fintype.card α - 1 := by
  have hcomm : ∀ g : Subgroup.centralizer ({σ} : Set (Perm α)), (g : Perm α) * σ = σ * g := fun g =>
    Subgroup.mem_centralizer_singleton_iff.1 g.2
  have hgf : ∀ g : Subgroup.centralizer ({σ} : Set (Perm α)), (g : Perm α) f = f := by
    intro g
    apply huniq
    have := congrArg (fun m : Perm α => m f) (hcomm g)
    simp only [Perm.mul_apply, hf] at this
    exact this.symm
  have hgk : ∀ (g : Subgroup.centralizer ({σ} : Set (Perm α))) (k : ℕ),
      (g : Perm α) ((σ ^ k) a) = (σ ^ k) ((g : Perm α) a) := by
    intro g k
    have : (g : Perm α) * σ ^ k = σ ^ k * g := by
      induction k with
      | zero => simp
      | succ k ih =>
        calc (g : Perm α) * σ ^ (k + 1) = ((g : Perm α) * σ ^ k) * σ := by rw [pow_succ, mul_assoc]
          _ = σ ^ k * ((g : Perm α) * σ) := by rw [ih, mul_assoc]
          _ = σ ^ (k + 1) * g := by rw [hcomm g, ← mul_assoc, ← pow_succ]
    exact congrArg (fun m : Perm α => m a) this
  have hne : ∀ g : Subgroup.centralizer ({σ} : Set (Perm α)), (g : Perm α) a ≠ f := by
    intro g h
    apply haf
    apply (g : Perm α).injective
    rw [h, hgf g]
  let φ : Subgroup.centralizer ({σ} : Set (Perm α)) → {y : α // y ≠ f} := fun g => ⟨(g : Perm α) a, hne g⟩
  have hφ : Function.Injective φ := by
    intro g g' e
    have e1 : (g : Perm α) a = (g' : Perm α) a := congrArg Subtype.val e
    apply Subtype.ext
    apply Perm.ext
    intro y
    by_cases hy : y = f
    · rw [hy, hgf g, hgf g']
    · obtain ⟨k, rfl⟩ := hcov y hy
      rw [hgk g k, hgk g' k, e1]
  have := Nat.card_le_card_of_injective φ hφ
  rwa [Nat.card_eq_fintype_card (α := {y : α // y ≠ f}), Fintype.card_subtype_compl,
    Fintype.card_subtype_eq] at this

end CFSG.LeanEval.Ore.J4Loc
