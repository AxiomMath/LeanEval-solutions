module

public import LeanEval.Ore.Lie.F4.GaussH2FnNat
public import LeanEval.Ore.Lie.F4.GaussH2GenFactsN
public import LeanEval.Ore.Lie.F4.GaussH2GenE
public import CFSG.Blueprint.ChevalleyInfinitesimals
public import CFSG.Blueprint.ChevalleyStrings

/-!
# H2′ char-free B2: `gen_F_grp` (no `UnitStr`)

A matrix commuting with every divided power `Fn j n` (`n ≥ 1`) and killing the top vector is zero.
Each non-top label is reached from a preceding one by a divided power with coefficient `1`:
from the top of the `j`-string (`C(0+u,u)=1`), `e_{α_i} ↦ e_{-α_i}` by `Fn i 2`, `e_{α_j} ↦ h_j` by `Fn j 1`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.TauCetiBridge.BigCell

variable {τ : Tag} {K : Type} [Field K]

theorem gen_F_grp (A : Matrix (Fin (nLab τ)) (Fin (nLab τ)) K)
    (hcomm : ∀ j (n : ℕ), 1 ≤ n → Fn τ K j n * A = A * Fn τ K j n)
    (h0 : ∀ (hpos : 0 < nLab τ) (a : Fin (nLab τ)), A a ⟨0, hpos⟩ = 0) : A = 0 := by
  classical
  set f := (natMat τ K).symm A with hf
  have hA : A = natMat τ K f := by simp [hf]
  have hc : ∀ j (n : ℕ), 1 ≤ n → yCoeff τ K j n * f = f * yCoeff τ K j n := by
    intro j n hn
    apply (natMat τ K).injective
    have := hcomm j n hn
    rw [Fn_eq_natMat] at this
    simpa [hA] using this
  have hr : 0 < τ.rank := by cases τ <;> decide
  have hpos : 0 < nLab τ :=
    Fintype.card_pos_iff.2 ⟨Sum.inl ⟨0, hr⟩⟩
  set t : Label τ := (posEquiv τ).symm ⟨0, hpos⟩ with ht
  have ht0 : f (Finsupp.single t 1) = 0 := by
    ext c
    have := h0 hpos (posEquiv τ c)
    rw [hA, natMat_apply, Equiv.symm_apply_apply] at this
    simpa using this
  -- t precedes every other label
  have htp : ∀ c : Label τ, c ≠ t → t.Precedes c := by
    intro c hc'
    rcases Label.precedes_or_precedes hc' with h | h
    · have := Label.position_lt_position h
      have h2 : (posEquiv τ t).val = 0 := by simp [ht]
      rw [posEquiv_val] at h2
      omega
    · exact h
  have step : ∀ (j : Fin τ.rank) (n : ℕ), 1 ≤ n → ∀ (b' b : Label τ),
      yCoeff τ K j n (Finsupp.single b' 1) = Finsupp.single b 1 → f (Finsupp.single b' 1) = 0 →
      f (Finsupp.single b 1) = 0 := by
    intro j n hn b' b hb hz
    have h1 : f (yCoeff τ K j n (Finsupp.single b' 1)) = 0 := by
      have := congrArg (fun g => g (Finsupp.single b' 1)) (hc j n hn)
      simp only [Module.End.mul_apply] at this
      rw [← this, hz]
      simp
    rwa [hb] at h1
  have hall : ∀ n : ℕ, ∀ b : Label τ, (posEquiv τ b).val = n → f (Finsupp.single b 1) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro b hb
      have IH : ∀ b' : Label τ, b'.Precedes b → f (Finsupp.single b' 1) = 0 := fun b' h =>
        ih _ (by rw [← hb, posEquiv_val, posEquiv_val]; exact Label.position_lt_position h) b' rfl
      by_cases hbt : b = t
      · rw [hbt]; exact ht0
      rcases b with j | ⟨β, hβ⟩
      · -- Cartan label: h_j = F_j e_{α_j}
        have hp : Label.Precedes (Sum.inr ⟨Pi.single j 1, isRoot_single τ j⟩ : Label τ) (Sum.inl j) := by
          left; simp [Label.weight, height]
        refine step j 1 le_rfl _ _ ?_ (IH _ hp)
        have := yCoeff_rootVec_single (τ := τ) (R := K) j 1
        rw [rootVec_eq_single_of_isRoot (isRoot_single τ j)] at this
        simpa [hVec] using this
      · have hmem : β ∈ rootFinset τ := mem_rootFinset.2 hβ
        rcases gen_factN_F τ β hmem with ⟨i, rfl⟩ | ⟨j, hj1, hj2, hj3⟩ | hmax
        · have hp : Label.Precedes (Sum.inr ⟨Pi.single i 1, isRoot_single τ i⟩ : Label τ)
              (Sum.inr ⟨-Pi.single i 1, hβ⟩) := by
            left; simp [Label.weight, height]
          refine step i 2 (by norm_num) _ _ ?_ (IH _ hp)
          have := yCoeff_rootVec_single (τ := τ) (R := K) i 2
          rw [rootVec_eq_single_of_isRoot (isRoot_single τ i),
            rootVec_eq_single_of_isRoot (isRoot_neg_single τ i)] at this
          simpa using this
        · obtain ⟨hall', -, htr⟩ := root_string_transport hβ j hj1 hj2
          have hβ1 : IsRoot τ (β + (1 : ℤ) • Pi.single j 1) := by
            rw [one_smul]; exact mem_rootFinset.1 hj3
          have hu1 : 1 ≤ stringUp τ j β := by
            have := ((hall' 1).1 hβ1).2
            exact_mod_cast this
          obtain ⟨hγ, hγ1, hγ2, hup, -⟩ := htr (stringUp τ j β : ℤ) (by omega) le_rfl
          have hup0 : stringUp τ j (β + (stringUp τ j β : ℤ) • Pi.single j 1) = 0 := by omega
          have hh : height (β + (stringUp τ j β : ℤ) • (Pi.single j 1 : Fin τ.rank → ℤ)) =
              height β + stringUp τ j β := by
            simp [height, Finset.sum_add_distrib, Pi.single_apply]
          have hp : Label.Precedes
              (Sum.inr ⟨β + (stringUp τ j β : ℤ) • Pi.single j 1, hγ⟩ : Label τ)
              (Sum.inr ⟨β, hβ⟩) := by
            left; simp only [Label.weight]; omega
          refine step j (stringUp τ j β) hu1 _ _ ?_ (IH _ hp)
          have := yCoeff_rootVec_of_ne (τ := τ) (R := K) j (stringUp τ j β) hγ hγ1 hγ2
          rw [hup0, zero_add, Nat.choose_self, Nat.cast_one, one_smul,
            add_sub_cancel_right] at this
          rw [rootVec_eq_single_of_isRoot hγ, rootVec_eq_single_of_isRoot hβ] at this
          exact this
        · exfalso
          apply hbt
          -- t = inr β0 is the unique maximal-height root
          have hne' : (Sum.inr ⟨β, hβ⟩ : Label τ) ≠ t := hbt
          have hp := htp _ hne'
          have hr2 : 1 < τ.rank := by cases τ <;> decide
          have hbpos : 1 < height β := by
            have hk : ∃ k : Fin τ.rank, (Pi.single k 1 : Fin τ.rank → ℤ) ≠ β := by
              by_contra hcon
              push Not at hcon
              have e0 := congrFun ((hcon ⟨0, hr⟩).trans (hcon ⟨1, hr2⟩).symm) ⟨0, hr⟩
              simp at e0
            obtain ⟨k, hk⟩ := hk
            have := hmax _ (mem_rootFinset.2 (isRoot_single τ k)) hk
            simpa [height] using this
          clear_value t
          rcases t with i | ⟨β0, hβ0⟩
          · rcases hp with h | ⟨h, -⟩
            · simp [Label.weight] at h
              omega
            · simp [Label.weight] at h
              omega
          · have hne0 : β0 ≠ β := fun h => hne' (by subst h; rfl)
            have hlt := hmax β0 (mem_rootFinset.2 hβ0) hne0
            rcases hp with h | ⟨h, -⟩
            · simp [Label.weight] at h
              omega
            · simp [Label.weight] at h
              omega
  have h : f = 0 := by
    apply Finsupp.lhom_ext
    intro c r
    have : Finsupp.single c r = r • Finsupp.single c (1 : K) := by simp
    rw [this, map_smul, hall _ c rfl]
    simp
  rw [hA, h]; simp


end CFSG.LeanEval.Ore.Chev
