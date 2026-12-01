module

public import LeanEval.Ore.Lie.F4.GaussH2GenGrpE

/-!
# H2′ char-free B2 (raising side): the proof of `gen_E_grp`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.TauCetiBridge.BigCell

variable {τ : Tag} {K : Type} [Field K]

theorem gen_E_grp_core (A : Module.End K (RootModule τ K))
    (hcomm : ∀ j (n : ℕ), 1 ≤ n → xCoeff τ K j n * A = A * xCoeff τ K j n) (hpos : 0 < nLab τ)
    (hlast : A (Finsupp.single ((posEquiv τ).symm ⟨nLab τ - 1, by omega⟩) 1) = 0) : A = 0 := by
  have hc : ∀ j (n : ℕ), 1 ≤ n → ∀ v, A (xCoeff τ K j n v) = xCoeff τ K j n (A v) :=
    fun j n hn v => (LinearMap.congr_fun (hcomm j n hn) v).symm
  have step : ∀ (j : Fin τ.rank) (n : ℕ), 1 ≤ n → ∀ (b' b : Label τ),
      xCoeff τ K j n (Finsupp.single b' 1) = Finsupp.single b 1 →
      A (Finsupp.single b' 1) = 0 → A (Finsupp.single b 1) = 0 := by
    intro j n hn b' b hb hz
    rw [← hb, hc j n hn, hz, map_zero]
  haveI : IsTrans (Label τ) (fun c b => c.weight < b.weight) := ⟨fun a b c h1 h2 => h1.trans h2⟩
  haveI : Std.Irrefl (fun c b : Label τ => c.weight < b.weight) := ⟨fun a => lt_irrefl _⟩
  have hwf : WellFounded (fun c b : Label τ => c.weight < b.weight) :=
    Finite.wellFounded_of_trans_of_irrefl _
  have key : ∀ b : Label τ, A (Finsupp.single b 1) = 0 := by
    intro b
    induction b using hwf.induction with
    | _ b ih =>
      rcases b with j | ⟨β, hβ⟩
      · -- h_j = E_j e_{-α_j}
        refine step j 1 le_rfl (Sum.inr ⟨-Pi.single j 1, isRoot_neg_single τ j⟩) _ ?_
          (ih _ (by simp [Label.weight, height]))
        have := xCoeff_rootVec_neg_single (τ := τ) (R := K) j 1
        rw [rootVec_eq_single (isRoot_neg_single τ j)] at this
        simpa [hVec] using this
      · rcases gen_factN_E τ β (mem_rootFinset.2 hβ) with ⟨i, rfl⟩ | ⟨j, h1, h2, hj⟩ | hlow
        · refine step i 2 (by norm_num) (Sum.inr ⟨-Pi.single i 1, isRoot_neg_single τ i⟩) _ ?_
            (ih _ (by simp [Label.weight, genE_height_single, genE_height_neg_single]))
          have := xCoeff_rootVec_neg_single (τ := τ) (R := K) i 2
          rw [rootVec_eq_single (isRoot_neg_single τ i),
            rootVec_eq_single (isRoot_single τ i)] at this
          simpa using this
        · have hβ1 : IsRoot τ (β + (-1 : ℤ) • Pi.single j 1) := by
            have : β + (-1 : ℤ) • Pi.single j 1 = β - Pi.single j 1 := by
              simp [sub_eq_add_neg]
            rw [this]; exact mem_rootFinset.1 hj
          obtain ⟨hall, -, htr⟩ := root_string_transport hβ j h1 h2
          have hsd1 : 1 ≤ stringDown τ j β := by
            have := ((hall (-1)).1 hβ1).1
            omega
          obtain ⟨hγ, hγ1, hγ2, -, hdn⟩ :=
            htr (-(stringDown τ j β : ℤ)) le_rfl (by omega)
          have hdn0 : stringDown τ j (β + (-(stringDown τ j β : ℤ)) • Pi.single j 1) = 0 := by
            omega
          have hh : height (β + (-(stringDown τ j β : ℤ)) • (Pi.single j 1 : Fin τ.rank → ℤ)) =
              height β - stringDown τ j β := by
            simp [height, Finset.sum_add_distrib, Pi.single_apply]
            ring
          refine step j (stringDown τ j β) hsd1 (Sum.inr ⟨_, hγ⟩) _ ?_
            (ih _ (by simp only [Label.weight]; omega))
          have := xCoeff_rootVec_of_ne (τ := τ) (R := K) j (stringDown τ j β) hγ hγ1 hγ2
          rw [hdn0, zero_add, Nat.choose_self, Nat.cast_one, one_smul] at this
          have e : β + (-(stringDown τ j β : ℤ)) • Pi.single j 1 +
              ((stringDown τ j β : ℕ) : ℤ) • Pi.single j 1 = β := by
            simp
          rw [e, rootVec_eq_single hβ, rootVec_eq_single hγ] at this
          exact this
        · have := lowest_is_last hβ hlow hpos
          rw [← this, Equiv.symm_apply_apply] at hlast
          exact hlast
  refine Finsupp.lhom_ext' fun b => LinearMap.ext_ring ?_
  simpa using key b

theorem gen_E_grp (A : Matrix (Fin (nLab τ)) (Fin (nLab τ)) K)
    (hcomm : ∀ j (n : ℕ), 1 ≤ n → En τ K j n * A = A * En τ K j n)
    (hl : ∀ (hpos : 0 < nLab τ) (a : Fin (nLab τ)), A a ⟨nLab τ - 1, by omega⟩ = 0) : A = 0 := by
  by_cases hpos : 0 < nLab τ
  swap
  · ext a; exact absurd a.2 (by omega)
  set Aop := (natMat τ K).symm A with hAop
  have hA : natMat τ K Aop = A := by rw [hAop]; exact AlgEquiv.apply_symm_apply _ _
  have hc : ∀ j (n : ℕ), 1 ≤ n → xCoeff τ K j n * Aop = Aop * xCoeff τ K j n := fun j n hn => by
    apply (natMat τ K).injective
    rw [map_mul, map_mul, hA, ← En_eq_natMat]
    exact hcomm j n hn
  have h0 : Aop = 0 := by
    refine gen_E_grp_core Aop hc hpos ?_
    ext a
    have := natMat_apply Aop (posEquiv τ a) ⟨nLab τ - 1, by omega⟩
    rw [hA, Equiv.symm_apply_apply] at this
    have h := hl hpos (posEquiv τ a)
    rw [this] at h
    simpa using h
  rw [← hA, h0, map_zero]

end CFSG.LeanEval.Ore.Chev
