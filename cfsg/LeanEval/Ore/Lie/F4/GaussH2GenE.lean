module

public import LeanEval.Ore.Lie.F4.GaussH2Defs
public import LeanEval.Ore.Lie.F4.GaussH2GenFacts
public import CFSG.Blueprint.ChevalleyInfinitesimals
public import CFSG.Blueprint.ChevalleyRootGroupsTriangular

/-!
# H2′ W2b: `gen_E` helpers (a matrix commuting with every `E_j` and killing the lowest vector is 0).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.TauCetiBridge.BigCell Polynomial

variable {τ : Tag} {K : Type} [Field K]

theorem Emat_apply (j : Fin τ.rank) (a b : Fin (nLab τ)) :
    Emat τ K j a b = infE τ K j (Finsupp.single ((posEquiv τ).symm b) 1) ((posEquiv τ).symm a) := by
  have h1 : Emat τ K j a b = (((xOp τ ℤ[X] j X (Finsupp.single ((posEquiv τ).symm b) 1)
      ((posEquiv τ).symm a)).coeff 1 : ℤ) : K) := by
    unfold Emat Ax AxP
    rw [natMat_apply]
  rw [h1, coeff_xOp_X_single_apply]
  have := mapRange_xCoeff_single (Int.castRingHom K) j 1 ((posEquiv τ).symm b)
  have h2 := congrArg (fun f => f ((posEquiv τ).symm a)) this
  simp only [Finsupp.mapRange_apply, eq_intCast] at h2
  simp only [xCoeff_one] at h2 ⊢
  exact h2

theorem natMat_infE (j : Fin τ.rank) : natMat τ K (infE τ K j) = Emat τ K j := by
  ext a b
  rw [natMat_apply, Emat_apply]


theorem exists_adj_cartan (τ : Tag) (i : Fin τ.rank) : ∃ j, j ≠ i ∧ τ.cartan j i ≠ 0 := by
  cases τ <;> revert i <;> decide +kernel

theorem exists_ne_rank (τ : Tag) (i : Fin τ.rank) : ∃ j, j ≠ i := by
  obtain ⟨j, hj, -⟩ := exists_adj_cartan τ i
  exact ⟨j, hj⟩

theorem genE_height_sub_single (β : Fin τ.rank → ℤ) (j : Fin τ.rank) :
    height (β - Pi.single j 1) = height β - 1 := by
  simp [height, Finset.sum_sub_distrib]

theorem genE_height_single (j : Fin τ.rank) : height (Pi.single j 1 : Fin τ.rank → ℤ) = 1 := by
  simp [height]

theorem genE_height_neg_single (j : Fin τ.rank) : height (-Pi.single j 1 : Fin τ.rank → ℤ) = -1 := by
  simp [height]

theorem lowest_is_last {β : Fin τ.rank → ℤ} (hβ : IsRoot τ β)
    (hlow : ∀ γ ∈ rootFinset τ, γ ≠ β → height β < height γ) (hpos : 0 < nLab τ) :
    posEquiv τ (Sum.inr ⟨β, hβ⟩) = ⟨nLab τ - 1, by omega⟩ := by
  have hneg : height β < 0 := by
    have i : Fin τ.rank := ⟨0, by cases τ <;> decide⟩
    obtain ⟨i', hi'⟩ := exists_ne_rank τ i
    by_cases h : (-Pi.single i' 1 : Fin τ.rank → ℤ) = β
    · rw [← h, genE_height_neg_single]; norm_num
    · have := hlow _ (mem_rootFinset.2 (isRoot_neg_single τ i')) h
      rw [genE_height_neg_single] at this; omega
  have hlt : ∀ c : Label τ, c ≠ Sum.inr ⟨β, hβ⟩ → posEquiv τ c < posEquiv τ (Sum.inr ⟨β, hβ⟩) := by
    intro c hc
    rw [← precedes_iff_posEquiv_lt]
    left
    rcases c with i | ⟨γ, hγ⟩
    · simp only [Label.weight]; exact hneg
    · have hγβ : γ ≠ β := fun e => hc (by subst e; rfl)
      exact hlow γ (mem_rootFinset.2 hγ) hγβ
  by_contra hne
  have hle : posEquiv τ (Sum.inr ⟨β, hβ⟩) < ⟨nLab τ - 1, by omega⟩ := by
    have := (posEquiv τ (Sum.inr ⟨β, hβ⟩)).2
    rw [Fin.lt_def]
    have : (posEquiv τ (Sum.inr ⟨β, hβ⟩)).val ≠ nLab τ - 1 := fun e => hne (Fin.ext e)
    simp only; omega
  have hc : (posEquiv τ).symm ⟨nLab τ - 1, by omega⟩ ≠ Sum.inr ⟨β, hβ⟩ := by
    intro e
    rw [Equiv.symm_apply_eq] at e
    exact hne e.symm
  have := hlt _ hc
  rw [Equiv.apply_symm_apply] at this
  exact absurd (this.trans hle) (lt_irrefl _)

theorem gen_E_core (hU : UnitStr τ K) (A : Module.End K (RootModule τ K))
    (hcomm : ∀ j, infE τ K j * A = A * infE τ K j) (hpos : 0 < nLab τ)
    (hlast : A (Finsupp.single ((posEquiv τ).symm ⟨nLab τ - 1, by omega⟩) 1) = 0) : A = 0 := by
  have hc : ∀ j v, A (infE τ K j v) = infE τ K j (A v) := fun j v =>
    (LinearMap.congr_fun (hcomm j) v).symm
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
        have h := infE_rootVec_neg_single (τ := τ) (R := K) j
        rw [rootVec_eq_single (isRoot_neg_single τ j)] at h
        have h' : Finsupp.single (Sum.inl j) 1 = infE τ K j (Finsupp.single
            (Sum.inr ⟨-Pi.single j 1, isRoot_neg_single τ j⟩) 1) := h.symm
        rw [h', hc, ih _ (by simp [Label.weight, height]), map_zero]
      · rcases gen_fact_E τ β (mem_rootFinset.2 hβ) with ⟨i, rfl⟩ | ⟨j, hj, hne⟩ | hlow
        · obtain ⟨j, hji, hcj⟩ := exists_adj_cartan τ i
          have h := infE_hVec (τ := τ) (R := K) i j
          rw [rootVec_eq_single (isRoot_single τ i)] at h
          have h0 : A (Finsupp.single (Sum.inl j) 1) = 0 :=
            ih _ (by simp [Label.weight, genE_height_single])
          have h1 : A (infE τ K i (Finsupp.single (Sum.inl j) 1)) = 0 := by rw [hc, h0, map_zero]
          have h2 : infE τ K i (Finsupp.single (Sum.inl j) 1) =
              ((τ.cartan j i).natAbs : K) • Finsupp.single (Sum.inr ⟨Pi.single i 1, hβ⟩) 1 := h
          rw [h2, map_smul] at h1
          exact (smul_eq_zero.1 h1).resolve_left (hU.2.2 j i hji hcj)
        · have hγ : IsRoot τ (β - Pi.single j 1) := mem_rootFinset.1 hj
          have h2 : β - Pi.single j 1 ≠ -Pi.single j 1 := by
            intro e
            apply hβ.ne_zero
            have : β = (β - Pi.single j 1) + Pi.single j 1 := by abel
            rw [this, e]; abel
          have hadd : β - Pi.single j 1 + Pi.single j 1 = β := sub_add_cancel _ _
          have h := infE_rootVec_of_ne (τ := τ) (R := K) j hγ hne h2
          rw [hadd, rootVec_eq_single hβ, rootVec_eq_single hγ] at h
          have h0 : A (Finsupp.single (Sum.inr ⟨β - Pi.single j 1, hγ⟩) 1) = 0 :=
            ih _ (by simp [Label.weight, genE_height_sub_single])
          have h1 : A (infE τ K j (Finsupp.single (Sum.inr ⟨β - Pi.single j 1, hγ⟩) 1)) = 0 := by
            rw [hc, h0, map_zero]
          rw [h, map_smul] at h1
          refine (smul_eq_zero.1 h1).resolve_left (hU.2.1 j _ hγ hne h2 ?_)
          rw [hadd]; exact hβ
        · have := lowest_is_last hβ hlow hpos
          rw [← this, Equiv.symm_apply_apply] at hlast
          exact hlast
  refine Finsupp.lhom_ext' fun b => LinearMap.ext_ring ?_
  simpa using key b

theorem gen_E_proof (hU : UnitStr τ K) (A : Matrix (Fin (nLab τ)) (Fin (nLab τ)) K)
    (hcomm : ∀ j, Emat τ K j * A = A * Emat τ K j)
    (hl : ∀ (hpos : 0 < nLab τ) (a : Fin (nLab τ)), A a ⟨nLab τ - 1, by omega⟩ = 0) : A = 0 := by
  by_cases hpos : 0 < nLab τ
  swap
  · ext a; exact absurd a.2 (by omega)
  set Aop := (natMat τ K).symm A with hAop
  have hA : natMat τ K Aop = A := by rw [hAop]; exact AlgEquiv.apply_symm_apply _ _
  have hc : ∀ j, infE τ K j * Aop = Aop * infE τ K j := fun j => by
    apply (natMat τ K).injective
    rw [map_mul, map_mul, hA, natMat_infE]
    exact hcomm j
  have h0 : Aop = 0 := by
    refine gen_E_core hU Aop hc hpos ?_
    ext a
    have := natMat_apply Aop (posEquiv τ a) ⟨nLab τ - 1, by omega⟩
    rw [hA, Equiv.symm_apply_apply] at this
    have h := hl hpos (posEquiv τ a)
    rw [this] at h
    simpa using h
  rw [← hA, h0, map_zero]

end CFSG.LeanEval.Ore.Chev
