module

public import LeanEval.Ore.Lie.F4.GaussH2Defs
public import LeanEval.Ore.Lie.F4.GaussH2GenFacts
public import LeanEval.Ore.Lie.F4.GaussH2GenE
public import CFSG.Blueprint.ChevalleyInfinitesimals

/-!
# H2′ W2: generation by the lowering/raising operators

`F_j` (resp. `E_j`) are the first-order parts of `y_j(w)`, `x_j(w)` on the root module.
The root module is generated from its highest (resp. lowest) vector by the `F_j` (resp. `E_j`):
`F_j e_γ = (stringUp+1) e_{γ-α_j}`, `F_j e_{α_j} = h_j`, `F_i h_j = |C_{ji}| e_{-α_i}`.
Consequently a matrix commuting with every `F_j` and killing the top vector is zero.
Position `0` in `posEquiv` is the highest root `ρ`, position `nLab-1` the lowest `-ρ`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.TauCetiBridge.BigCell

variable {τ : Tag} {K : Type} [Field K]

theorem Fmat_eq_natMat_infF (j : Fin τ.rank) :
    Fmat τ K j = natMat τ K (infF τ K j) := by
  ext a b
  have h1 : Fmat τ K j a b = ((yCoeff τ ℤ j 1 (Finsupp.single ((posEquiv τ).symm b) 1)
      ((posEquiv τ).symm a) : ℤ) : K) := by
    have e : Fmat τ K j a b = (((Ay τ j a b).coeff 1 : ℤ) : K) := by
      simp only [Fmat]
    rw [e, Ay, natMat_apply, coeff_yOp_X_single_apply]
  rw [h1, natMat_apply, ← yCoeff_one]
  have := congrArg (fun v => v ((posEquiv τ).symm a))
    (mapRange_yCoeff_single (f := Int.castRingHom K) j 1 ((posEquiv τ).symm b))
  simpa using this

theorem gen_F (hU : UnitStr τ K) (A : Matrix (Fin (nLab τ)) (Fin (nLab τ)) K)
    (hcomm : ∀ j, Fmat τ K j * A = A * Fmat τ K j)
    (h0 : ∀ (hpos : 0 < nLab τ) (a : Fin (nLab τ)), A a ⟨0, hpos⟩ = 0) : A = 0 := by
  classical
  set f := (natMat τ K).symm A with hf
  have hA : A = natMat τ K f := by simp [hf]
  have hc : ∀ j, infF τ K j * f = f * infF τ K j := by
    intro j
    apply (natMat τ K).injective
    have := hcomm j
    rw [Fmat_eq_natMat_infF] at this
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
  have step : ∀ (j : Fin τ.rank) (b' b : Label τ) (c : K), c ≠ 0 →
      infF τ K j (Finsupp.single b' 1) = c • Finsupp.single b 1 → f (Finsupp.single b' 1) = 0 →
      f (Finsupp.single b 1) = 0 := by
    intro j b' b c hc0 hb hz
    have h1 : f (infF τ K j (Finsupp.single b' 1)) = 0 := by
      have := congrArg (fun g => g (Finsupp.single b' 1)) (hc j)
      simp only [Module.End.mul_apply] at this
      rw [← this, hz]
      simp
    rw [hb, map_smul] at h1
    exact (smul_eq_zero.1 h1).resolve_left hc0
  have hsimple : ∀ i : Fin τ.rank, τ.cartan i i = 2 := fun i => Tag.cartan_self τ i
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
        refine step j _ _ 1 one_ne_zero ?_ (IH _ hp)
        have := infF_rootVec_single (τ := τ) (R := K) j
        rw [rootVec_eq_single_of_isRoot (isRoot_single τ j)] at this
        simpa [hVec] using this
      · have hmem : β ∈ rootFinset τ := mem_rootFinset.2 hβ
        rcases gen_fact_F τ β hmem with ⟨i, rfl⟩ | ⟨j, hj, hj2⟩ | hmax
        · obtain ⟨j, hji, hcj⟩ := exists_adj_cartan τ i
          have hp : Label.Precedes (Sum.inl j : Label τ) (Sum.inr ⟨-Pi.single i 1, hβ⟩) := by
            left; simp [Label.weight, height]
          refine step i _ _ (((τ.cartan j i).natAbs : ℕ) : K) ?_ ?_ (IH _ hp)
          · exact hU.2.2 j i hji hcj
          · have := infF_hVec (τ := τ) (R := K) i j
            rw [rootVec_eq_single_of_isRoot hβ] at this
            simpa [hVec] using this
        · have hγ : IsRoot τ (β + Pi.single j 1) := mem_rootFinset.1 hj
          have hne : β + Pi.single j 1 ≠ Pi.single j 1 := by
            intro h
            exact hβ.ne_zero (by simpa using h)
          have hβ' : IsRoot τ (β + Pi.single j 1 - Pi.single j 1) := by simpa using hβ
          have hp : Label.Precedes (Sum.inr ⟨β + Pi.single j 1, hγ⟩ : Label τ) (Sum.inr ⟨β, hβ⟩) := by
            left; simp [Label.weight, height, Finset.sum_add_distrib]
          refine step j _ _ (((stringUp τ j (β + Pi.single j 1) + 1 : ℕ)) : K)
            (hU.1 j _ hγ hne hj2 hβ') ?_ (IH _ hp)
          have := infF_rootVec_of_ne (τ := τ) (R := K) j hγ hne hj2
          rw [rootVec_eq_single_of_isRoot hγ] at this
          rw [rootVec_eq_single_of_isRoot hβ'] at this
          simpa using this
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

theorem gen_E (hU : UnitStr τ K) (A : Matrix (Fin (nLab τ)) (Fin (nLab τ)) K)
    (hcomm : ∀ j, Emat τ K j * A = A * Emat τ K j)
    (hl : ∀ (hpos : 0 < nLab τ) (a : Fin (nLab τ)), A a ⟨nLab τ - 1, by omega⟩ = 0) : A = 0 :=
  gen_E_proof hU A hcomm hl

end CFSG.LeanEval.Ore.Chev
