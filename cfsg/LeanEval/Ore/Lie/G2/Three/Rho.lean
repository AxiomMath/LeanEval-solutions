module

public import LeanEval.Ore.Lie.G2.Three.Model

/-!
# G2(3): the homomorphism `ρ : R3 →* Perm (Fin 702)` and the codes of the generators
-/

public section

namespace CFSG.LeanEval.Ore.G2S

open CFSG.RankThree.PartTwo.Census.Carrier.G2Three CFSG.LeanEval.Ore.Sporadic Equiv

local notation "GL14" => GL (Fin 14) (ZMod 3)

/-- The `R3`-stable set of 702 vectors, as a sub-`R3`-set of the row vectors. -/
@[expose] def Ssub : SubMulAction R3 RowVec where
  carrier := Sset
  smul_mem' c _ hs := (stable_R3 c.1 c.2 _ hs).1

@[expose] noncomputable def eS : Fin 702 ≃ Ssub :=
  Equiv.ofBijective (fun i => ⟨vv i, i, rfl⟩) ⟨fun i j h => vv_injective (congrArg Subtype.val h),
    by rintro ⟨_, i, rfl⟩; exact ⟨i, rfl⟩⟩

@[expose] noncomputable def ρ : R3 →* Perm (Fin 702) where
  toFun g := eS.permCongr.symm (MulAction.toPerm g)
  map_one' := by
    ext i
    simp [Equiv.permCongr_symm_apply]
  map_mul' g h := by
    ext i
    simp [Equiv.permCongr_symm_apply, mul_smul]

theorem ρ_spec (g : R3) (i : Fin 702) : eS (ρ g i) = g • eS i := by
  simp [ρ, Equiv.permCongr_symm_apply]

theorem ρ_eq (g : R3) (i j : Fin 702) (h : (g : GL14) • vv i = vv j) : ρ g i = j := by
  apply eS.injective
  rw [ρ_spec]
  exact Subtype.ext h

/-! ### Generators -/

theorem gX0_mem : gX 0 ∈ R3 := gX_mem 0
theorem gX1_mem : gX 1 ∈ R3 := gX_mem 1
theorem gY0_mem : gY 0 ∈ R3 := gY_mem 0
theorem gY1_mem : gY 1 ∈ R3 := gY_mem 1

/-- The four generators as elements of `R3`. -/
@[expose] noncomputable def gen4 : Fin 4 → R3 := ![⟨gX 0, gX_mem 0⟩, ⟨gX 1, gX_mem 1⟩, ⟨gY 0, gY_mem 0⟩, ⟨gY 1, gY_mem 1⟩]

theorem coe_gen4 (k : Fin 4) : ((gen4 k : R3) : GL14) = ![gX 0, gX 1, gY 0, gY 1] k := by
  fin_cases k <;> rfl

theorem gen4_coe_mat (k : Fin 4) :
    (((gen4 k : R3) : GL14) : Matrix (Fin 14) (Fin 14) (ZMod 3)) = dec14 (gensL.getD k []) := by
  fin_cases k
  · exact coe_gX0
  · exact coe_gX1
  · exact coe_gY0
  · exact coe_gY1

theorem gen4_pow_three (k : Fin 4) : ((gen4 k : R3) : GL14) ^ 3 = 1 := by
  obtain ⟨h0, h1, h2, h3⟩ := gens_pow_three
  fin_cases k
  exacts [h0, h1, h2, h3]

theorem gen4_pow_three' (k : Fin 4) : gen4 k ^ 3 = 1 := by
  apply Subtype.ext
  rw [Subgroup.coe_pow, gen4_pow_three]; rfl

theorem lp_getElem {n : ℕ} (σ : Perm (Fin n)) (m : ℕ) (hm : m < n) (h' : m < (Sporadic.lp σ).length) :
    (Sporadic.lp σ)[m]'h' = (σ ⟨m, hm⟩).val := by
  simp only [Sporadic.lp, List.getElem_map, List.getElem_finRange]; rfl

theorem lp_ρ_gen (k : Fin 4) : Sporadic.lp (ρ (gen4 k)) = IMG.getD k [] := by
  have hl := (IMG_len.2 k k.2)
  apply List.ext_getElem
  · rw [hl]; simp [Sporadic.lp]
  · intro m h1 h2
    have hm : m < 702 := by rw [hl] at h2; exact h2
    obtain ⟨j, hj, hjv⟩ := smul_vv_gen k k.2 (gen4_coe_mat k) (gen4_pow_three k) ⟨m, hm⟩
    have h3 := ρ_eq (gen4 k) ⟨m, hm⟩ j hj
    rw [lp_getElem _ m hm h1, h3, hjv]
    exact List.getD_eq_getElem _ _ h2

theorem CG_eq : ∀ k < 4, CG.getD k 0 = codeL 702 (IMG.getD k []) := by decide +kernel

theorem cd_ρ_gen (k : Fin 4) : cd (ρ (gen4 k)) = CG.getD k 0 := by
  unfold cd
  rw [lp_ρ_gen, CG_eq k k.2]

theorem ρ_inv_gen (k : Fin 4) : (ρ (gen4 k))⁻¹ = ρ (gen4 k) * ρ (gen4 k) := by
  have h : ρ (gen4 k) ^ 3 = 1 := by rw [← map_pow, gen4_pow_three', map_one]
  exact inv_eq_of_mul_eq_one_right (by rw [← pow_three]; exact h)

end CFSG.LeanEval.Ore.G2S
