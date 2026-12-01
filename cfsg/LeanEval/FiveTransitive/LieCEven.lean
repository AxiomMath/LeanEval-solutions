module

public import LeanEval.FiveTransitive.LieDXPlusMain
public import LeanEval.FiveTransitive.LieBCSp

public section

/-! `Ω⁺(2n, q) ≤ Sp(2n, q)` for `q` even, and the orbit/index bounds for `PSp(2n, 2^f)`. -/

namespace CFSG.Applications.LeanEval.FiveTransitive.DX

open CFSG.Open MulAction QuadraticMap Matrix CFSG.LieType.Universal.Spin
  CFSG.Applications.LeanEval.FiveTransitive.Siegel

variable {K : Type} [Field K] {n : ℕ}

/-- The standard symplectic Gram matrix. -/
abbrev Jsp (n : ℕ) (K : Type) [Field K] : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K :=
  Matrix.fromBlocks 0 1 (-1) 0

theorem dot_Jsp (h2 : (2 : K) = 0) (v w : Fin n ⊕ Fin n → K) :
    v ⬝ᵥ (Jsp n K *ᵥ w) = polar (quadPlus n K) v w := by
  rw [polar_quadPlus]
  simp only [dotProduct, Fintype.sum_sum_type, Matrix.mulVec, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
  simp [Matrix.one_apply, Pi.single_apply, Finset.sum_add_distrib]
  have hneg : ∀ x : K, -x = x := fun x => by linear_combination (-x) * h2
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hneg]; ring


theorem gram_of_bil (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)
    (key : ∀ v w : Fin n ⊕ Fin n → K, (M *ᵥ v) ⬝ᵥ (Jsp n K *ᵥ (M *ᵥ w)) = v ⬝ᵥ (Jsp n K *ᵥ w)) :
    Mᵀ * Jsp n K * M = Jsp n K := by
  have key' : ∀ v w : Fin n ⊕ Fin n → K,
      v ⬝ᵥ ((Mᵀ * Jsp n K * M) *ᵥ w) = v ⬝ᵥ (Jsp n K *ᵥ w) := by
    intro v w
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
    exact key v w
  ext i j
  have := key' (Pi.single i 1) (Pi.single j 1)
  simpa [Matrix.mulVec_single_one] using this

theorem gram_of_iso (h2 : (2 : K) = 0) {A : GL (Fin n ⊕ Fin n) K} (hA : A ∈ isoSub (quadPlus n K)) :
    (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)ᵀ * Jsp n K * (A : Matrix _ _ K) = Jsp n K := by
  refine gram_of_bil _ ?_
  intro v w
  let Q' := quadPlus n K
  rw [dot_Jsp h2, dot_Jsp h2]
  show Q' (A *ᵥ v + A *ᵥ w) - Q' (A *ᵥ v) - Q' (A *ᵥ w) = Q' (v + w) - Q' v - Q' w
  rw [← Matrix.mulVec_add, hA, hA, hA]

theorem omega_le_sp (h2 : (2 : K) = 0) :
    StatedOmega (ι := Fin n ⊕ Fin n) (K := K) (StatedQuadPlus n K) ≤ StatedSp n K := by
  intro A hA
  have hcoe : ⇑(quadPlus n K) = StatedQuadPlus n K := coe_quadPlus n K
  rw [← hcoe, statedOmega_eq] at hA
  exact Subgroup.subset_closure (gram_of_iso h2 (omega_le_iso (quadPlus n K) hA))

/-- **Even-`q` orbit bound for `PSp(2n, q)`, `n ≥ 4`.** -/
theorem psp_even_orbit {G : Type} [Group G] {n f : ℕ}
    (hmodel : StatedClassicalModel G .PSp n 2 f) (hn : 4 ≤ n)
    {ΩA : Type} [MulAction G ΩA] [FaithfulSMul G ΩA] [Finite ΩA] :
    ∃ y : ΩA, 2 * (2 ^ f) ^ (2 * n - 3) ≤ (orbit G y).ncard := by
  classical
  obtain ⟨hadm, K, _, hfin, hK, ⟨e⟩⟩ := hmodel
  have hf : 1 ≤ f := hadm.2.1
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  letI : Fintype K := Fintype.ofFinite K
  have hKc : Fintype.card K = 2 ^ f := by rw [← Nat.card_eq_fintype_card]; exact hK
  have hchar := ringChar_two_of_card hKc
  haveI hc2 : CharP K 2 := hchar ▸ (ringChar.charP K)
  have h2K : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
  let ρΩ : StatedOmega (ι := Fin (k + 2) ⊕ Fin (k + 2)) (K := K) (StatedQuadPlus (k + 2) K) →* G :=
    e.symm.toMonoidHom.comp ((QuotientGroup.mk' ((StatedScalars (Fin (k + 2) ⊕ Fin (k + 2)) K).subgroupOf
      (StatedSp (k + 2) K))).comp (Subgroup.inclusion (omega_le_sp h2K)))
  refine pOmegaPlus_orbit_gen hK hf (by omega) ρΩ ?_
  rw [injective_iff_map_eq_one]
  intro c hc
  have h1 : QuotientGroup.mk' ((StatedScalars (Fin (k + 2) ⊕ Fin (k + 2)) K).subgroupOf
      (StatedSp (k + 2) K)) (Subgroup.inclusion (omega_le_sp h2K) c) = 1 := by
    have := congrArg e hc
    simpa [ρΩ] using this
  have h2' := (QuotientGroup.eq_one_iff _).mp h1
  have h3 := Subgroup.mem_subgroupOf.mp h2'
  exact Subtype.ext (omegaPlus_scalar_eq_one_even (k + 2) (by omega) h2K c.2 h3)


/-- Faithful action on cosets of a proper subgroup of a simple group. -/
theorem faithful_cosets {G : Type} [Group G] (hsimple : IsSimpleGroup G) (H : Subgroup G) (hH : H ≠ ⊤) :
    FaithfulSMul G (G ⧸ H) := by
  classical
  have hcore : H.normalCore = ⊥ := by
    rcases hsimple.eq_bot_or_eq_top_of_normal H.normalCore with h | h
    · exact h
    · exact absurd (top_le_iff.mp (h ▸ H.normalCore_le)) hH
  exact ⟨fun {a b} h => by
    have hc : a⁻¹ * b = 1 := by
      have : a⁻¹ * b ∈ H.normalCore := by
        rw [Subgroup.normalCore_eq_ker, MonoidHom.mem_ker]
        ext y
        show (a⁻¹ * b) • y = y
        rw [mul_smul, inv_smul_eq_iff]
        exact (h y).symm
      rw [hcore, Subgroup.mem_bot] at this
      exact this
    exact inv_mul_eq_one.mp hc⟩

/-- `PSp(2n, 2^f)`, `n ≥ 4`: index bound. -/
theorem psp_index_lower_even_ge4 {G : Type} [Group G] [Finite G] {n f : ℕ}
    (hmodel : StatedClassicalModel G .PSp n 2 f) (hn : 4 ≤ n) (H : Subgroup G) (hH : H ≠ ⊤) :
    (2 ^ f) ^ n + 3 ≤ H.index := by
  classical
  have hsimple : IsSimpleGroup G := CFSG.Open.StatedAPI.isSimpleGroup_of_statedClassicalModel hmodel
  haveI := faithful_cosets hsimple H hH
  obtain ⟨y, hy⟩ := psp_even_orbit hmodel hn (ΩA := G ⧸ H)
  have hle : (orbit G y).ncard ≤ H.index :=
    calc (orbit G y).ncard ≤ (Set.univ : Set (G ⧸ H)).ncard :=
          Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
      _ = H.index := by rw [Set.ncard_univ]; rfl
  have hf : 1 ≤ f := hmodel.1.2.1
  have hq : 2 ≤ 2 ^ f := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ f := Nat.pow_le_pow_right (by omega) hf
  obtain ⟨t, ht⟩ : ∃ t, n = t + 4 := ⟨n - 4, by omega⟩
  have h1 : (2 ^ f) ^ (2 * n - 3) = (2 ^ f) ^ n * (2 ^ f) ^ (n - 3) := by
    rw [← pow_add]; congr 1; omega
  have h3 : 1 ≤ (2 ^ f) ^ (n - 3) := Nat.one_le_pow _ _ (by omega)
  have h4 : 2 ≤ (2 ^ f) ^ (n - 3) := by
    calc 2 ≤ 2 ^ f := hq
      _ = (2 ^ f) ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have h5 : 2 ≤ (2 ^ f) ^ n := by
    calc 2 ≤ 2 ^ f := hq
      _ = (2 ^ f) ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  rw [h1] at hy
  nlinarith

end CFSG.Applications.LeanEval.FiveTransitive.DX
