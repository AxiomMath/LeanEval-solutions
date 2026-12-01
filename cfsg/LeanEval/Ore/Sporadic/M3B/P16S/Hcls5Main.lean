module

public import LeanEval.Ore.Sporadic.M3B.P16S.Hcls5Syl
public import LeanEval.Ore.Sporadic.M3B.P16S.Hcls5T
public import LeanEval.Ore.Sporadic.M3B.P16S.Hcls5C
public import LeanEval.Ore.Sporadic.M3B.P16S.Hcls5H3

/-!
# M-3B P16: `hcls5` (order-5 classes of `R = ρ(H0)`), `3 ∣ |C_R(aR)|` and `600 ≤ |C_R(aR)|`

`R = rhoH0.range`, `aR` any element of `GL₁₂(𝔽₃)` with matrix `aMat`.
-/

public section

namespace CFSG.LeanEval.Ore.M3B

open CFSG.LeanEval.Ore.M3B.H5

theorem H5_cent_conj_card (K z : Γ) (hK : K ∈ rhoH0.range) :
    Nat.card ↥(rhoH0.range ⊓ Subgroup.centralizer ({K * z * K⁻¹} : Set Γ)) =
      Nat.card ↥(rhoH0.range ⊓ Subgroup.centralizer ({z} : Set Γ)) := by
  refine Nat.card_congr
    { toFun := fun u => ⟨K⁻¹ * u * K, ?_⟩
      invFun := fun u => ⟨K * u * K⁻¹, ?_⟩
      left_inv := fun u => Subtype.ext (by simp only; group)
      right_inv := fun u => Subtype.ext (by simp only; group) }
  · obtain ⟨hu1, hu2⟩ := u.2
    have hu := Subgroup.mem_centralizer_singleton_iff.1 hu2
    refine ⟨Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hK) hu1) hK,
      Subgroup.mem_centralizer_singleton_iff.2 ?_⟩
    calc K⁻¹ * u * K * z = K⁻¹ * (u * (K * z * K⁻¹)) * K := by group
      _ = K⁻¹ * (K * z * K⁻¹ * u) * K := by rw [hu]
      _ = z * (K⁻¹ * u * K) := by group
  · obtain ⟨hu1, hu2⟩ := u.2
    have hu := Subgroup.mem_centralizer_singleton_iff.1 hu2
    refine ⟨Subgroup.mul_mem _ (Subgroup.mul_mem _ hK hu1) (Subgroup.inv_mem _ hK),
      Subgroup.mem_centralizer_singleton_iff.2 ?_⟩
    calc K * u * K⁻¹ * (K * z * K⁻¹) = K * (u * z) * K⁻¹ := by group
      _ = K * (z * u) * K⁻¹ := by rw [hu]
      _ = K * z * K⁻¹ * (K * u * K⁻¹) := by group

theorem H5_aR_eq {aR : GL (Fin 12) (ZMod 3)} (haR : (aR : Matrix (Fin 12) (Fin 12) (ZMod 3)) = aMat) :
    aR = S1 := Units.ext (by rw [haR, cS1, MS1_eq_aMat])

/-- (H1) every element of order 5 of `R` is `R`-conjugate to a power of `aR`, or has a centraliser
of order divisible by 16 in `R`. -/
theorem hcls5 (aR : GL (Fin 12) (ZMod 3))
    (haR : (aR : Matrix (Fin 12) (Fin 12) (ZMod 3)) = aMat) :
    ∀ z ∈ rhoH0.range, orderOf z = 5 →
      (∃ h ∈ rhoH0.range, ∃ k : ℤ, ¬ (5 : ℤ) ∣ k ∧ h * z * h⁻¹ = aR ^ k) ∨
        16 ∣ Nat.card ↥(rhoH0.range ⊓ Subgroup.centralizer ({z} : Set (GL (Fin 12) (ZMod 3)))) := by
  intro z hz hord
  rcases cover5 hz hord with ⟨K, hK, hKz⟩ | ⟨K, hK, hKz⟩
  · left
    refine ⟨K, hK, 1, by norm_num, ?_⟩
    rw [hKz, zpow_one, H5_aR_eq haR]
  · right
    rw [← H5_cent_conj_card K z hK, hKz]
    exact sixteen_dvd

/-- (H2) `3 ∣ |C_R(aR)|`. -/
theorem H3_aR (aR : GL (Fin 12) (ZMod 3))
    (haR : (aR : Matrix (Fin 12) (Fin 12) (ZMod 3)) = aMat) :
    3 ∣ Nat.card ↥(rhoH0.range ⊓ Subgroup.centralizer ({aR} : Set (GL (Fin 12) (ZMod 3)))) := by
  rw [H5_aR_eq haR]
  exact H3_S1

/-- (H600) `600 ≤ |C_R(aR)|`. -/
theorem H600_aR (aR : GL (Fin 12) (ZMod 3))
    (haR : (aR : Matrix (Fin 12) (Fin 12) (ZMod 3)) = aMat) :
    600 ≤ Nat.card ↥(rhoH0.range ⊓ Subgroup.centralizer ({aR} : Set (GL (Fin 12) (ZMod 3)))) := by
  rw [H5_aR_eq haR]
  exact H600_S1

end CFSG.LeanEval.Ore.M3B

end
