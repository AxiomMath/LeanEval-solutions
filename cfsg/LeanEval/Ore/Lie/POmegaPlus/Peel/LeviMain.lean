module

public import LeanEval.Ore.Lie.POmegaPlus.Peel.LeviOdd

/-!
# `levi_omega` for target rank `≥ 3`
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix CFSG.ClassicalGroups.Orthogonal CFSG.LieType.Universal.Spin

variable {K : Type} [Field K]

theorem eichler_eq_eP (n : ℕ) (e w : Fin (n + 1) ⊕ Fin (n + 1) → K)
    (he : StatedQuadPlus (n + 1) K e = 0) (hw : Bp (n + 1) e w = 0)
    (x : Fin (n + 1) ⊕ Fin (n + 1) → K) :
    eichler (quadPlus (n + 1) K) e w x = eP n e w x := by
  rw [eichler_apply (by rw [quadPlus_apply']; exact he) (by rw [polar_quadPlus_eq_Bp]; exact hw)]
  simp only [polar_quadPlus_eq_Bp, quadPlus_apply', eP]

theorem lin_decomp (n : ℕ) (M : GL (Fin (n + 1) ⊕ Fin (n + 1)) K)
    (hM : M ∈ isoGrp (StatedQuadPlus (n + 1) K))
    (hp : (M : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) (.inr 0) (.inr 0) = 1)
    (g' : GL (Fin n ⊕ Fin n) K)
    (hg' : (g' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) =
      schurP n (M : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K)) :
    ∃ y w : Fin n ⊕ Fin n → K, toLinEquiv (Fin (n + 1) ⊕ Fin (n + 1)) K M =
      eichler (quadPlus (n + 1) K) (e0P n) (extV n y) *
        (eichler (quadPlus (n + 1) K) (f0P n) (extV n w) *
          toLinEquiv (Fin (n + 1) ⊕ Fin (n + 1)) K (embGLP n g')) := by
  obtain ⟨y, w, hyw⟩ := levi_dec_vec n _ ((mem_isoGrp_iff _ _).1 hM) hp g' hg'
  refine ⟨y, w, LinearEquiv.ext fun x => ?_⟩
  have hQe : StatedQuadPlus (n + 1) K (e0P n) = 0 := by
    rw [Q_split_P, e0P_f, mul_zero, zero_add, epV_e0P]
    simp [StatedQuadPlus, CFSG.MatrixModel.plusQuadCore]
  have hQf : StatedQuadPlus (n + 1) K (f0P n) = 0 := by
    rw [Q_split_P, f0P_e, zero_mul, zero_add, epV_f0P]
    simp [StatedQuadPlus, CFSG.MatrixModel.plusQuadCore]
  have h1 : Bp (n + 1) (e0P n) (extV n y) = 0 := by
    rw [Bp_extV_right, epV_e0P, Bp_zero_left]
  have h2 : Bp (n + 1) (f0P n) (extV n w) = 0 := by
    rw [Bp_extV_right, epV_f0P, Bp_zero_left]
  rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, eichler_eq_eP n _ _ hQe h1,
    eichler_eq_eP n _ _ hQf h2, toLinEquiv_apply, toLinEquiv_apply, hyw x]


theorem levi_omega_of_key (n : ℕ) (hN : 3 ≤ n + 1) [Finite K]
    (key : ∀ h : OGP n K, psiP n h ∈ commutator (OGP (n + 1) K) → h ∈ commutator (OGP n K))
    (M : GL (Fin (n + 1) ⊕ Fin (n + 1)) K) (hM : M ∈ StatedOmega (StatedQuadPlus (n + 1) K))
    (hp : (M : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) (.inr 0) (.inr 0) = 1)
    (g' : GL (Fin n ⊕ Fin n) K)
    (hg' : (g' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) =
      schurP n (M : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K)) :
    g' ∈ StatedOmega (StatedQuadPlus n K) := by
  have hMiso := statedOmega_le_isoGrp _ hM
  obtain ⟨g'', hg''iso, hmat⟩ := schur_exists n hMiso hp
  have hgg : g' = g'' := Units.ext (hg'.trans hmat.symm)
  subst hgg
  obtain ⟨y, w, hdec⟩ := lin_decomp n M hMiso hp g' hg'
  have hE := commutator_orthogonalGroup_quadPlus (K := K) (n := n + 1) hN
  have hMmem : toLinEquiv (Fin (n + 1) ⊕ Fin (n + 1)) K M ∈ elementaryGroup (quadPlus (n + 1) K) := by
    rw [← hE]
    have := hM
    rw [statedOmega_eq_comap (coe_quadPlus (n + 1) K), Subgroup.mem_comap] at this
    exact this
  have hemb : toLinEquiv (Fin (n + 1) ⊕ Fin (n + 1)) K (embGLP n g') ∈
      elementaryGroup (quadPlus (n + 1) K) := by
    have e1 := eichler_mem_elementaryGroup (quadPlus (n + 1) K) (e0P n) (extV n y)
    have e2 := eichler_mem_elementaryGroup (quadPlus (n + 1) K) (f0P n) (extV n w)
    have : toLinEquiv (Fin (n + 1) ⊕ Fin (n + 1)) K (embGLP n g') =
        (eichler (quadPlus (n + 1) K) (f0P n) (extV n w))⁻¹ *
          ((eichler (quadPlus (n + 1) K) (e0P n) (extV n y))⁻¹ *
            toLinEquiv (Fin (n + 1) ⊕ Fin (n + 1)) K M) := by
      rw [hdec]; group
    rw [this]
    exact mul_mem (inv_mem e2) (mul_mem (inv_mem e1) hMmem)
  set o := ogEquivP n ⟨g', hg''iso⟩ with ho
  have hpsi : psiP n o ∈ commutator (OGP (n + 1) K) := by
    rw [comm_mem_iff (quadPlus (n + 1) K) _ hE, psiP_coe]
    simpa [ho] using hemb
  have hoC := key o hpsi
  rw [comm_mem_iff (quadPlus n K) _ rfl, ogEquivP_coe] at hoC
  rw [statedOmega_eq_comap (coe_quadPlus n K), Subgroup.mem_comap]
  exact hoC


/-- The index/spinor input for target rank `≥ 3`, in every characteristic. -/
theorem levi_key_ge3 [Finite K] {n : ℕ} (hn : 3 ≤ n) (h : OGP n K)
    (hh : psiP n h ∈ commutator (OGP (n + 1) K)) : h ∈ commutator (OGP n K) := by
  by_cases h2 : (2 : K) = 0
  · haveI : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).2 (by exact_mod_cast h2)
    exact even_key hn h hh
  · haveI : Invertible (2 : K) := invertibleOfNonzero h2
    exact odd_key hn h hh

end CFSG.LeanEval.Ore
