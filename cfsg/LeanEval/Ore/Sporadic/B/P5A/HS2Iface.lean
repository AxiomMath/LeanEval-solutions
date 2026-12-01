module

public import LeanEval.Ore.Sporadic.B.P5A.HS2Inst2
public import LeanEval.Ore.Sporadic.B.P5A.Glue
public import LeanEval.Ore.Sporadic.B.P5A.HS2Cover

/-!
# `HS2Cover` in `B` from a class cover of the outer coset of `hs100R`

`HS2Cert repR` is the interface cb375a49 delivers (class representatives of `hs100R \ hs100P`
of orders `2,2,4,4,4,8,8,14`, covering the outer elements of order prime to 15).
-/

@[expose] public section

namespace CFSG.LeanEval.Ore.P5A

open CFSG.RankThree.Native CFSG.Blueprint CFSG.HardMathSupport.Timmesfeld.SporadicBalance

/-- The outer-coset class cover of `hs100R`. -/
def HS2Cert (repR : Fin 8 → hs100R) : Prop :=
  (∀ k, (repR k : Equiv.Perm (Fin 100)) ∉ hs100P) ∧
  (∀ k, orderOf (repR k) = ![2, 2, 4, 4, 4, 8, 8, 14] k) ∧
  ∀ r : hs100R, (r : Equiv.Perm (Fin 100)) ∉ hs100P → ¬ 3 ∣ orderOf r → ¬ 5 ∣ orderOf r →
    ∃ (k : Fin 8) (c : hs100R) (n : ℕ), c * r * c⁻¹ = repR k ^ n

theorem exists_HS2Cover (repR : Fin 8 → hs100R) (h : HS2Cert repR) :
    ∃ reps : Fin 8 → NativeSporadic.B, HS2Cover reps := by
  haveI : Finite NativeSporadic.B :=
    Nat.finite_of_card_ne_zero (by rw [CFSG.RankThree.OddKernel.card_B_eq]; norm_num)
  obtain ⟨eE, Φ', hs, hk, hc⟩ := P5A_surj_hs100R
  obtain ⟨-, -, -, -, hcent, -, hnormal, -, -, hidx, -⟩ :=
    CTUC_HS_McL_full_automorphism_permutation_models.1
  obtain ⟨reps, h1, h2, h3⟩ := hs2cover_of_cert (S := Equiv.Perm (Fin 100)) sFiveA EFiveA
    orderOf_sFiveA EFiveA_le hs100R hs100P hs100P_le_R hidx hnormal hcent (eE.trans hs100Equiv)
    Φ' hs hk hc (repR) h.1 h.2.1 h.2.2
  exact ⟨reps, fun i => h1 i, h2, h3⟩

/-- The certificate transfers along conjugacy of the representatives. -/
theorem HS2Cert.of_conj (rW x : Fin 8 → hs100R) (h : HS2Cert rW)
    (hconj : ∀ k, ∃ d : hs100R, d * x k * d⁻¹ = rW k) : HS2Cert x := by
  obtain ⟨-, -, -, -, -, -, hnormal, -⟩ := CTUC_HS_McL_full_automorphism_permutation_models.1
  have hP : ∀ (d r : hs100R), (d * r * d⁻¹ : hs100R).1 ∈ hs100P ↔ r.1 ∈ hs100P := by
    intro d r
    have key : ∀ (d r : hs100R), r.1 ∈ hs100P → (d * r * d⁻¹ : hs100R).1 ∈ hs100P := by
      intro d r hr
      have hr' : r ∈ hs100P.subgroupOf hs100R := Subgroup.mem_subgroupOf.mpr hr
      exact Subgroup.mem_subgroupOf.mp (hnormal.conj_mem r hr' d)
    refine ⟨fun hh => ?_, key d r⟩
    have := key d⁻¹ _ hh
    have e : d⁻¹ * (d * r * d⁻¹) * d⁻¹⁻¹ = r := by group
    rw [e] at this
    exact this
  refine ⟨fun k hk => ?_, fun k => ?_, ?_⟩
  · obtain ⟨d, hd⟩ := hconj k
    apply h.1 k
    rw [← hd]; exact (hP d (x k)).mpr hk
  · obtain ⟨d, hd⟩ := hconj k
    have := MulEquiv.orderOf_eq (MulAut.conj d) (x k)
    simp only [MulAut.conj_apply] at this
    rw [← this, hd]; exact h.2.1 k
  · intro r hr h3 h5
    obtain ⟨k, c, n, hc⟩ := h.2.2 r hr h3 h5
    obtain ⟨d, hd⟩ := hconj k
    refine ⟨k, d⁻¹ * c, n, ?_⟩
    have : rW k ^ n = d * x k ^ n * d⁻¹ := by
      rw [← hd, conj_pow]
    calc d⁻¹ * c * r * (d⁻¹ * c)⁻¹ = d⁻¹ * (c * r * c⁻¹) * d := by group
      _ = x k ^ n := by rw [hc, this]; group

end CFSG.LeanEval.Ore.P5A
