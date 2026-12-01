module

public import LeanEval.Ore.Lie.PSU.Small2.Q3.Fam3Certs
public import LeanEval.Ore.Lie.PSU.Small2.Q3.Fam3Gen
public import LeanEval.Ore.Lie.PSU.Small2.Q3.PL
public import LeanEval.Ore.Lie.PSU.Small2.Q3.Vals

/-!
`q = 3` families: transport of the kernel-checked list facts to `K[X]`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Small2.Q3

open Polynomial CFSG.LeanEval.Ore.SUn.Small2

variable {K : Type*} [Field K] [CharP K 3] (θ : K) (hθ : θ ^ 2 = θ + 1)

theorem goodL_facts {l : PL} (h : GoodL l) :
    (toPoly θ hθ l).Monic ∧ (toPoly θ hθ l).natDegree = l.length - 1 ∧
      (toPoly θ hθ l).coeff 0 ≠ 0 := by
  obtain ⟨hne, hlast, hhead⟩ := h
  have hlast' : l.getLast? ≠ some 0 := by rw [hlast]; decide
  have hdeg := natDegree_toPoly θ hθ hne hlast'
  refine ⟨?_, hdeg, ?_⟩
  · unfold Monic leadingCoeff
    rw [hdeg, coeff_toPoly]
    have hlen : 0 < l.length := List.length_pos_iff.2 hne
    have : l.getD (l.length - 1) 0 = 1 := by
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getLast?_eq_getElem?] at hlast
      rw [hlast]; rfl
    rw [this, map_one]
  · rw [coeff_toPoly]
    intro h0
    apply hhead
    have h1 := (F9.ev_injective θ hθ) (h0.trans (map_zero _).symm)
    have h2 : l.getD 0 0 = l.headD 0 := by cases l <;> simp
    rw [← h2]; exact h1

theorem cp_L1_L2 : IsCoprime (toPoly θ hθ pL1) (toPoly θ hθ pL2) :=
  coprime_of_pbez θ hθ bz_L1_L2

theorem cp_L1_L1i : IsCoprime (toPoly θ hθ pL1) (toPoly θ hθ pL1i) :=
  coprime_of_pbez θ hθ bz_L1_L1i

theorem cp_L1_L2i : IsCoprime (toPoly θ hθ pL1) (toPoly θ hθ pL2i) :=
  coprime_of_pbez θ hθ bz_L1_L2i

theorem cp_L1_Phii : IsCoprime (toPoly θ hθ pL1) (toPoly θ hθ pPhii) :=
  coprime_of_pbez θ hθ bz_L1_Phii

theorem cp_L1_Psii : IsCoprime (toPoly θ hθ pL1) (toPoly θ hθ pPsii) :=
  coprime_of_pbez θ hθ bz_L1_Psii

theorem cp_L2_L1i : IsCoprime (toPoly θ hθ pL2) (toPoly θ hθ pL1i) :=
  coprime_of_pbez θ hθ bz_L2_L1i

theorem cp_L2_L2i : IsCoprime (toPoly θ hθ pL2) (toPoly θ hθ pL2i) :=
  coprime_of_pbez θ hθ bz_L2_L2i

theorem cp_L2_Phii : IsCoprime (toPoly θ hθ pL2) (toPoly θ hθ pPhii) :=
  coprime_of_pbez θ hθ bz_L2_Phii

theorem cp_L2_Psii : IsCoprime (toPoly θ hθ pL2) (toPoly θ hθ pPsii) :=
  coprime_of_pbez θ hθ bz_L2_Psii

theorem cp_Phi_L1i : IsCoprime (toPoly θ hθ pPhi) (toPoly θ hθ pL1i) :=
  coprime_of_pbez θ hθ bz_Phi_L1i

theorem cp_Phi_L2i : IsCoprime (toPoly θ hθ pPhi) (toPoly θ hθ pL2i) :=
  coprime_of_pbez θ hθ bz_Phi_L2i

theorem cp_Phi_Phii : IsCoprime (toPoly θ hθ pPhi) (toPoly θ hθ pPhii) :=
  coprime_of_pbez θ hθ bz_Phi_Phii

theorem cp_Phi_Psii : IsCoprime (toPoly θ hθ pPhi) (toPoly θ hθ pPsii) :=
  coprime_of_pbez θ hθ bz_Phi_Psii

theorem cp_Psi_L1i : IsCoprime (toPoly θ hθ pPsi) (toPoly θ hθ pL1i) :=
  coprime_of_pbez θ hθ bz_Psi_L1i

theorem cp_Psi_L2i : IsCoprime (toPoly θ hθ pPsi) (toPoly θ hθ pL2i) :=
  coprime_of_pbez θ hθ bz_Psi_L2i

theorem cp_Psi_Phii : IsCoprime (toPoly θ hθ pPsi) (toPoly θ hθ pPhii) :=
  coprime_of_pbez θ hθ bz_Psi_Phii

theorem cp_Psi_Psii : IsCoprime (toPoly θ hθ pPsi) (toPoly θ hθ pPsii) :=
  coprime_of_pbez θ hθ bz_Psi_Psii

theorem cp_L1_Phi : IsCoprime (toPoly θ hθ pL1) (toPoly θ hθ pPhi) :=
  coprime_of_pbez θ hθ bz_L1_Phi

theorem cp_L1r_Phir : IsCoprime (toPoly θ hθ pL1r) (toPoly θ hθ pPhir) :=
  coprime_of_pbez θ hθ bz_L1r_Phir

theorem cp_L1_Psi : IsCoprime (toPoly θ hθ pL1) (toPoly θ hθ pPsi) :=
  coprime_of_pbez θ hθ bz_L1_Psi

theorem cp_L1r_Psir : IsCoprime (toPoly θ hθ pL1r) (toPoly θ hθ pPsir) :=
  coprime_of_pbez θ hθ bz_L1r_Psir

theorem cp_L2_Phi : IsCoprime (toPoly θ hθ pL2) (toPoly θ hθ pPhi) :=
  coprime_of_pbez θ hθ bz_L2_Phi

theorem cp_L2r_Phir : IsCoprime (toPoly θ hθ pL2r) (toPoly θ hθ pPhir) :=
  coprime_of_pbez θ hθ bz_L2r_Phir

theorem cp_L2_Psi : IsCoprime (toPoly θ hθ pL2) (toPoly θ hθ pPsi) :=
  coprime_of_pbez θ hθ bz_L2_Psi

theorem cp_L2r_Psir : IsCoprime (toPoly θ hθ pL2r) (toPoly θ hθ pPsir) :=
  coprime_of_pbez θ hθ bz_L2r_Psir

theorem cp_L2_L2ri : IsCoprime (toPoly θ hθ pL2) (toPoly θ hθ pL2ri) :=
  coprime_of_pbez θ hθ bz_L2_L2ri

theorem cp_L2_Phiri : IsCoprime (toPoly θ hθ pL2) (toPoly θ hθ pPhiri) :=
  coprime_of_pbez θ hθ bz_L2_Phiri

theorem cp_L2_Psiri : IsCoprime (toPoly θ hθ pL2) (toPoly θ hθ pPsiri) :=
  coprime_of_pbez θ hθ bz_L2_Psiri

theorem cp_L2r_L2i : IsCoprime (toPoly θ hθ pL2r) (toPoly θ hθ pL2i) :=
  coprime_of_pbez θ hθ bz_L2r_L2i

theorem cp_L2r_L2ri : IsCoprime (toPoly θ hθ pL2r) (toPoly θ hθ pL2ri) :=
  coprime_of_pbez θ hθ bz_L2r_L2ri

theorem cp_L2r_Phiri : IsCoprime (toPoly θ hθ pL2r) (toPoly θ hθ pPhiri) :=
  coprime_of_pbez θ hθ bz_L2r_Phiri

theorem cp_L2r_Psiri : IsCoprime (toPoly θ hθ pL2r) (toPoly θ hθ pPsiri) :=
  coprime_of_pbez θ hθ bz_L2r_Psiri

theorem cp_Phir_L2i : IsCoprime (toPoly θ hθ pPhir) (toPoly θ hθ pL2i) :=
  coprime_of_pbez θ hθ bz_Phir_L2i

theorem cp_Phir_L2ri : IsCoprime (toPoly θ hθ pPhir) (toPoly θ hθ pL2ri) :=
  coprime_of_pbez θ hθ bz_Phir_L2ri

theorem cp_Phir_Phiri : IsCoprime (toPoly θ hθ pPhir) (toPoly θ hθ pPhiri) :=
  coprime_of_pbez θ hθ bz_Phir_Phiri

theorem cp_Phir_Psiri : IsCoprime (toPoly θ hθ pPhir) (toPoly θ hθ pPsiri) :=
  coprime_of_pbez θ hθ bz_Phir_Psiri

theorem cp_Psir_L2i : IsCoprime (toPoly θ hθ pPsir) (toPoly θ hθ pL2i) :=
  coprime_of_pbez θ hθ bz_Psir_L2i

theorem cp_Psir_L2ri : IsCoprime (toPoly θ hθ pPsir) (toPoly θ hθ pL2ri) :=
  coprime_of_pbez θ hθ bz_Psir_L2ri

theorem cp_Psir_Phiri : IsCoprime (toPoly θ hθ pPsir) (toPoly θ hθ pPhiri) :=
  coprime_of_pbez θ hθ bz_Psir_Phiri

theorem cp_Psir_Psiri : IsCoprime (toPoly θ hθ pPsir) (toPoly θ hθ pPsiri) :=
  coprime_of_pbez θ hθ bz_Psir_Psiri

theorem cp_L2_Phir : IsCoprime (toPoly θ hθ pL2) (toPoly θ hθ pPhir) :=
  coprime_of_pbez θ hθ bz_L2_Phir

theorem cp_L2_Psir : IsCoprime (toPoly θ hθ pL2) (toPoly θ hθ pPsir) :=
  coprime_of_pbez θ hθ bz_L2_Psir


theorem im_T {σ : K →+* K} (hσq : ∀ x, σ x = x ^ 3) {l il : PL} {k : F9}
    (hok : FrevOK (pfrob l) k) (he : peq (prev (pfrob l) k) il) :
    frev ((toPoly θ hθ l).map σ) = toPoly θ hθ il := by
  rw [toPoly_map θ hθ hσq, frev_toPoly θ hθ hok]
  exact toPoly_peq θ hθ he

theorem fr_T {l rl : PL} {k : F9} (hok : FrevOK l k) (he : peq (prev l k) rl) :
    frev (toPoly θ hθ l) = toPoly θ hθ rl := by
  rw [frev_toPoly θ hθ hok]
  exact toPoly_peq θ hθ he

end CFSG.LeanEval.Ore.SUn.Small2.Q3
