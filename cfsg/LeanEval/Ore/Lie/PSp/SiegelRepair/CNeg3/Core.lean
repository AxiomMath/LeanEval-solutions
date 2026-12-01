module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.CNeg3.Transport
public import LeanEval.Ore.Lie.PSp.SiegelRepair.CNeg3.LevA

/-!
# Core of `repair_C_neg_three` pieces (i), (ii)
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix PSpTorus

namespace CNeg3

variable {K : Type} [Field K]

lemma exists_psi [Finite K] (hq : Nat.card K = 3) :
    ∃ ψ : ZMod 3 →+* K, Function.Injective ψ ∧ Function.Surjective ψ := by
  have : Fintype K := Fintype.ofFinite K
  have hp : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hcard : Fintype.card K = 3 := by rw [← Nat.card_eq_fintype_card, hq]
  haveI : CharP K 3 := charP_of_card_eq_prime hcard
  refine ⟨ZMod.castHom (dvd_refl 3) K, RingHom.injective _, ?_⟩
  have hinj : Function.Injective (ZMod.castHom (dvd_refl 3) K) := RingHom.injective _
  exact (Function.Injective.bijective_of_nat_card_le hinj (by
    rw [hq, Nat.card_zmod]) ).2

/-- the core: after Levi conjugation `A ↦ -1 + 2 E_ii`, with `C` having an entry off `(i,i)`. -/
theorem core_gen [Finite K] (g : GL (Fin 3 ⊕ Fin 3) K) (hg : g ∈ StatedSp 3 K)
    (k0 : StatedSp 3 K) (C B : Matrix (Fin 3) (Fin 3) K) (A : GL (Fin 3) K)
    (hform : ((((k0 : StatedSp 3 K) : GL (Fin 3 ⊕ Fin 3) K) * g *
        ((k0 : StatedSp 3 K) : GL (Fin 3 ⊕ Fin 3) K)⁻¹ : GL (Fin 3 ⊕ Fin 3) K) :
        Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) K) = spLow C * spLev A * spUp B)
    (hCs : Cᵀ = C) (hq : Nat.card K = 3) (i : Fin 3)
    (R : Matrix (Fin 3) (Fin 3) K) (hR : IsUnit R.det)
    (hA1 : R⁻¹ * (A : Matrix (Fin 3) (Fin 3) K) * R = mk (Classical.choose (exists_psi hq)) (Az i))
    (hfc : ∀ a b c d e f : ZMod 3, (∃ r s : Fin 3, (r ≠ i ∨ s ≠ i) ∧ Csym a b c d e f r s ≠ 0) →
      ∃ B ∈ cands i, ∃ ε : ZMod 3, (ε = 1 ∨ ε = 2) ∧ ZGood (Az i) B (Csym a b c d e f) ε)
    (hentry : ∃ r s : Fin 3, (r ≠ i ∨ s ≠ i) ∧ (Rᵀ * C * R) r s ≠ 0) : SiegelCell 3 K g := by
  obtain ⟨hinj, hsurj⟩ := Classical.choose_spec (exists_psi hq)
  set ψ := Classical.choose (exists_psi hq)
  obtain ⟨k1, A1, hA1c, hk1⟩ := lev_conj_A R hR C B A g k0 hform
  set C1 := Rᵀ * C * R with hC1
  have hC1s : C1ᵀ = C1 := by
    rw [hC1, Matrix.transpose_mul, Matrix.transpose_mul, hCs, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  obtain ⟨a, ha⟩ := hsurj (C1 0 0)
  obtain ⟨b, hb⟩ := hsurj (C1 0 1)
  obtain ⟨c, hc⟩ := hsurj (C1 0 2)
  obtain ⟨d, hd⟩ := hsurj (C1 1 1)
  obtain ⟨e, he⟩ := hsurj (C1 1 2)
  obtain ⟨f, hf⟩ := hsurj (C1 2 2)
  have hsym : ∀ r s, C1 r s = C1 s r := fun r s => by
    have := congrFun₂ hC1s s r
    simpa using this
  have hmk : mk ψ (Csym a b c d e f) = C1 := by
    ext r s
    have s10 : C1 1 0 = C1 0 1 := hsym 1 0
    have s20 : C1 2 0 = C1 0 2 := hsym 2 0
    have s21 : C1 2 1 = C1 1 2 := hsym 2 1
    fin_cases r <;> fin_cases s <;> simp [mk, Csym, ha, hb, hc, hd, he, hf, s10, s20, s21]
  have hent' : ∃ r s : Fin 3, (r ≠ i ∨ s ≠ i) ∧ Csym a b c d e f r s ≠ 0 := by
    obtain ⟨r, s, hrs, hne⟩ := hentry
    refine ⟨r, s, hrs, fun h0 => hne ?_⟩
    rw [← hmk]; simp [mk, h0]
  obtain ⟨B0z, -, ε, hε, hgood⟩ := hfc a b c d e f hent'
  obtain ⟨hBs, hdet, hS⟩ := good_K ψ hinj hq (Az i) B0z (Csym a b c d e f) ε hgood
  rw [hmk] at hdet hS
  have hA1m : mk ψ (Az i) = (A1 : Matrix (Fin 3) (Fin 3) K) := by rw [hA1c, hA1]
  rw [hA1m] at hdet hS
  have hψε : ψ ε = 1 ∨ ψ ε = -1 := by
    rcases hε with rfl | rfl
    · left; simp
    · right
      have : (2 : ZMod 3) = -1 := by decide
      rw [this]
      have h1 := map_neg ψ (1 : ZMod 3)
      rwa [map_one] at h1
  have hεε : ψ ε * ψ ε = 1 := by rcases hψε with h | h <;> rw [h] <;> simp
  refine cell_up_mat g hg k1 C1 (R⁻¹ * B * (R⁻¹)ᵀ) A1 hk1 (mk ψ B0z) hBs (ψ ε) hψε _ hdet hS ?_
  rw [smul_smul, hεε, one_smul]

end CNeg3

end CFSG.LeanEval.Ore
