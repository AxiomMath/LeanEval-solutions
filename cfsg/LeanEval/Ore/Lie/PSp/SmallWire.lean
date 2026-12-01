module

public import LeanEval.Ore.Lie.PSp.SiegelFinal
public import LeanEval.Ore.Lie.PSp.SiegelComm
public import LeanEval.Ore.Lie.PSp.TransvComm
public import LeanEval.Ore.Lie.PSp.TransvComm3
public import LeanEval.Ore.Lie.PSp.LargeBorel
public import LeanEval.Ore.Lie.GLFactor.Servable

/-!
# `ore_PSp_smallField`, `n ≥ 3`: assembly

`sp_siegel_bigcell` + `glf_siegel_servable` + `siegel_comm`; the excluded transvection cases go to
`sp_transvection_comm_even` (`q = 2`) and `sp_transvection_comm_three` (`q = 3`, `n = 3`, with `-t` via the centre).
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix PSpTorus

variable {n : ℕ} {K : Type} [Field K]

lemma mkQ_eq_of_smul (g h : StatedSp n K) (ε : K) (hε : ε = 1 ∨ ε = -1)
    (hm : ((g : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) =
      ε • ((h : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)) :
    mkQ n K g = mkQ n K h := by
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> simp
  unfold mkQ
  rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq, Subgroup.mem_subgroupOf]
  unfold StatedScalars
  rw [MonoidHom.mem_range]
  refine ⟨(Units.mk0 ε hε0)⁻¹, ?_⟩
  have : ((g : GL (Fin n ⊕ Fin n) K)) = (h : GL (Fin n ⊕ Fin n) K) *
      Matrix.GeneralLinearGroup.scalar (Fin n ⊕ Fin n) (Units.mk0 ε hε0) := by
    apply Units.ext
    rw [hm, Units.val_mul]
    simp [Matrix.GeneralLinearGroup.coe_scalar]
    ext i j
    simp [Matrix.mul_diagonal, mul_comm]
  show _ = (g : GL (Fin n ⊕ Fin n) K)⁻¹ * (h : GL (Fin n ⊕ Fin n) K)
  rw [map_inv, this]
  group

lemma mkQ_one_of_scalar (g : StatedSp n K)
    (hg : ((g : GL (Fin n ⊕ Fin n) K)) ∈ StatedScalars (Fin n ⊕ Fin n) K) : mkQ n K g = 1 := by
  unfold mkQ
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  exact hg

lemma rank_one_of_vecMulVec [Finite K] (g : StatedSp n K)
    (hgZ : ((g : GL (Fin n ⊕ Fin n) K)) ∉ StatedScalars (Fin n ⊕ Fin n) K)
    (u v : Fin n ⊕ Fin n → K)
    (huv : vecMulVec u v = ((g : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) - 1) :
    (CFSG.LieType.Universal.Symplectic.SpExtras.mat n K g - 1).rank = 1 := by
  have hm : CFSG.LieType.Universal.Symplectic.SpExtras.mat n K g - 1 = vecMulVec u v := by
    rw [huv]; rfl
  rw [hm]
  refine le_antisymm (Matrix.rank_vecMulVec_le u v) ?_
  rw [Nat.one_le_iff_ne_zero]
  intro h0
  have hr : LinearMap.range (vecMulVec u v).mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.1 (by simpa [Matrix.rank] using h0)
  have hN : vecMulVec u v = 0 := by
    ext r t
    have h1 : (vecMulVec u v).mulVecLin (Pi.single t 1) ∈ LinearMap.range (vecMulVec u v).mulVecLin :=
      ⟨_, rfl⟩
    rw [hr, Submodule.mem_bot] at h1
    have := congrFun h1 r
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single_one] using this
  apply hgZ
  have : ((g : GL (Fin n ⊕ Fin n) K)) = 1 := by
    apply Units.ext
    have h2 := huv
    rw [hN] at h2
    exact (sub_eq_zero.1 h2.symm)
  rw [this]
  exact one_mem _

/-- the central element `-1` of `Sp` -/
@[expose] def negOne (n : ℕ) (K : Type) [Field K] : StatedSp n K := spGL (-1) (by simp [IsSp])

lemma negOne_coe : (((negOne n K : StatedSp n K) : GL (Fin n ⊕ Fin n) K) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) = -1 := rfl

lemma negOne_mul_coe (g : StatedSp n K) :
    ((((negOne n K * g : StatedSp n K)) : GL (Fin n ⊕ Fin n) K) :
      Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) = (-1 : K) •
      ((g : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) := by
  show (-1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) * _ = _
  simp

lemma neg_not_scalar (g : StatedSp n K)
    (hgZ : ((g : GL (Fin n ⊕ Fin n) K)) ∉ StatedScalars (Fin n ⊕ Fin n) K) :
    (((negOne n K * g : StatedSp n K) : GL (Fin n ⊕ Fin n) K)) ∉ StatedScalars (Fin n ⊕ Fin n) K := by
  intro h
  apply hgZ
  have h' : ((negOne n K : StatedSp n K) : GL (Fin n ⊕ Fin n) K) ∈ StatedScalars (Fin n ⊕ Fin n) K := by
    unfold StatedScalars
    rw [MonoidHom.mem_range]
    refine ⟨-1, Units.ext ?_⟩
    simp [Matrix.GeneralLinearGroup.coe_scalar, negOne_coe]
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
  have := (StatedScalars (Fin n ⊕ Fin n) K).mul_mem (inv_mem h') h
  simpa using this

lemma key_ge3 (hn : 3 ≤ n) [Finite K] (g : StatedSp n K) :
    ∃ x y : StatedSp n K, mkQ n K g = mkQ n K (x * y * x⁻¹ * y⁻¹) := by
  classical
  by_cases hgZ : ((g : GL (Fin n ⊕ Fin n) K)) ∈ StatedScalars (Fin n ⊕ Fin n) K
  · exact ⟨1, 1, by simp [mkQ_one_of_scalar g hgZ]⟩
  haveI := Fintype.ofFinite K
  -- the excluded transvection cases
  by_cases hA : Nat.card K = 2 ∧ ∃ u v : Fin n ⊕ Fin n → K,
      vecMulVec u v = ((g : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) - 1
  · obtain ⟨hK2, u, v, huv⟩ := hA
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    haveI : CharP K 2 := charP_of_card_eq_prime (by rw [← Nat.card_eq_fintype_card]; exact hK2)
    obtain ⟨x, y, hxy⟩ := PSpTransv.sp_transvection_comm_even hn g (rank_one_of_vecMulVec g hgZ u v huv)
    exact ⟨x, y, by rw [hxy]⟩
  by_cases hB : Nat.card K = 3 ∧ n = 3 ∧ ∃ u v : Fin n ⊕ Fin n → K,
      vecMulVec u v = ((g : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) - 1
  · obtain ⟨hK3, -, u, v, huv⟩ := hB
    obtain ⟨x, y, hxy⟩ := PSpTransv3.sp_transvection_comm_three (by omega) hK3 g
      (rank_one_of_vecMulVec g hgZ u v huv)
    exact ⟨x, y, by rw [hxy]⟩
  by_cases hC : Nat.card K = 3 ∧ n = 3 ∧ ∃ u v : Fin n ⊕ Fin n → K,
      vecMulVec u v = ((g : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) + 1
  · obtain ⟨hK3, -, u, v, huv⟩ := hC
    have hr := rank_one_of_vecMulVec (negOne n K * g) (neg_not_scalar g hgZ) (-u) v (by
      rw [negOne_mul_coe, neg_vecMulVec, huv, neg_smul, one_smul]
      abel)
    obtain ⟨x, y, hxy⟩ := PSpTransv3.sp_transvection_comm_three (by omega) hK3 _ hr
    refine ⟨x, y, ?_⟩
    rw [hxy]
    exact (mkQ_eq_of_smul g (negOne n K * g) (-1) (Or.inr rfl) (by
      rw [negOne_mul_coe, smul_smul]; simp)).symm ▸ rfl
  have h2 : Nat.card K = 2 → ¬ ∃ u v : Fin n ⊕ Fin n → K,
      vecMulVec u v = ((g : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) - 1 :=
    fun h hh => hA ⟨h, hh⟩
  have h3 : Nat.card K = 3 → n = 3 →
      (¬ ∃ u v : Fin n ⊕ Fin n → K,
        vecMulVec u v = ((g : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) - 1) ∧
      ¬ ∃ u v : Fin n ⊕ Fin n → K,
        vecMulVec u v = ((g : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) + 1 :=
    fun h h' => ⟨fun hh => hB ⟨h, h', hh⟩, fun hh => hC ⟨h, h', hh⟩⟩
  obtain ⟨k, hk, ε, hε, C, B, A, hC', hB', hdet, hserv, hcell⟩ :=
    sp_siegel_bigcell hn (g : GL (Fin n ⊕ Fin n) K) g.2 hgZ h2 h3
  obtain ⟨D, E, hconj, hD, hDt, hAeq⟩ :=
    glf_siegel_servable n hn K ⟨(A : Matrix (Fin n) (Fin n) K), hdet⟩ hserv
  obtain ⟨P, hP⟩ := isConj_iff.1 hconj
  have hPD : P * D = E * P := by rw [← hP]; group
  have hAE : A = D * E⁻¹ := by
    apply Units.ext
    rw [Units.val_mul]
    exact hAeq
  obtain ⟨x, y, hxy⟩ := siegel_comm C B hC' hB' D E P hPD hD hDt
  rw [← hAE] at hxy
  let k' : StatedSp n K := ⟨k, hk⟩
  have hg'' : mkQ n K (k' * g * k'⁻¹) = mkQ n K (x * y * x⁻¹ * y⁻¹) := by
    apply mkQ_eq_of_smul _ _ ε hε
    rw [hxy]
    exact hcell
  refine ⟨k'⁻¹ * x * k', k'⁻¹ * y * k', ?_⟩
  have e : g = k'⁻¹ * (k' * g * k'⁻¹) * k' := by group
  have e2 : (k'⁻¹ * x * k') * (k'⁻¹ * y * k') * (k'⁻¹ * x * k')⁻¹ * (k'⁻¹ * y * k')⁻¹ =
      k'⁻¹ * (x * y * x⁻¹ * y⁻¹) * k' := by group
  rw [e2]
  have h4 : mkQ n K g = mkQ n K (k'⁻¹ * (k' * g * k'⁻¹) * k') := by rw [← e]
  rw [h4, map_mul, map_mul, hg'', ← map_mul, ← map_mul]

theorem commutatorSet_PSp_of_key (hkey : ∀ g : StatedSp n K, ∃ x y : StatedSp n K,
    mkQ n K g = mkQ n K (x * y * x⁻¹ * y⁻¹)) :
    commutatorSet (StatedProj (StatedSp n K)) = Set.univ := by
  refine Set.eq_univ_of_forall fun q => ?_
  obtain ⟨g, rfl⟩ : ∃ g, mkQ n K g = q := QuotientGroup.mk_surjective q
  obtain ⟨x, y, h⟩ := hkey g
  refine mem_commutatorSet_iff.2 ⟨mkQ n K x, mkQ n K y, ?_⟩
  rw [h, commutatorElement_def]
  simp only [map_mul, map_inv]

end CFSG.LeanEval.Ore
