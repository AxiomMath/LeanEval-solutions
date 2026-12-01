module

public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF2
public import LeanEval.Ore.Sporadic.M3B.L3B.Split.ClassData

/-!
# `cover_nonfree`, splitting for type `(6,0)`

For `g ∈ H0` with `(ρ g - 1)² = 0` and `ρ g ≠ 1` there is a lift `a ∈ H0` of `ρ g` commuting with
`zH0` and with `a ³ = 1`.  Proof: conjugation (in `ρ(H0)`, via the Sylow reduction and the class
table `pbar_conj`) to the fixed element `R₀ = (a⁻¹c⁻¹a⁻¹d⁻¹cad⁻¹)²`, whose `z`-commuting lift of
cube `1` is the Monster word check of `M3B/L3B/Split`; conjugating that lift by a `z`-commuting
lift of the conjugator.
-/

@[expose] public section

set_option linter.unusedSectionVars false

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.LeanEval.Ore.M3B
open scoped Matrix

/-- coordinates in `Q / ⟨tbw⟩ = 𝔽₃¹²` -/
local notation "crd" => CFSG.Monster.B.Pinned.coord 3 tbq tbw tbM

-- raised heartbeat budget: elaboration of large literal certificate data / big `simp`/`decide` normalisation
set_option maxHeartbeats 1600000 in
open CFSG.Monster.B.Pinned in
/-- Every element of `H0` has a lift (same `ρ`) commuting with `zH0`: correct by `Q`-conjugacy of the
involutions in the coset `zQ`. -/
theorem exists_zcomm_lift (hker : rhoH0.ker = QQ.subgroupOf H0) (d : H0) :
    ∃ d' : H0, rhoH0 d' = rhoH0 d ∧ (d' : Gmat) * zH0 = zH0 * d' := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  have hD := tbCommData
  have hzH : zH0 ∈ H0 := zH0_mem bridge_holds
  have hzρ : rhoH0 ⟨zH0, hzH⟩ = -1 := hzρ_bridge
  have hzL : zH0 ∈ tbL := hzH.1
  have hQker : ∀ (q : Gmat) (hq : q ∈ QQ), rhoH0 ⟨q, QQ_le_H0 hq⟩ = 1 := by
    intro q hq
    have : (⟨q, QQ_le_H0 hq⟩ : H0) ∈ rhoH0.ker := by
      rw [hker]; exact Subgroup.mem_subgroupOf.2 hq
    exact MonoidHom.mem_ker.1 this
  have hAz : CommData.actMat 3 tbq tbw tbM zH0 = -1 := by
    have h0 : CommData.actMat 3 tbq tbw tbM zH0 =
        (((rhoH0 ⟨zH0, hzH⟩ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3))) :=
      (coe_rhoL ⟨zH0, hzL⟩).symm
    rw [h0, hzρ, Units.val_neg, Units.val_one]
  have hzinv : zH0⁻¹ = zH0 := inv_eq_of_mul_eq_one_right zH0_sq
  have h3 : (3 : ZMod 3) = 0 := by decide
  obtain ⟨hG, hHH⟩ := d
  obtain ⟨p, hp⟩ : ∃ p : Gmat, p = zH0⁻¹ * (hG * zH0 * hG⁻¹) := ⟨_, rfl⟩
  have hpQ : p ∈ QQ := by
    have h1 : rhoH0 ((⟨zH0, hzH⟩ : H0)⁻¹ * (⟨hG, hHH⟩ * ⟨zH0, hzH⟩ * ⟨hG, hHH⟩⁻¹)) = 1 := by
      rw [map_mul, map_inv, map_mul, map_mul, map_inv, hzρ]
      have e : (-1 : GL (Fin 12) (ZMod 3))⁻¹ = -1 := inv_eq_of_mul_eq_one_right (by simp)
      rw [e]
      have e2 : ∀ x : GL (Fin 12) (ZMod 3), x * -1 * x⁻¹ = -1 := by
        intro x
        apply Units.ext
        simp
      rw [e2]; simp
    have h2 : ((⟨zH0, hzH⟩ : H0)⁻¹ * (⟨hG, hHH⟩ * ⟨zH0, hzH⟩ * ⟨hG, hHH⟩⁻¹)) ∈
        QQ.subgroupOf H0 := by
      rw [← hker]; exact MonoidHom.mem_ker.2 h1
    rw [hp]; exact Subgroup.mem_subgroupOf.1 h2
  obtain ⟨q, hqQ, hqc⟩ : ∃ q : Gmat, q ∈ QQ ∧
      CFSG.Monster.B.Pinned.coord 3 tbq tbw tbM q =
        -CFSG.Monster.B.Pinned.coord 3 tbq tbw tbM p := by
    obtain ⟨q', hq'⟩ := hD.coordHom_surjective
      (Multiplicative.ofAdd (-CFSG.Monster.B.Pinned.coord 3 tbq tbw tbM p))
    exact ⟨q', q'.2, Multiplicative.ofAdd.injective
      (by rw [← CommData.coordHom_apply]; exact hq')⟩
  have hy : zH0⁻¹ * (q * (hG * zH0 * hG⁻¹) * q⁻¹) = (zH0⁻¹ * q * zH0) * p * q⁻¹ := by
    rw [hp]; group
  have hyQ : (zH0⁻¹ * q * zH0) * p * q⁻¹ ∈ QQ :=
    QQ.mul_mem (QQ.mul_mem (tbL_conj zH0 hzL q hqQ) hpQ) (QQ.inv_mem hqQ)
  have hyz : (zH0⁻¹ * q * zH0) * p * q⁻¹ ∈ Subgroup.zpowers tbw := by
    apply h9_coord_zero hyQ
    rw [hD.coord_mul (QQ.mul_mem (tbL_conj zH0 hzL q hqQ) hpQ) (QQ.inv_mem hqQ),
      hD.coord_mul (tbL_conj zH0 hzL q hqQ) hpQ, hD.coord_inv hqQ,
      h9_coord_conj hzL hqQ, hAz, hqc, Matrix.vecMul_neg, Matrix.vecMul_one]
    funext i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply]
    linear_combination (CFSG.Monster.B.Pinned.coord 3 tbq tbw tbM p i) * h3
  obtain ⟨y, hyd⟩ : ∃ y, y = (zH0⁻¹ * q * zH0) * p * q⁻¹ := ⟨_, rfl⟩
  rw [← hyd] at hyz hy
  have hyy : y * y = 1 := by
    have e1 : q * (hG * zH0 * hG⁻¹) * q⁻¹ = zH0 * y := by
      rw [← hy]; group
    have hz'2 : (q * (hG * zH0 * hG⁻¹) * q⁻¹) * (q * (hG * zH0 * hG⁻¹) * q⁻¹) = 1 := by
      have := zH0_sq
      calc _ = q * (hG * (zH0 * zH0) * hG⁻¹) * q⁻¹ := by group
        _ = 1 := by rw [this]; group
    have hcz : zH0 * y = y * zH0 := h9_comm_zp hzH hyz
    rw [e1] at hz'2
    calc y * y = (zH0 * zH0) * (y * y) := by rw [zH0_sq, one_mul]
      _ = zH0 * (zH0 * y) * y := by group
      _ = zH0 * (y * zH0) * y := by rw [hcz]
      _ = zH0 * y * (zH0 * y) := by group
      _ = 1 := hz'2
  have hy1 : y = 1 := by
    calc y = y * (y * y) := by rw [hyy, mul_one]
      _ = y ^ 3 := by simp [pow_succ, mul_assoc]
      _ = 1 := h9_cube_one hyz
  have hzq : q * (hG * zH0 * hG⁻¹) * q⁻¹ = zH0 := by
    have e1 : q * (hG * zH0 * hG⁻¹) * q⁻¹ = zH0 * y := by rw [← hy]; group
    rw [e1, hy1, mul_one]
  have hcG : q * hG * zH0 = zH0 * (q * hG) := by
    calc q * hG * zH0 = (q * (hG * zH0 * hG⁻¹) * q⁻¹) * (q * hG) := by group
      _ = zH0 * (q * hG) := by rw [hzq]
  refine ⟨⟨q, QQ_le_H0 hqQ⟩ * ⟨hG, hHH⟩, ?_, hcG⟩
  rw [map_mul, hQker q hqQ, one_mul]

/-- conjugating the splitting element by a `z`-commuting lift of a conjugator in `ρ(H0)`. -/
theorem exists_lift_conj (hker : rhoH0.ker = QQ.subgroupOf H0)
    (hs : ∃ h : H0, rhoH0 h = CFSG.LeanEval.Ore.M3B.N3.Wg
      CFSG.LeanEval.Ore.M3B.N3.R0w ∧ (h : Gmat) * zH0 = zH0 * h ∧ (h : Gmat) ^ 3 = 1)
    (D : GL (Fin 12) (ZMod 3)) (hD : D ∈ rhoH0.range) :
    ∃ a : H0, rhoH0 a = D * CFSG.LeanEval.Ore.M3B.N3.Wg CFSG.LeanEval.Ore.M3B.N3.R0w * D⁻¹ ∧
      (a : Gmat) * zH0 = zH0 * a ∧ (a : Gmat) ^ 3 = 1 := by
  obtain ⟨h, hρ, hz, h3⟩ := hs
  obtain ⟨d, hd⟩ := hD
  obtain ⟨d', hd'ρ, hd'z⟩ := exists_zcomm_lift hker d
  refine ⟨d' * h * d'⁻¹, ?_, ?_, ?_⟩
  · rw [map_mul, map_mul, map_inv, hd'ρ, hd, hρ]
  · have c1 : Commute (d' : Gmat) zH0 := hd'z
    have c2 : Commute (h : Gmat) zH0 := hz
    exact (((c1.mul_left c2).mul_left c1.inv_left)).eq
  · have h3' : h ^ 3 = 1 := Subtype.ext (by simpa using h3)
    rw [← Subgroup.coe_pow, conj_pow, h3']
    simp

/-- `(A-1)² = 0` is conjugation invariant. -/
theorem conj_sq_zero (E A : GL (Fin 12) (ZMod 3))
    (hN : ((A : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) * ((A : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) = 0) :
    (((E⁻¹ * A * E : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) *
      (((E⁻¹ * A * E : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) = 0 := by
  obtain ⟨Cm, hCm⟩ : ∃ M : Matrix (Fin 12) (Fin 12) (ZMod 3), M = (E : Matrix (Fin 12) (Fin 12) (ZMod 3)) := ⟨_, rfl⟩
  obtain ⟨Ci, hCi'⟩ : ∃ M : Matrix (Fin 12) (Fin 12) (ZMod 3), M = ((E⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) := ⟨_, rfl⟩
  have hCi : Cm * Ci = 1 := by rw [hCm, hCi', ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hiC : Ci * Cm = 1 := by rw [hCm, hCi', ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have h1 : ((E⁻¹ * A * E : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1 =
      Ci * ((A : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) * Cm := by
    rw [Units.val_mul, Units.val_mul, ← hCi', ← hCm]
    simp only [mul_sub, sub_mul, mul_one, hiC, mul_assoc]
  rw [h1]
  calc _ = Ci * ((A : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) * (Cm * Ci) *
        ((A : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) * Cm := by simp only [mul_assoc]
    _ = Ci * (((A : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) *
          ((A : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1)) * Cm := by
        rw [hCi, mul_one]; simp only [mul_assoc]
    _ = 0 := by rw [hN]; simp

/-- **Splitting for type `(6,0)`**: if `(ρ g - 1)² = 0` and `ρ g ≠ 1`, then `ρ g` has a lift `a ∈ H0`
commuting with `zH0` with `a ^ 3 = 1`.  (Hypothesis `hs`: the Monster word check, see
`CFSG.Applications.LeanEval.Ore.Sporadic.M3B.Split.exists_split`.) -/
theorem exists_lift_cube_one (hker : rhoH0.ker = QQ.subgroupOf H0)
    (hs : ∃ h : H0, rhoH0 h = CFSG.LeanEval.Ore.M3B.N3.Wg
      CFSG.LeanEval.Ore.M3B.N3.R0w ∧ (h : Gmat) * zH0 = zH0 * h ∧ (h : Gmat) ^ 3 = 1)
    (g : H0)
    (hN : ((rhoH0 g : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) *
      ((rhoH0 g : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) = 0) (h1 : rhoH0 g ≠ 1) :
    ∃ a : H0, rhoH0 a = rhoH0 g ∧ (a : Gmat) * zH0 = zH0 * a ∧ (a : Gmat) ^ 3 = 1 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  obtain ⟨A, hAdef⟩ : ∃ A, A = rhoH0 g := ⟨_, rfl⟩
  rw [← hAdef] at hN h1 ⊢
  have hA3 : A ^ 3 = 1 := by
    have h0 := norm_eq_zero_of_sq hN
    have h3 : (A : Matrix (Fin 12) (Fin 12) (ZMod 3)) * A * A = 1 := by
      calc (A : Matrix (Fin 12) (Fin 12) (ZMod 3)) * A * A
          = ((A : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) *
            (1 + A + (A : Matrix (Fin 12) (Fin 12) (ZMod 3)) * A) + 1 := by noncomm_ring
        _ = 1 := by rw [h0]; simp
    apply Units.ext
    rw [pow_succ, pow_two, Units.val_mul, Units.val_mul, Units.val_one]
    exact h3
  have hk : orderOf A = 3 ^ 1 := by rw [pow_one]; exact orderOf_eq_prime hA3 h1
  have hcard3 : (Nat.card rhoH0.range).factorization 3 = 7 := by
    rw [CFSG.LeanEval.Ore.M3B.card_rhoH0_range]
    have e : 2 * 448345497600 = 3 ^ 7 * 410009600 := by norm_num
    rw [e, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
  have hAr : A ∈ rhoH0.range := hAdef ▸ ⟨g, rfl⟩
  obtain ⟨C, hC, hCP⟩ := exists_conj_Pbar A hAr 1 hk hcard3
  have hx3 : (C⁻¹ * A * C) ^ 3 = 1 := by
    have : (C⁻¹ * A * C) ^ 3 = C⁻¹ * A ^ 3 * C := by
      have := conj_pow (a := C⁻¹) (b := A) (i := 3)
      simpa using this
    rw [this, hA3]; group
  have hx1 : C⁻¹ * A * C ≠ 1 := fun h => h1 (by
    have := congrArg (fun y => C * y * C⁻¹) h
    simpa [mul_assoc] using this)
  have hgens := CFSG.LeanEval.Ore.M3B.gen_mem_range
  have g1' : CFSG.LeanEval.Ore.M3B.gen1 ∈ rhoH0.range := hgens _ (by simp)
  have g2' : CFSG.LeanEval.Ore.M3B.gen2 ∈ rhoH0.range := hgens _ (by simp)
  have g3' : CFSG.LeanEval.Ore.M3B.gen3 ∈ rhoH0.range := hgens _ (by simp)
  obtain ⟨Q, hQ, t, ht, hxQ⟩ := CFSG.LeanEval.Ore.M3B.N3.pbar_conj g1' g2' g3' _ hCP hx3 hx1
  have hW : CFSG.LeanEval.Ore.M3B.N3.Wg (CFSG.LeanEval.Ore.M3B.N3.wRt t) =
      (C * Q)⁻¹ * A * (C * Q) := by
    calc _ = Q⁻¹ * (Q * CFSG.LeanEval.Ore.M3B.N3.Wg (CFSG.LeanEval.Ore.M3B.N3.wRt t) * Q⁻¹) * Q := by
          group
      _ = _ := by rw [← hxQ]; group
  have hCQ : C * Q ∈ rhoH0.range := rhoH0.range.mul_mem hC hQ
  interval_cases t
  · -- type `(6,0)`: conjugate to `R₀`
    have hU : CFSG.LeanEval.Ore.M3B.N3.Wg CFSG.LeanEval.Ore.M3B.N3.uR0 ∈ rhoH0.range :=
      CFSG.LeanEval.Ore.M3B.N3.Wg_mem _ g1' g2' g3' _
    have hWU := CFSG.LeanEval.Ore.M3B.N3.Wg_wRt0
    have hW0 : CFSG.LeanEval.Ore.M3B.N3.Wg (CFSG.LeanEval.Ore.M3B.N3.wRt 0) =
        CFSG.LeanEval.Ore.M3B.N3.Wg CFSG.LeanEval.Ore.M3B.N3.uR0 *
          CFSG.LeanEval.Ore.M3B.N3.Wg CFSG.LeanEval.Ore.M3B.N3.R0w *
          (CFSG.LeanEval.Ore.M3B.N3.Wg CFSG.LeanEval.Ore.M3B.N3.uR0)⁻¹ :=
      eq_mul_inv_of_mul_eq hWU
    have hAeq : A = (C * Q * CFSG.LeanEval.Ore.M3B.N3.Wg CFSG.LeanEval.Ore.M3B.N3.uR0) *
        CFSG.LeanEval.Ore.M3B.N3.Wg CFSG.LeanEval.Ore.M3B.N3.R0w *
        (C * Q * CFSG.LeanEval.Ore.M3B.N3.Wg CFSG.LeanEval.Ore.M3B.N3.uR0)⁻¹ := by
      have : A = (C * Q) * CFSG.LeanEval.Ore.M3B.N3.Wg (CFSG.LeanEval.Ore.M3B.N3.wRt 0) *
          (C * Q)⁻¹ := by rw [hW]; group
      rw [this, hW0]; group
    obtain ⟨a, haρ, haz, ha3⟩ := exists_lift_conj hker hs _ (rhoH0.range.mul_mem hCQ hU)
    exact ⟨a, by rw [haρ, ← hAeq], haz, ha3⟩
  · exfalso
    have := conj_sq_zero (C * Q) A hN
    rw [← hW] at this
    exact CFSG.LeanEval.Ore.M3B.N3.Wg_wRt1_ne this
  · exfalso
    have := conj_sq_zero (C * Q) A hN
    rw [← hW] at this
    exact CFSG.LeanEval.Ore.M3B.N3.Wg_wRt2_ne this

/-- **`g ^ 3 = 1` for type `(6,0)` with vanishing cocycle form**: combines `exists_lift_cube_one` with
`cube_eq_one_of_q_zero`. -/
theorem cube_eq_one_of_q_zero_60 (hker : rhoH0.ker = QQ.subgroupOf H0)
    (hs : ∃ h : H0, rhoH0 h = CFSG.LeanEval.Ore.M3B.N3.Wg
      CFSG.LeanEval.Ore.M3B.N3.R0w ∧ (h : Gmat) * zH0 = zH0 * h ∧ (h : Gmat) ^ 3 = 1)
    (g : H0)
    (hN : ((rhoH0 g : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) *
      ((rhoH0 g : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) = 0) (h1 : rhoH0 g ≠ 1)
    (hq : cubeQ (rhoH0 g : Matrix (Fin 12) (Fin 12) (ZMod 3))
      (crd (zH0⁻¹ * ((g : Gmat)⁻¹ * zH0 * g))) = 0) : (g : Gmat) ^ 3 = 1 := by
  obtain ⟨a, haρ, haz, ha3⟩ := exists_lift_cube_one hker hs g hN h1
  exact cube_eq_one_of_q_zero hker g a haρ haz hN ha3 hq

end CFSG.LeanEval.Ore.M
