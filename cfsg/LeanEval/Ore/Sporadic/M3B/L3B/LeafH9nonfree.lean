module

public import LeanEval.Ore.Sporadic.M3B.L3B.LeafH9even
public import LeanEval.Ore.Sporadic.M3B.L3B.Exp9
public import LeanEval.Ore.Sporadic.M3B.L3B.H9Covers

/-!
# M-3B leaf `H9even`, non-free case (task; see `BLUEPRINT-H9even.md`)

`h9_nonfree`: `g ∈ H0` of order `9` with `g³ ∈ ⟨tbw⟩` and `ρ(g)` of non-free Jordan type commutes with an
involution of `M`.  Route (`BLUEPRINT-H9even.md`): an involution `t ∈ C_{H0}(z)` lifting a
non-central involution `T ∈ C_{2.Suz}(ρ g)` replaces `z`; the affine action of `g` on the involutions
of the coset `Q t` has a fixed point iff `b (T - 1) ∈ (A - 1) · ker (T + 1)` (`b` the `z`-cocycle of `g`).
The predicate `H9Cover A` packages "for every cocycle class there is such a `T`"; it is a finite check on
the Sylow-3 table `P̄` (`N3.Pbar`, 2187 elements) up to conjugacy.
-/

@[expose] public section

set_option linter.unusedSectionVars false

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Open
open CFSG.LeanEval.Ore.M3B CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF
open scoped Matrix

/-- `H9Cover A`: for every row vector `b` with `b (1 + A + A²) = 0` (the `z`-cocycle of an element `g`
with `ρ g = A`, `g³ ∈ Z`) there is a non-trivial involution `T ∈ ρ(H0)` commuting with `A` and `v` with
`v (T + 1) = 0` and `b (T - 1) = v (A - 1)` (so `g` fixes an involution of the coset `Q t`).
`T = -1` is allowed (then the condition reads `b ∈ im (A - 1)`). -/
def H9Cover (A : GL (Fin 12) (ZMod 3)) : Prop :=
  ∀ b : Fin 12 → ZMod 3,
    b ᵥ* (1 + (A : Matrix (Fin 12) (Fin 12) (ZMod 3)) + (A : Matrix (Fin 12) (Fin 12) (ZMod 3)) ^ 2)
      = 0 →
    ∃ T : GL (Fin 12) (ZMod 3), T ∈ rhoH0.range ∧ T * T = 1 ∧ T ≠ 1 ∧ T * A = A * T ∧
      ∃ v : Fin 12 → ZMod 3, v ᵥ* ((T : Matrix (Fin 12) (Fin 12) (ZMod 3)) + 1) = 0 ∧
        b ᵥ* ((T : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) =
          v ᵥ* ((A : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1)

-- raised heartbeat budget: elaboration of large literal certificate data / big `simp`/`decide` normalisation
set_option maxHeartbeats 1600000 in
open CFSG.Monster.B.Pinned in
/-- (group side, leaf) an involution `T ≠ 1` of `ρ(H0)` lifts to an involution `t ∈ H0` commuting
with the fixed involution `zBr` (`ρ zBr = -1`): take any lift `h`, correct by `Q` so that it commutes
with `z` (`Q`-conjugacy of the involutions of `zQ`), then `h² ∈ C_Q(z) = Z` and `h` or `h³` is an
involution. -/
theorem exists_invol_lift_comm (hker : rhoH0.ker = QQ.subgroupOf H0)
    (T : GL (Fin 12) (ZMod 3)) (hT : T ∈ rhoH0.range) (hT2 : T * T = 1) (hT1 : T ≠ 1) :
    ∃ t : H0, orderOf t = 2 ∧ rhoH0 t = T ∧ (t : Gmat) * zH0 = zH0 * t := by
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
  have hzp_le : Subgroup.zpowers tbw ≤ QQ := Subgroup.zpowers_le.2 tbw_mem
  have h3 : (3 : ZMod 3) = 0 := by decide
  obtain ⟨h, hh⟩ := hT
  obtain ⟨hG, hHH⟩ := h
  -- `z' = h z h⁻¹`
  obtain ⟨p, hp⟩ : ∃ p : Gmat, p = zH0⁻¹ * (hG * zH0 * hG⁻¹) := ⟨_, rfl⟩
  have hpQ : p ∈ QQ := by
    have h1 : rhoH0 ((⟨zH0, hzH⟩ : H0)⁻¹ * (⟨hG, hHH⟩ * ⟨zH0, hzH⟩ * ⟨hG, hHH⟩⁻¹)) = 1 := by
      rw [map_mul, map_inv, map_mul, map_mul, map_inv, hzρ, hh]
      have e : (-1 : GL (Fin 12) (ZMod 3))⁻¹ = -1 := inv_eq_of_mul_eq_one_right (by simp)
      rw [e]; simp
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
  -- `y = z⁻¹ (q z' q⁻¹) ∈ Z`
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
  obtain ⟨h', hh'⟩ : ∃ h' : H0, h' = ⟨q, QQ_le_H0 hqQ⟩ * ⟨hG, hHH⟩ := ⟨_, rfl⟩
  have hρ' : rhoH0 h' = T := by rw [hh', map_mul, hQker q hqQ, hh, one_mul]
  have hh'G : (h' : Gmat) = q * hG := by rw [hh']; rfl
  have hcz' : (h' : Gmat) * zH0 = zH0 * h' := by rw [hh'G]; exact hcG
  have hy2Q : (h' : Gmat) * h' ∈ QQ := by
    have : h' * h' ∈ rhoH0.ker := by
      rw [MonoidHom.mem_ker, map_mul, hρ', hT2]
    rw [hker] at this
    exact Subgroup.mem_subgroupOf.1 this
  have hy2z : (h' : Gmat) * h' ∈ Subgroup.zpowers tbw := by
    apply h9_coord_zero hy2Q
    have hc := h9_coord_conj hzL hy2Q
    have hcm : zH0⁻¹ * ((h' : Gmat) * h') * zH0 = (h' : Gmat) * h' := by
      rw [hzinv]
      have e : zH0 * (h' : Gmat) = h' * zH0 := hcz'.symm
      calc zH0 * (↑h' * ↑h') * zH0 = (zH0 * ↑h') * (↑h' * zH0) := by group
        _ = (↑h' * zH0) * (↑h' * zH0) := by rw [e]
        _ = ↑h' * (zH0 * ↑h') * zH0 := by group
        _ = ↑h' * (↑h' * zH0) * zH0 := by rw [e]
        _ = (↑h' * ↑h') * (zH0 * zH0) := by group
        _ = ↑h' * ↑h' := by rw [zH0_sq, mul_one]
    rw [hcm, hAz, Matrix.vecMul_neg, Matrix.vecMul_one] at hc
    funext i
    have := congrFun hc i
    simp only [Pi.neg_apply] at this
    simp only [Pi.zero_apply]
    linear_combination 2 * this - (CFSG.Monster.B.Pinned.coord 3 tbq tbw tbM ((h' : Gmat) * h') i) * h3
  refine ⟨h' ^ 3, ?_, ?_, ?_⟩
  · have hρ3 : rhoH0 (h' ^ 3) = T := by
      rw [map_pow, hρ', pow_succ, pow_two, hT2, one_mul]
    have hsq : (h' ^ 3) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      apply Subtype.ext
      rw [Subgroup.coe_pow, Subgroup.coe_pow, pow_two]
      exact h9_cube_one hy2z
    refine orderOf_eq_prime hsq ?_
    intro h1
    rw [h1, map_one] at hρ3
    exact hT1 hρ3.symm
  · rw [map_pow, hρ', pow_succ, pow_two, hT2, one_mul]
  · rw [Subgroup.coe_pow]
    exact ((show Commute (h' : Gmat) zH0 from hcz').pow_left 3).eq

-- raised heartbeat budget: elaboration of large literal certificate data / big `simp`/`decide` normalisation
set_option maxHeartbeats 1600000 in
open CFSG.Monster.B.Pinned in
/-- (group side, leaf; port of `h9_core` from `z` to `t`) Let `z, t ∈ H0` be commuting involutions,
`ρ z = -1`, `ρ t = T ≠ 1`, `g ∈ H0` (ARBITRARY: `g³ ∈ ⟨tbw⟩` is not needed), `T ρ(g) = ρ(g) T`, and
`b = coord (z⁻¹ g⁻¹ z g)`.  The involution found has `ρ x = ρ t` (needed for the `2B` test `mfix (ρ x) ≠ 8`).
If `v (T + 1) = 0` and `b (T - 1) = v (ρ g - 1)` then an involution commutes with `g`.
(Proof: `c_t = t⁻¹ g⁻¹ t g ∈ Q` has coordinate `u = b (T - 1)` — from `z t = t z` — and `u (T+1) = 0`;
take `x₀ = t q₀` with `coord q₀ = -v`, then `g⁻¹ x₀ g = x₀ w`, `w ∈ ⟨tbw⟩`, `x₀² ∈ ⟨tbw⟩`, `w = 1` as
in `h9_core`, finally correct by a power of `tbw` and use `T ≠ 1` for `x ≠ 1`.) -/
theorem h9_core_T (hker : rhoH0.ker = QQ.subgroupOf H0) (t g : H0)
    (ht2 : orderOf t = 2) (hzt : (t : Gmat) * zH0 = zH0 * t) (htρ : rhoH0 t ≠ 1)
    (hcomm : rhoH0 t * rhoH0 g = rhoH0 g * rhoH0 t) (v : Fin 12 → ZMod 3)
    (hv1 : v ᵥ* ((rhoH0 t : Matrix (Fin 12) (Fin 12) (ZMod 3)) + 1) = 0)
    (hv2 : CFSG.Monster.B.Pinned.coord 3 tbq tbw tbM (zH0⁻¹ * ((g : Gmat)⁻¹ * zH0 * g)) ᵥ*
        ((rhoH0 t : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) =
      v ᵥ* ((rhoH0 g : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1)) :
    ∃ x : H0, orderOf x = 2 ∧ rhoH0 x = rhoH0 t ∧ x * g = g * x := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  have hD := tbCommData
  have hzH : zH0 ∈ H0 := zH0_mem bridge_holds
  have hzρ : rhoH0 ⟨zH0, hzH⟩ = -1 := hzρ_bridge
  have hQker : ∀ (q : Gmat) (hq : q ∈ QQ), rhoH0 ⟨q, QQ_le_H0 hq⟩ = 1 := by
    intro q hq
    have : (⟨q, QQ_le_H0 hq⟩ : H0) ∈ rhoH0.ker := by
      rw [hker]; exact Subgroup.mem_subgroupOf.2 hq
    exact MonoidHom.mem_ker.1 this
  have hcommT : (rhoH0 g)⁻¹ * rhoH0 t * rhoH0 g = rhoH0 t := by
    rw [mul_assoc, hcomm, inv_mul_cancel_left]
  have hcommT' : (rhoH0 t)⁻¹ * ((rhoH0 g)⁻¹ * rhoH0 t * rhoH0 g) = 1 := by
    rw [hcommT, inv_mul_cancel]
  have ht2' : t * t = 1 := by
    have := pow_orderOf_eq_one t
    rw [ht2, pow_two] at this; exact this
  have hT2 : rhoH0 t * rhoH0 t = 1 := by rw [← map_mul, ht2', map_one]
  have ht2G : (t : Gmat) * t = 1 := by
    have := congrArg Subtype.val ht2'; simpa using this
  obtain ⟨t, htH⟩ := t
  obtain ⟨g, hgH⟩ := g
  have htL : t ∈ tbL := htH.1
  have hgL : g ∈ tbL := hgH.1
  have hzL : zH0 ∈ tbL := hzH.1
  have hzt : t * zH0 = zH0 * t := hzt
  have ht2G : t * t = 1 := ht2G
  have htinv : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht2G
  have hzp_le : Subgroup.zpowers tbw ≤ QQ := Subgroup.zpowers_le.2 tbw_mem
  have hAdef : CommData.actMat 3 tbq tbw tbM g =
      (((rhoH0 ⟨g, hgH⟩ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3))) :=
    (coe_rhoL ⟨g, hgL⟩).symm
  have hTdef : CommData.actMat 3 tbq tbw tbM t =
      (((rhoH0 ⟨t, htH⟩ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3))) :=
    (coe_rhoL ⟨t, htL⟩).symm
  have hAz : CommData.actMat 3 tbq tbw tbM zH0 = -1 := by
    have h0 : CommData.actMat 3 tbq tbw tbM zH0 =
        (((rhoH0 ⟨zH0, hzH⟩ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3))) :=
      (coe_rhoL ⟨zH0, hzL⟩).symm
    rw [h0, hzρ, Units.val_neg, Units.val_one]
  rw [← hAdef] at hv2
  rw [← hTdef] at hv1 hv2
  set A := CommData.actMat 3 tbq tbw tbM g with hA
  set T := CommData.actMat 3 tbq tbw tbM t with hT
  -- cocycles
  obtain ⟨c, hc⟩ : ∃ c : Gmat, c = t⁻¹ * (g⁻¹ * t * g) := ⟨_, rfl⟩
  have hcQ : c ∈ QQ := by
    have h1 : rhoH0 ((⟨t, htH⟩ : H0)⁻¹ * ((⟨g, hgH⟩ : H0)⁻¹ * ⟨t, htH⟩ * ⟨g, hgH⟩)) = 1 := by
      simp only [map_mul, map_inv]; exact hcommT'
    have h2 : ((⟨t, htH⟩ : H0)⁻¹ * ((⟨g, hgH⟩ : H0)⁻¹ * ⟨t, htH⟩ * ⟨g, hgH⟩)) ∈
        QQ.subgroupOf H0 := by
      rw [← hker]; exact MonoidHom.mem_ker.2 h1
    rw [hc]; exact Subgroup.mem_subgroupOf.1 h2
  obtain ⟨cz, hcz⟩ : ∃ cz : Gmat, cz = zH0⁻¹ * (g⁻¹ * zH0 * g) := ⟨_, rfl⟩
  have hczQ : cz ∈ QQ := by
    have h1 : rhoH0 ((⟨zH0, hzH⟩ : H0)⁻¹ * ((⟨g, hgH⟩ : H0)⁻¹ * ⟨zH0, hzH⟩ * ⟨g, hgH⟩)) = 1 := by
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, hzρ]
      have h : (-1 : GL (Fin 12) (ZMod 3))⁻¹ = -1 := inv_eq_of_mul_eq_one_right (by simp)
      rw [h]; simp [mul_neg, neg_mul]
    have h2 : ((⟨zH0, hzH⟩ : H0)⁻¹ * ((⟨g, hgH⟩ : H0)⁻¹ * ⟨zH0, hzH⟩ * ⟨g, hgH⟩)) ∈
        QQ.subgroupOf H0 := by
      rw [← hker]; exact MonoidHom.mem_ker.2 h1
    rw [hcz]; exact Subgroup.mem_subgroupOf.1 h2
  have e1 : g⁻¹ * t * g = t * c := by rw [hc]; group
  have e1z : g⁻¹ * zH0 * g = zH0 * cz := by rw [hcz]; group
  have E0 : (t⁻¹ * cz * t) * c = (zH0⁻¹ * c * zH0) * cz := by
    have h1 : g⁻¹ * (zH0 * t) * g = g⁻¹ * (t * zH0) * g := by rw [hzt]
    have h2 : g⁻¹ * (zH0 * t) * g = (zH0 * cz) * (t * c) := by
      rw [← e1z, ← e1]; group
    have h3 : g⁻¹ * (t * zH0) * g = (t * c) * (zH0 * cz) := by
      rw [← e1z, ← e1]; group
    rw [h2, h3] at h1
    have h4 : zH0 * t * ((t⁻¹ * cz * t) * c) = zH0 * t * ((zH0⁻¹ * c * zH0) * cz) := by
      calc zH0 * t * ((t⁻¹ * cz * t) * c) = (zH0 * cz) * (t * c) := by group
        _ = (t * c) * (zH0 * cz) := h1
        _ = t * zH0 * ((zH0⁻¹ * c * zH0) * cz) := by group
        _ = zH0 * t * ((zH0⁻¹ * c * zH0) * cz) := by rw [hzt]
    exact mul_left_cancel h4
  have hAq : ∀ q ∈ QQ, CFSG.Monster.B.Pinned.coord 3 tbq tbw tbM (g⁻¹ * q * g) =
      CFSG.Monster.B.Pinned.coord 3 tbq tbw tbM q ᵥ* A := fun q hq => h9_coord_conj hgL hq
  obtain ⟨u, hu0⟩ : ∃ u, u = CFSG.Monster.B.Pinned.coord 3 tbq tbw tbM c := ⟨_, rfl⟩
  obtain ⟨b, hb0⟩ : ∃ b, b = CFSG.Monster.B.Pinned.coord 3 tbq tbw tbM cz := ⟨_, rfl⟩
  have htc : t⁻¹ * cz * t ∈ QQ := tbL_conj t htL cz hczQ
  have hzc : zH0⁻¹ * c * zH0 ∈ QQ := tbL_conj zH0 hzL c hcQ
  have hE : b ᵥ* T + u = -u + b := by
    have h := congrArg (CFSG.Monster.B.Pinned.coord 3 tbq tbw tbM) E0
    rw [hD.coord_mul htc hcQ, hD.coord_mul hzc hczQ, h9_coord_conj htL hczQ,
      h9_coord_conj hzL hcQ, hAz, Matrix.vecMul_neg, Matrix.vecMul_one, ← hu0, ← hb0] at h
    exact h
  have hbT : b ᵥ* (T - 1) = u := by
    rw [Matrix.vecMul_sub, Matrix.vecMul_one]
    funext i
    have := congrFun hE i
    simp only [Pi.add_apply, Pi.neg_apply] at this
    have h3 : (3 : ZMod 3) = 0 := by decide
    simp only [Pi.sub_apply]
    linear_combination (1 : ZMod 3) * this + (-u i) * h3
  have hcz_b : CFSG.Monster.B.Pinned.coord 3 tbq tbw tbM (zH0⁻¹ * (g⁻¹ * zH0 * g)) = b := by
    rw [hb0, hcz]
  rw [hcz_b, hbT] at hv2
  have hu' : u = v ᵥ* A - v := by
    rw [hv2, Matrix.vecMul_sub, Matrix.vecMul_one]
  have hvT : v ᵥ* T = -v := by
    rw [Matrix.vecMul_add, Matrix.vecMul_one] at hv1
    exact eq_neg_of_add_eq_zero_left hv1
  obtain ⟨q0, hq0Q, hq0c⟩ : ∃ q0 : Gmat, q0 ∈ QQ ∧
      CFSG.Monster.B.Pinned.coord 3 tbq tbw tbM q0 = -v := by
    obtain ⟨q0', hq0'⟩ := hD.coordHom_surjective (Multiplicative.ofAdd (-v))
    exact ⟨q0', q0'.2, Multiplicative.ofAdd.injective (by rw [← CommData.coordHom_apply]; exact hq0')⟩
  have hqgQ : g⁻¹ * q0 * g ∈ QQ := tbL_conj g hgL q0 hq0Q
  have hqgc : CFSG.Monster.B.Pinned.coord 3 tbq tbw tbM (g⁻¹ * q0 * g) = (-v) ᵥ* A := by
    rw [hAq q0 hq0Q, hq0c]
  obtain ⟨w, hw⟩ : ∃ w : Gmat, w = q0⁻¹ * (c * (g⁻¹ * q0 * g)) := ⟨_, rfl⟩
  have hwQ : w ∈ QQ := by rw [hw]; exact QQ.mul_mem (QQ.inv_mem hq0Q) (QQ.mul_mem hcQ hqgQ)
  have hw0 : CFSG.Monster.B.Pinned.coord 3 tbq tbw tbM w = 0 := by
    rw [hw, hD.coord_mul (QQ.inv_mem hq0Q) (QQ.mul_mem hcQ hqgQ), hD.coord_inv hq0Q,
      hD.coord_mul hcQ hqgQ, hqgc, hq0c, ← hu0, hu', Matrix.neg_vecMul]
    abel
  have hwz : w ∈ Subgroup.zpowers tbw := h9_coord_zero hwQ hw0
  obtain ⟨x0, hx0⟩ : ∃ x0 : Gmat, x0 = t * q0 := ⟨_, rfl⟩
  have e5 : g⁻¹ * x0 * g = x0 * w := by
    calc g⁻¹ * x0 * g = (g⁻¹ * t * g) * (g⁻¹ * q0 * g) := by rw [hx0]; group
      _ = t * c * (g⁻¹ * q0 * g) := by rw [e1]
      _ = t * (q0 * (q0⁻¹ * (c * (g⁻¹ * q0 * g)))) := by group
      _ = x0 * w := by rw [hx0, hw]; simp only [mul_assoc]
  have hpQ : t⁻¹ * q0 * t ∈ QQ := tbL_conj t htL q0 hq0Q
  have hpc : CFSG.Monster.B.Pinned.coord 3 tbq tbw tbM (t⁻¹ * q0 * t) = v := by
    rw [h9_coord_conj htL hq0Q, hq0c, Matrix.neg_vecMul, hvT, neg_neg]
  have hm : x0 * x0 ∈ Subgroup.zpowers tbw := by
    have h0 : CFSG.Monster.B.Pinned.coord 3 tbq tbw tbM (t⁻¹ * q0 * t * q0) = 0 := by
      rw [hD.coord_mul hpQ hq0Q, hpc, hq0c]; abel
    have := h9_coord_zero (QQ.mul_mem hpQ hq0Q) h0
    rw [htinv] at this
    rw [hx0]
    simpa only [mul_assoc] using this
  have hgm : g⁻¹ * (x0 * x0) * g = x0 * x0 := by
    have h := h9_comm_zp hgH hm
    rw [mul_assoc, ← h, inv_mul_cancel_left]
  have hx0w : x0 * w = w * x0 := by
    have h1 : t * w = w * t := h9_comm_zp htH hwz
    have h2 : q0 * w = w * q0 := hD.commute_of_mem hq0Q hwz
    rw [hx0, mul_assoc, h2, ← mul_assoc, h1, mul_assoc]
  have hww : w * w = 1 := by
    have h1 : g⁻¹ * (x0 * x0) * g = x0 * x0 * (w * w) := by
      calc g⁻¹ * (x0 * x0) * g = (g⁻¹ * x0 * g) * (g⁻¹ * x0 * g) := by group
        _ = x0 * w * (x0 * w) := by rw [e5]
        _ = x0 * (w * x0) * w := by group
        _ = x0 * (x0 * w) * w := by rw [hx0w]
        _ = x0 * x0 * (w * w) := by group
    rw [hgm] at h1
    exact mul_left_cancel (a := x0 * x0) (h1.symm.trans (mul_one _).symm)
  have hw1 : w = 1 := by
    have h3 := h9_cube_one hwz
    calc w = w * (w * w) := by rw [hww, mul_one]
      _ = w ^ 3 := by simp [pow_succ, mul_assoc]
      _ = 1 := h3
  have hgx0 : g⁻¹ * x0 * g = x0 := by rw [e5, hw1, mul_one]
  have hcomm0 : x0 * g = g * x0 := by
    calc x0 * g = g * (g⁻¹ * x0 * g) := by group
      _ = g * x0 := by rw [hgx0]
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hm
  obtain ⟨s, hs⟩ : ∃ s : Gmat, s = tbw ^ k := ⟨_, rfl⟩
  have hsz : s ∈ Subgroup.zpowers tbw := Subgroup.mem_zpowers_iff.2 ⟨k, hs.symm⟩
  have hxs : x0 * s = s * x0 := by
    have h1 : t * s = s * t := h9_comm_zp htH hsz
    have h2 : q0 * s = s * q0 := hD.commute_of_mem hq0Q hsz
    rw [hx0, mul_assoc, h2, ← mul_assoc, h1, mul_assoc]
  have hxx : x0 * x0 = s := by rw [hs]; exact hk.symm
  have hxH : x0 * s ∈ H0 := by
    rw [hx0]; exact H0.mul_mem (H0.mul_mem htH (QQ_le_H0 hq0Q)) (QQ_le_H0 (hzp_le hsz))
  have hxρ : rhoH0 ⟨x0 * s, hxH⟩ = rhoH0 ⟨t, htH⟩ := by
    have : (⟨x0 * s, hxH⟩ : H0) = ⟨t, htH⟩ * (⟨q0, QQ_le_H0 hq0Q⟩ * ⟨s, QQ_le_H0 (hzp_le hsz)⟩) := by
      apply Subtype.ext; show x0 * s = t * (q0 * s); rw [hx0, mul_assoc]
    rw [this, map_mul, map_mul, hQker q0 hq0Q, hQker s (hzp_le hsz), mul_one, mul_one]
  refine ⟨⟨x0 * s, hxH⟩, ?_, hxρ, Subtype.ext ?_⟩
  · rw [Subgroup.orderOf_mk (H := H0) (x0 * s) hxH]
    have hsq : (x0 * s) ^ 2 = 1 := by
      have h3 := h9_cube_one hsz
      calc (x0 * s) ^ 2 = x0 * x0 * (s * s) := by
            rw [pow_two]
            calc x0 * s * (x0 * s) = x0 * (s * x0) * s := by group
              _ = x0 * (x0 * s) * s := by rw [hxs]
              _ = x0 * x0 * (s * s) := by group
        _ = s ^ 3 := by rw [hxx]; simp [pow_succ, mul_assoc]
        _ = 1 := h3
    refine orderOf_eq_prime hsq ?_
    intro h1
    have : (⟨x0 * s, hxH⟩ : H0) = 1 := Subtype.ext h1
    rw [this, map_one] at hxρ
    exact htρ hxρ.symm
  · have hgs : g * s = s * g := h9_comm_zp hgH hsz
    show x0 * s * g = g * (x0 * s)
    calc x0 * s * g = x0 * (s * g) := mul_assoc _ _ _
      _ = x0 * (g * s) := by rw [hgs]
      _ = x0 * g * s := (mul_assoc _ _ _).symm
      _ = g * x0 * s := by rw [hcomm0]
      _ = g * (x0 * s) := mul_assoc _ _ _

open CFSG.Monster.B.Pinned in
/-- (group side, glue; provable from `exists_invol_lift_comm`, `h9_core_T`) `H9Cover (ρ g)` gives an
involution commuting with `g`: put `b = coord (z⁻¹ g⁻¹ z g)`; `b (1 + A + A²) = 0` is the cocycle
identity of `h9_core` (`hs`); choose `T, v` from the cover and lift `T`. -/
theorem h9_of_cover (hker : rhoH0.ker = QQ.subgroupOf H0) (g : H0)
    (h3 : (g : Gmat) ^ 3 ∈ Subgroup.zpowers tbw) (hcov : H9Cover (rhoH0 g)) :
    ∃ x : Gmat, orderOf x = 2 ∧ x * (g : Gmat) = (g : Gmat) * x := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  have hD := tbCommData
  have hzH : zH0 ∈ H0 := zH0_mem bridge_holds
  have hzρ : rhoH0 ⟨zH0, hzH⟩ = -1 := hzρ_bridge
  have hzL : zH0 ∈ tbL := hzH.1
  have hzp_le : Subgroup.zpowers tbw ≤ QQ := Subgroup.zpowers_le.2 tbw_mem
  obtain ⟨g, hgH⟩ := g
  have hgL : g ∈ tbL := hgH.1
  have hg3 : g ^ 3 ∈ Subgroup.zpowers tbw := h3
  obtain ⟨c, hc⟩ : ∃ c : Gmat, c = zH0⁻¹ * (g⁻¹ * zH0 * g) := ⟨_, rfl⟩
  have hcQ : c ∈ QQ := by
    have h1 : rhoH0 ((⟨zH0, hzH⟩ : H0)⁻¹ * ((⟨g, hgH⟩ : H0)⁻¹ * ⟨zH0, hzH⟩ * ⟨g, hgH⟩)) = 1 := by
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, hzρ]
      have h : (-1 : GL (Fin 12) (ZMod 3))⁻¹ = -1 := inv_eq_of_mul_eq_one_right (by simp)
      rw [h]; simp [mul_neg, neg_mul]
    have h2 : ((⟨zH0, hzH⟩ : H0)⁻¹ * ((⟨g, hgH⟩ : H0)⁻¹ * ⟨zH0, hzH⟩ * ⟨g, hgH⟩)) ∈
        QQ.subgroupOf H0 := by
      rw [← hker]; exact MonoidHom.mem_ker.2 h1
    rw [hc]; exact Subgroup.mem_subgroupOf.1 h2
  have e1 : g⁻¹ * zH0 * g = zH0 * c := by rw [hc]; group
  obtain ⟨c1, hc1⟩ : ∃ c1 : Gmat, c1 = g⁻¹ * c * g := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c2 : Gmat, c2 = g⁻¹ * c1 * g := ⟨_, rfl⟩
  have hc1Q : c1 ∈ QQ := by rw [hc1]; exact tbL_conj g hgL c hcQ
  have hc2Q : c2 ∈ QQ := by rw [hc2]; exact tbL_conj g hgL c1 hc1Q
  have e2 : g⁻¹ * (g⁻¹ * zH0 * g) * g = zH0 * c * c1 := by
    calc g⁻¹ * (g⁻¹ * zH0 * g) * g = g⁻¹ * (zH0 * c) * g := by rw [e1]
      _ = (g⁻¹ * zH0 * g) * (g⁻¹ * c * g) := by group
      _ = zH0 * c * c1 := by rw [e1, ← hc1]
  have e3 : g⁻¹ * (g⁻¹ * (g⁻¹ * zH0 * g) * g) * g = zH0 * (c * c1 * c2) := by
    calc _ = g⁻¹ * (zH0 * c * c1) * g := by rw [e2]
      _ = (g⁻¹ * zH0 * g) * (g⁻¹ * c * g) * (g⁻¹ * c1 * g) := by group
      _ = zH0 * (c * c1 * c2) := by rw [e1, ← hc1, ← hc2]; group
  have e4 : g⁻¹ * (g⁻¹ * (g⁻¹ * zH0 * g) * g) * g = zH0 := by
    have hT : g ^ 3 = g * g * g := by rw [pow_succ, pow_succ, pow_one]
    have hcm : zH0 * (g * g * g) = (g * g * g) * zH0 := by rw [← hT]; exact h9_comm_zp hzH hg3
    calc g⁻¹ * (g⁻¹ * (g⁻¹ * zH0 * g) * g) * g = (g * g * g)⁻¹ * (zH0 * (g * g * g)) := by group
      _ = zH0 := by rw [hcm, inv_mul_cancel_left]
  have hprod : c * c1 * c2 = 1 :=
    mul_left_cancel (a := zH0) ((e3.symm.trans e4).trans (mul_one zH0).symm)
  have hAdef : CommData.actMat 3 tbq tbw tbM g =
      (((rhoH0 ⟨g, hgH⟩ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3))) :=
    (coe_rhoL ⟨g, hgL⟩).symm
  set A := CommData.actMat 3 tbq tbw tbM g with hA
  have hAq : ∀ q ∈ QQ, CFSG.Monster.B.Pinned.coord 3 tbq tbw tbM (g⁻¹ * q * g) =
      CFSG.Monster.B.Pinned.coord 3 tbq tbw tbM q ᵥ* A := fun q hq => h9_coord_conj hgL hq
  have hcc1 : CFSG.Monster.B.Pinned.coord 3 tbq tbw tbM c1 =
      CFSG.Monster.B.Pinned.coord 3 tbq tbw tbM c ᵥ* A := by rw [hc1]; exact hAq c hcQ
  have hcc2 : CFSG.Monster.B.Pinned.coord 3 tbq tbw tbM c2 =
      CFSG.Monster.B.Pinned.coord 3 tbq tbw tbM c1 ᵥ* A := by rw [hc2]; exact hAq c1 hc1Q
  obtain ⟨u, hu0⟩ : ∃ u, u = CFSG.Monster.B.Pinned.coord 3 tbq tbw tbM c := ⟨_, rfl⟩
  have hs : u + u ᵥ* A + (u ᵥ* A) ᵥ* A = 0 := by
    have h := congrArg (CFSG.Monster.B.Pinned.coord 3 tbq tbw tbM) hprod
    rw [hD.coord_mul (QQ.mul_mem hcQ hc1Q) hc2Q, hD.coord_mul hcQ hc1Q, hD.coord_one,
      hcc2, hcc1, ← hu0] at h
    exact h
  have hb : u ᵥ* (1 + A + A ^ 2) = 0 := by
    rw [Matrix.vecMul_add, Matrix.vecMul_add, Matrix.vecMul_one, pow_two,
      ← Matrix.vecMul_vecMul]
    exact hs
  rw [hAdef] at hb
  obtain ⟨T, hT, hT2, hT1, hTA, v, hv1, hv2⟩ := hcov u hb
  obtain ⟨t, ht2, htρ, htz⟩ := exists_invol_lift_comm hker T hT hT2 hT1
  have hcz : CFSG.Monster.B.Pinned.coord 3 tbq tbw tbM
      (zH0⁻¹ * (((⟨g, hgH⟩ : H0) : Gmat)⁻¹ * zH0 * ((⟨g, hgH⟩ : H0) : Gmat))) = u := by
    rw [hu0, hc]
  obtain ⟨x, hx2, -, hxg⟩ := h9_core_T hker t ⟨g, hgH⟩ ht2 htz (by rw [htρ]; exact hT1)
    (by rw [htρ]; exact hTA) v (by rw [htρ]; exact hv1) (by rw [htρ, hcz]; exact hv2)
  exact ⟨x, by rw [Subgroup.orderOf_coe]; exact hx2, congrArg Subtype.val hxg⟩

/-! ### Linear-algebra / data side -/

/-- conjugation invariance of the cover predicate. -/
theorem H9Cover.conj {A C : GL (Fin 12) (ZMod 3)} (hC : C ∈ rhoH0.range) (h : H9Cover A) :
    H9Cover (C⁻¹ * A * C) := by
  intro b hb
  obtain ⟨Cm, hCm⟩ : ∃ M : Matrix (Fin 12) (Fin 12) (ZMod 3), M = (C : Matrix (Fin 12) (Fin 12) (ZMod 3)) := ⟨_, rfl⟩
  obtain ⟨Ci, hCi'⟩ : ∃ M : Matrix (Fin 12) (Fin 12) (ZMod 3), M = ((C⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) := ⟨_, rfl⟩
  have hCi : Cm * Ci = 1 := by rw [hCm, hCi', ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hiC : Ci * Cm = 1 := by rw [hCm, hCi', ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hL : ∀ (X : Matrix (Fin 12) (Fin 12) (ZMod 3)) (w : Fin 12 → ZMod 3),
      w ᵥ* (Ci * X * Cm) = ((w ᵥ* Ci) ᵥ* X) ᵥ* Cm := by
    intro X w; rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
  have hR : ∀ (X : Matrix (Fin 12) (Fin 12) (ZMod 3)) (w : Fin 12 → ZMod 3),
      (w ᵥ* Cm) ᵥ* (Ci * X * Cm) = (w ᵥ* X) ᵥ* Cm := by
    intro X w
    rw [hL, Matrix.vecMul_vecMul w Cm Ci, hCi, Matrix.vecMul_one]
  have hA' : ((C⁻¹ * A * C : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) =
      Ci * (A : Matrix (Fin 12) (Fin 12) (ZMod 3)) * Cm := by
    rw [Units.val_mul, Units.val_mul, ← hCi', ← hCm]
  have hS : (1 + ((C⁻¹ * A * C : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) +
      ((C⁻¹ * A * C : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) ^ 2) =
      Ci * (1 + (A : Matrix (Fin 12) (Fin 12) (ZMod 3)) +
        (A : Matrix (Fin 12) (Fin 12) (ZMod 3)) ^ 2) * Cm := by
    rw [hA', pow_two]
    have : Ci * (A : Matrix (Fin 12) (Fin 12) (ZMod 3)) * Cm * (Ci * (A : Matrix (Fin 12) (Fin 12) (ZMod 3)) * Cm)
        = Ci * ((A : Matrix (Fin 12) (Fin 12) (ZMod 3)) * (A : Matrix (Fin 12) (Fin 12) (ZMod 3))) * Cm := by
      calc _ = Ci * (A : Matrix (Fin 12) (Fin 12) (ZMod 3)) * (Cm * Ci) * (A : Matrix (Fin 12) (Fin 12) (ZMod 3)) * Cm := by
            simp only [mul_assoc]
        _ = _ := by rw [hCi]; simp only [mul_assoc, mul_one]
    rw [this]
    simp only [mul_add, add_mul, mul_one, hiC, mul_assoc, pow_two]
  have hb' : (b ᵥ* Ci) ᵥ* (1 + (A : Matrix (Fin 12) (Fin 12) (ZMod 3)) +
      (A : Matrix (Fin 12) (Fin 12) (ZMod 3)) ^ 2) = 0 := by
    rw [hS, hL] at hb
    have := congrArg (fun w => w ᵥ* Ci) hb
    simp only [Matrix.zero_vecMul] at this
    rw [Matrix.vecMul_vecMul _ Cm Ci, hCi, Matrix.vecMul_one] at this
    exact this
  obtain ⟨T, hT, hT2, hT1, hTA, v, hv1, hv2⟩ := h (b ᵥ* Ci) hb'
  have hT' : ((C⁻¹ * T * C : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) =
      Ci * (T : Matrix (Fin 12) (Fin 12) (ZMod 3)) * Cm := by
    rw [Units.val_mul, Units.val_mul, ← hCi', ← hCm]
  refine ⟨C⁻¹ * T * C, ?_, ?_, ?_, ?_, v ᵥ* Cm, ?_, ?_⟩
  · exact rhoH0.range.mul_mem (rhoH0.range.mul_mem (rhoH0.range.inv_mem hC) hT) hC
  · calc C⁻¹ * T * C * (C⁻¹ * T * C) = C⁻¹ * (T * T) * C := by group
      _ = 1 := by rw [hT2]; group
  · intro h1
    apply hT1
    calc T = C * (C⁻¹ * T * C) * C⁻¹ := by group
      _ = 1 := by rw [h1]; group
  · calc C⁻¹ * T * C * (C⁻¹ * A * C) = C⁻¹ * (T * A) * C := by group
      _ = C⁻¹ * (A * T) * C := by rw [hTA]
      _ = C⁻¹ * A * C * (C⁻¹ * T * C) := by group
  · rw [hT', show Ci * (T : Matrix (Fin 12) (Fin 12) (ZMod 3)) * Cm + 1 =
        Ci * ((T : Matrix (Fin 12) (Fin 12) (ZMod 3)) + 1) * Cm by
      simp only [mul_add, add_mul, mul_one, hiC, mul_assoc], hR, hv1, Matrix.zero_vecMul]
  · rw [hT', hA', show Ci * (T : Matrix (Fin 12) (Fin 12) (ZMod 3)) * Cm - 1 =
        Ci * ((T : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) * Cm by
      simp only [mul_sub, sub_mul, mul_one, hiC, mul_assoc],
      show Ci * (A : Matrix (Fin 12) (Fin 12) (ZMod 3)) * Cm - 1 =
        Ci * ((A : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) * Cm by
      simp only [mul_sub, sub_mul, mul_one, hiC, mul_assoc], hL, hR, hv2]

/-- Sylow reduction (extracted from `N3.three_elem_pow9`): a `3`-element of `ρ(H0)` is conjugate
(by an element of `ρ(H0)`) into `P̄`. -/
theorem exists_conj_Pbar (a : GL (Fin 12) (ZMod 3)) (ha : a ∈ rhoH0.range) (k : ℕ)
    (hk : orderOf a = 3 ^ k) (hcard3 : (Nat.card rhoH0.range).factorization 3 = 7) :
    ∃ C ∈ rhoH0.range, C⁻¹ * a * C ∈ CFSG.LeanEval.Ore.M3B.N3.Pbar := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hgens := CFSG.LeanEval.Ore.M3B.gen_mem_range
  set R := rhoH0.range with hRdef
  have hPR : CFSG.LeanEval.Ore.M3B.N3.Pbar ≤ R := by
    apply (Subgroup.closure_le R).2
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;>
      exact CFSG.LeanEval.Ore.M3B.N3.Wg_mem R (hgens _ (by simp)) (hgens _ (by simp))
        (hgens _ (by simp)) _
  let P1 : Subgroup R := CFSG.LeanEval.Ore.M3B.N3.Pbar.subgroupOf R
  have hP1card : Nat.card P1 = 3 ^ (Nat.card R).factorization 3 := by
    rw [hcard3, show Nat.card P1 = Nat.card CFSG.LeanEval.Ore.M3B.N3.Pbar from
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPR).toEquiv,
      CFSG.LeanEval.Ore.M3B.N3.card_Pbar]
    norm_num
  let S1 : Sylow 3 R := Sylow.ofCard P1 hP1card
  have hS1 : (S1 : Subgroup R) = P1 := Sylow.coe_ofCard P1 hP1card
  let a' : R := ⟨a, ha⟩
  have ha'o : orderOf a' = 3 ^ k := by rw [← hk]; exact Subgroup.orderOf_mk a ha
  have hpg : IsPGroup 3 (Subgroup.zpowers a') :=
    IsPGroup.of_card (n := k) (by rw [Nat.card_zpowers, ha'o])
  obtain ⟨Q, hQ⟩ := hpg.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq R S1 Q
  have haQ : a' ∈ (Q : Subgroup R) := hQ (Subgroup.mem_zpowers a')
  have : a' ∈ ((g • S1 : Sylow 3 R) : Subgroup R) := by rw [hg]; exact haQ
  have hmem := (CFSG.LeanEval.Ore.M3B.N3.mem_smul_sylow S1 g a').1 this
  rw [hS1] at hmem
  exact ⟨(g : GL (Fin 12) (ZMod 3)), g.2, Subgroup.mem_subgroupOf.1 hmem⟩

/-- (data leaf, `decide`) every non-free element of order dividing `3` of `P̄` satisfies the cover
predicate.  Certificate: 42 `P̄`-classes of non-free order-3 elements (458 elements), each conjugated
(by an explicit word in the generators) to one of two representatives `R₀` (type `2⁶`) and `R₂`
(type `3² 2² 1²`); for each representative a list of involutions `T_j` (words) and a table
`co ∈ 𝔽₃^6 resp. 𝔽₃^4 ↦ (j, v)`. -/
theorem h9_cover_Pbar (x : GL (Fin 12) (ZMod 3)) (hx : x ∈ CFSG.LeanEval.Ore.M3B.N3.Pbar)
    (hx3 : x ^ 3 = 1)
    (hx1 : x ≠ 1)
    (hr : Matrix.rank (((x : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) ^ 2) ≠ 4) : H9Cover x := by
  have hgens := CFSG.LeanEval.Ore.M3B.gen_mem_range
  have h1 : CFSG.LeanEval.Ore.M3B.gen1 ∈ rhoH0.range := hgens _ (by simp)
  have h2 : CFSG.LeanEval.Ore.M3B.gen2 ∈ rhoH0.range := hgens _ (by simp)
  have h3 : CFSG.LeanEval.Ore.M3B.gen3 ∈ rhoH0.range := hgens _ (by simp)
  obtain ⟨Q, hQ, t, ht, hxQ⟩ := CFSG.LeanEval.Ore.M3B.N3.pbar_conj h1 h2 h3 x hx hx3 hx1
  have hc := CFSG.LeanEval.Ore.M3B.N3.cover_wRt h1 h2 h3 t ht
  have := H9Cover.conj (A := CFSG.LeanEval.Ore.M3B.N3.Wg (CFSG.LeanEval.Ore.M3B.N3.wRt t))
    (C := Q⁻¹) (by simpa using rhoH0.range.inv_mem hQ) hc
  rw [hxQ]
  simpa [mul_assoc] using this

/-- rank of `(A-1)²` is conjugation invariant. -/
theorem rank_sq_conj (A C : GL (Fin 12) (ZMod 3)) :
    Matrix.rank ((((C⁻¹ * A * C : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) ^ 2) =
      Matrix.rank (((A : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) ^ 2) := by
  obtain ⟨Cm, hCm⟩ : ∃ M : Matrix (Fin 12) (Fin 12) (ZMod 3), M = (C : Matrix (Fin 12) (Fin 12) (ZMod 3)) := ⟨_, rfl⟩
  obtain ⟨Ci, hCi'⟩ : ∃ M : Matrix (Fin 12) (Fin 12) (ZMod 3), M = ((C⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) := ⟨_, rfl⟩
  have hCi : Cm * Ci = 1 := by rw [hCm, hCi', ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hiC : Ci * Cm = 1 := by rw [hCm, hCi', ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have h1 : ((C⁻¹ * A * C : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1 =
      Ci * ((A : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) * Cm := by
    rw [Units.val_mul, Units.val_mul, ← hCi', ← hCm]
    simp only [mul_sub, sub_mul, mul_one, hiC, mul_assoc]
  have h2 : (Ci * ((A : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) * Cm) ^ 2 =
      Ci * ((A : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) ^ 2 * Cm := by
    rw [pow_two, pow_two]
    calc _ = Ci * ((A : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) * (Cm * Ci) *
          ((A : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) * Cm := by simp only [mul_assoc]
      _ = _ := by rw [hCi]; simp only [mul_assoc, mul_one]
  have hu1 : IsUnit Cm.det := hCm ▸ Matrix.isUnits_det_units C
  have hu2 : IsUnit Ci.det := hCi' ▸ Matrix.isUnits_det_units C⁻¹
  rw [h1, h2, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hu1,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ hu2]

/-- Cover property `H9Cover A` for every nontrivial order-3 `A ∈ ρ(H0)` of non-free Jordan type (`rk
(A-1)² ≠ 4`), proved from the Sylow reduction to `P̄` and the decided class certificates
(`h9_cover_Pbar`). -/
theorem h9_cover_of_nonfree (hcard3 : (Nat.card rhoH0.range).factorization 3 = 7)
    (A : GL (Fin 12) (ZMod 3)) (hA : A ∈ rhoH0.range) (hA3 : A ^ 3 = 1) (hA1 : A ≠ 1)
    (hr : Matrix.rank (((A : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) ^ 2) ≠ 4) : H9Cover A := by
  have hk : orderOf A = 3 ^ (if A = 1 then 0 else 1) := by
    split_ifs with h
    · simp [h]
    · rw [pow_one]; exact orderOf_eq_prime hA3 h
  obtain ⟨C, hC, hCP⟩ := exists_conj_Pbar A hA _ hk hcard3
  have hP3 : (C⁻¹ * A * C) ^ 3 = 1 := by
    have : (C⁻¹ * A * C) ^ 3 = C⁻¹ * A ^ 3 * C := by
      have := conj_pow (a := C⁻¹) (b := A) (i := 3)
      simpa using this
    rw [this, hA3]; group
  have h1 := h9_cover_Pbar _ hCP hP3
    (fun h => hA1 (by
      have := congrArg (fun y => C * y * C⁻¹) (show C⁻¹ * A * C = 1 from h)
      simpa [mul_assoc] using this)) (by rwa [rank_sq_conj])
  have h2 := H9Cover.conj (A := C⁻¹ * A * C) (C := C⁻¹) (by simpa using rhoH0.range.inv_mem hC) h1
  simpa [mul_assoc] using h2

/-- **the non-free case of `H9even`**. -/
theorem h9_nonfree : ∀ g : H0, orderOf g = 9 → (g : Gmat) ^ 3 ∈ Subgroup.zpowers tbw →
    ¬ FreeJordan g → ∃ x : Gmat, orderOf x = 2 ∧ x * (g : Gmat) = (g : Gmat) * x := by
  intro g hg h3 hnf
  have hker := h9_hker
  have hcard3 : (Nat.card rhoH0.range).factorization 3 = 7 := by
    have := card_rhoH0_range
    rw [CFSG.LeanEval.Ore.M3B.card_rhoH0_range]
    have e : 2 * 448345497600 = 3 ^ 7 * 410009600 := by norm_num
    rw [e, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
  have hA3 : (rhoH0 g) ^ 3 = 1 := by
    have hq : (g ^ 3 : H0) ∈ rhoH0.ker := by
      rw [hker]
      exact Subgroup.mem_subgroupOf.2
        ((Subgroup.zpowers_le.2 tbw_mem) (by simpa using h3))
    rw [MonoidHom.mem_ker, map_pow] at hq
    exact hq
  have hA1 : rhoH0 g ≠ 1 := by
    intro h1
    have hq : (g : Gmat) ∈ QQ := by
      have : g ∈ rhoH0.ker := h1
      rw [hker] at this
      exact this
    have h93 : (g : Gmat) ^ 3 = 1 := QQ_pow3 _ hq
    have : g ^ 3 = 1 := Subtype.ext h93
    have := orderOf_dvd_of_pow_eq_one this
    rw [hg] at this
    omega
  refine h9_of_cover hker g h3 (h9_cover_of_nonfree hcard3 _ ⟨g, rfl⟩ hA3 hA1 ?_)
  intro h
  exact hnf h

/-- `H9even` (`L3B/X9Inst.lean`). -/
theorem leaf_H9even : H9even := by
  intro g hg ho h3
  have ho' : orderOf (⟨g, hg⟩ : H0) = 9 := by
    rw [Subgroup.orderOf_mk (H := H0) g hg]; exact ho
  by_cases hFJ : FreeJordan ⟨g, hg⟩
  · exact h9_free h9_hker ⟨g, hg⟩ ho' h3 hFJ
  · exact h9_nonfree ⟨g, hg⟩ ho' h3 hFJ

end CFSG.LeanEval.Ore.M
