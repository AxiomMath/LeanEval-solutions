module

public import LeanEval.Ore.Sporadic.B5B.CoverGmat
public import LeanEval.Ore.Sporadic.B5B.Parts
public import LeanEval.Ore.Sporadic.MLoc.L5B.Bridge
public import LeanEval.Ore.Sporadic.MLoc.L5B.Witness
public import CFSG.HardMathSupport.Dickson.I271.SporGenR3Aux.TabBFive

/-!
# B5B-1: assembly of the `b = 1` case of `hodd5B` from the `Gmat` model

B5B-1 definitions: `FiveLift`, `Witness`, and `gz_comm_of_pow`.  (`hodd5B_core`: an element `g` of `C_B(zFive)` of order `2^a·5` (`a ≥ 1`) with `zFive ∈ ⟨g⟩` is a
commutator, given the lifting statement `FiveLift` (a lift of `zFive` is `Gmat`-conjugate to a power of
`gz`) and the `Gmat`-level witnesses `Witness`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.C5B.B5B

open CFSG.Monster CFSG.Monster.AxisCount CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Open CFSG.Monster.Generated CFSG.LeanEval.Ore.M.NonReal CFSG.Monster.Tri
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.Blueprint CFSG.Monster.B
  CFSG.LeanEval.Ore.BM
open CFSG.LeanEval.Ore.M.C5B CFSG.LeanEval.Ore.M.C5B.Gmat CFSG.LeanEval.Ore.M.L5B
open CFSG.Monster.B.Pinned (zFive)

attribute [local instance] commutatorElement

/-- a lift of `zFive` to `C(tGmat)` is `Gmat`-conjugate to a power of `gz` -/
@[expose] def FiveLift : Prop :=
  ∀ (y : Gmat) (hy : y ∈ cent tGmat), orderOf y = 5 → π5 ⟨y, hy⟩ ∈ Subgroup.zpowers zFive →
    ∃ (m : Gmat) (j : ℕ), ¬ 5 ∣ j ∧ m * y * m⁻¹ = gz ^ j

/-- the `Gmat`-level commutator witnesses -/
@[expose] def Witness : Prop :=
  ∀ k, 1 ≤ k → k < 13 → ∀ j, 1 ≤ j → j < 5 → ∃ α β : Gmat,
    α * gw Id.c5_vpp = gw Id.c5_vpp * α ∧ β * gw Id.c5_vpp = gw Id.c5_vpp * β ∧
    (⁅α, β⁆ = gz ^ j * repGm k ∨ ⁅α, β⁆ = gz ^ j * repGm k * gw Id.c5_vpp)

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 4000000

/-- If `gz ^ j` commutes with `X` with `5 ∤ j`, then `gz` commutes with `X`. -/
theorem gz_comm_of_pow {X : Gmat} {j : ℕ} (hj : ¬ 5 ∣ j) (h : gz ^ j * X = X * gz ^ j) :
    gz * X = X * gz := by
  have hcop : Nat.Coprime j 5 := (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 hj))
  obtain ⟨m, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop (by norm_num : 1 < 5)
  have e : gz = (gz ^ j) ^ m := by
    rw [← pow_mul, pow_eq_pow_mod _ gz_pow5, hm.2, pow_one]
  have hc : Commute (gz ^ j) X := h
  rw [e]
  exact (hc.pow_left m).eq

/-- adapter: `FiveLift` from 401955e9's `five_lift_conj` (with `x = xFiveB`) and `gz ~ x` -/
theorem fiveLift_of_conj (x : Gmat) (hgx : IsConj gz x)
    (h : ∀ (y : Gmat) (hy : y ∈ cent tGmat), orderOf y = 5 →
      π5 ⟨y, hy⟩ ∈ Subgroup.zpowers zFive → ∃ j : ℕ, IsConj y (x ^ j)) : FiveLift := by
  intro y hy h5 hB
  obtain ⟨j, hj⟩ := h y hy h5 hB
  obtain ⟨d, hd⟩ := isConj_iff.1 hj
  obtain ⟨e, he⟩ := isConj_iff.1 hgx
  have hxj : x ^ j = e * gz ^ j * e⁻¹ := by rw [← he]; simp [conj_pow]
  have hdy : (e⁻¹ * d) * y * (e⁻¹ * d)⁻¹ = gz ^ j := by
    calc (e⁻¹ * d) * y * (e⁻¹ * d)⁻¹ = e⁻¹ * (d * y * d⁻¹) * e := by group
      _ = e⁻¹ * (x ^ j) * e := by rw [hd]
      _ = gz ^ j := by rw [hxj]; group
  refine ⟨e⁻¹ * d, j, ?_, hdy⟩
  intro h5j
  obtain ⟨t, rfl⟩ := h5j
  have h1 : gz ^ (5 * t) = 1 := by rw [pow_mul, gz_pow5, one_pow]
  rw [h1] at hdy
  have : y = 1 := by
    have h2 : (e⁻¹ * d) * y * (e⁻¹ * d)⁻¹ = 1 := hdy
    calc y = (e⁻¹ * d)⁻¹ * ((e⁻¹ * d) * y * (e⁻¹ * d)⁻¹) * (e⁻¹ * d) := by group
      _ = 1 := by rw [h2]; group
  rw [this, orderOf_one] at h5
  omega

end CFSG.LeanEval.Ore.M.C5B.B5B
