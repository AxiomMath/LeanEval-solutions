module

public import LeanEval.Ore.Sporadic.ThM.Excl
public import CFSG.Sporadic.Th.Max3.Packet

/-!
# Th, Ore: exclusion through the square

For `g ∈ M` with `g² ∈ Q`: an element `w ∈ M` with `w g² w⁻¹ ∉ {g², g² z}` has no lift `w q` (`q ∈ Q`)
commuting with `g`, because `[Q,Q] = ⟨z⟩` and `z` is central in `M`.  This replaces the 512-case
mask of `excl_of_nf` by two matrix inequalities.
-/

public section

namespace CFSG.LeanEval.Ore.ThM

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1000000
open scoped commutatorElement

open CFSG.Sporadic.Th CFSG.Sporadic.Th.Max3 CFSG.Sporadic.Th.Native CFSG.Sporadic.Th.Max3.AltQuot

theorem z_central_M {m : J} (hm : m ∈ M) : m * z = z * m := by
  have h1 : m ∈ Subgroup.centralizer ({a} : Set J) := centralizer_a_eq_M_kernel.symm ▸ hm
  have h2 := Subgroup.mem_centralizer_singleton_iff.1 h1
  rwa [z_eq_a]

theorem comm_Q_eq_one_or_z (q s : J) (hq : q ∈ Q) (hs : s ∈ Q) :
    q * s * q⁻¹ * s⁻¹ = 1 ∨ q * s * q⁻¹ * s⁻¹ = z := by
  have h0 : (⁅(⟨q, hq⟩ : ↥Q), (⟨s, hs⟩ : ↥Q)⁆ : ↥Q) ∈
      (⁅(⊤ : Subgroup ↥Q), (⊤ : Subgroup ↥Q)⁆ : Subgroup ↥Q) :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have h1 : (⁅(⟨q, hq⟩ : ↥Q), (⟨s, hs⟩ : ↥Q)⁆ : ↥Q) ∈ commutator ↥Q := h0
  rw [commutator_Q_zP, Subgroup.mem_subgroupOf] at h1
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 h1
  have hc : zP ^ k = q * s * q⁻¹ * s⁻¹ := by
    rw [hk]; simp [commutatorElement_def]
  have hz2 : zP ^ (2 : ℤ) = 1 := by rw [zpow_two]; exact zP_mul_self
  obtain ⟨m, hm | hm⟩ := Int.even_or_odd' k
  · left
    rw [← hc, hm, zpow_mul, hz2, one_zpow]
  · right
    rw [← hc, hm, zpow_add_one, zpow_mul, hz2, one_zpow, one_mul, zP_eq_z]

theorem excl_of_sq {g w : J} (hw : w ∈ M) (hg : g ∈ M) (hgq : g * g ∈ Q)
    (h1 : w * (g * g) ≠ (g * g) * w) (h2 : w * (g * g) ≠ (g * g) * z * w)
    (h : ↥M) (hh : (kappa (proj h) : Equiv.Perm (Fin 9)) = (kappa (proj ⟨w, hw⟩) : Equiv.Perm (Fin 9))) :
    (h : J) * g ≠ g * h := by
  intro hc
  have e1 : kappa (proj h) = kappa (proj ⟨w, hw⟩) := Subtype.ext hh
  have e2 : proj h = proj ⟨w, hw⟩ := kappa.injective e1
  have e3 : (w : J)⁻¹ * h ∈ Q := by
    have := proj_eq_proj_iff.1 e2.symm
    simpa using this
  set q : J := (w : J)⁻¹ * h with hqdef
  have hh' : (h : J) = w * q := by rw [hqdef]; group
  set s : J := g * g with hsdef
  have hs : (h : J) * s = s * h := by
    rw [hsdef]
    calc (h : J) * (g * g) = (h * g) * g := by group
      _ = (g * h) * g := by rw [hc]
      _ = g * (h * g) := by group
      _ = g * (g * h) := by rw [hc]
      _ = g * g * h := by group
  have hcomm := comm_Q_eq_one_or_z q s e3 hgq
  set c : J := q * s * q⁻¹ * s⁻¹ with hcdef
  have hqs : q * s = c * s * q := by rw [hcdef]; group
  have hM_s : s ∈ M := mul_mem hg hg
  have key : w * c * s = s * w := by
    have : w * q * s = s * (w * q) := by rw [← hh']; exact hs
    have h3 : w * (c * s * q) = s * w * q := by
      calc w * (c * s * q) = w * (q * s) := by rw [hqs]
        _ = w * q * s := by group
        _ = s * (w * q) := this
        _ = s * w * q := by group
    have h4 : w * c * s * q = s * w * q := by rw [← h3]; group
    exact mul_right_cancel h4
  rcases hcomm with h0 | h0
  · apply h1
    rw [h0] at key
    simpa using key
  · apply h2
    rw [h0] at key
    have hwz : w * z = z * w := z_central_M hw
    have hsz : s * z = z * s := z_central_M hM_s
    have hzz : z * z = 1 := z_mul_self
    have h5 : z * (w * s) = s * w := by
      rw [← key, ← mul_assoc z w s, ← hwz, mul_assoc w z s]
    calc w * (g * g) = w * s := rfl
      _ = z * (z * (w * s)) := by rw [← mul_assoc z z, hzz, one_mul]
      _ = z * (s * w) := by rw [h5]
      _ = (z * s) * w := (mul_assoc z s w).symm
      _ = (s * z) * w := by rw [hsz]

end CFSG.LeanEval.Ore.ThM
