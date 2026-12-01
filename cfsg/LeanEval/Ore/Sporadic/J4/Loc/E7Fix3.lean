module

public import LeanEval.Ore.Sporadic.J4.Loc.E7Fix2

/-!
# `|K| · 42 ≤ |S0|` for `K = {s ∈ S0 | s ~_H x7}`
-/

public section

namespace CertificateChecks.KernelJ4Count

open CFSG.Sporadic.J4 CFSG.Sporadic.J4Schreier CFSG.Sporadic.GLQ MulAction
open CFSG.KC.J4Slp CFSG.KS.SporSch.J4B CFSG.KC.J4Q CFSG.KD.J4Q
open CFSG.Sporadic.SmallF2 CFSG.Sporadic.SmallF2.Native CertificateChecks.KernelSporSch
open CFSG.LeanEval.Ore.J4Loc CFSG.LeanEval.Ore.Cyclic

/-- the stabiliser of `q0` in `H` -/
noncomputable abbrev S0 : Subgroup ↥H := stabilizer H q0

@[expose] noncomputable def eH (g : J) (hg : g ∈ Hj) : ↥H := ⟨g, Hj_le_H hg⟩

theorem mem_S0 {g : J} (hg : g ∈ Hj) (h : g • q0 = q0) : eH g hg ∈ S0 := h

@[expose] noncomputable def xs : ↥S0 := ⟨eH x7 x7_mem_Hj, mem_S0 _ fix_x7⟩
@[expose] noncomputable def ys : ↥S0 := ⟨eH yE yE_mem, mem_S0 _ fix_y⟩
@[expose] noncomputable def zs : ↥S0 := ⟨eH zE zE_mem, mem_S0 _ fix_z⟩
@[expose] noncomputable def rs : ↥S0 := ⟨eH rE rE_mem, mem_S0 _ fix_r⟩

theorem S0_ext {a b : ↥S0} (h : ((a : ↥H) : J) = ((b : ↥H) : J)) : a = b :=
  Subtype.ext (Subtype.ext h)

theorem orderOf_xs : orderOf xs = 7 := by
  rw [← Subgroup.orderOf_coe, ← Subgroup.orderOf_coe]
  exact orderOf_x7

theorem ys_comm : ys * xs = xs * ys := S0_ext yE_comm
theorem zs_comm : zs * xs = xs * zs := S0_ext zE_comm
theorem ys_sq : ys * ys = 1 := S0_ext yE_sq
theorem zs_cube : zs * zs * zs = 1 := S0_ext zE_cube

theorem ys_ne_one : ys ≠ 1 := by
  intro h
  have e : yE = 1 := by
    have := congrArg (fun a : ↥S0 => ((a : ↥H) : J)) h
    simpa [ys, eH] using this
  apply yE_move
  rw [e]; simp

theorem zs_ne_one : zs ≠ 1 := by
  intro h
  have e : zE = 1 := by
    have := congrArg (fun a : ↥S0 => ((a : ↥H) : J)) h
    simpa [zs, eH] using this
  apply zE_move
  rw [e]; simp

theorem rs_conj : rs * xs * rs⁻¹ = xs ^ 2 := by
  rw [mul_inv_eq_iff_eq_mul, pow_two]
  exact S0_ext rE_conj

theorem card_cent_xs_ge : 42 ≤ Nat.card (Subgroup.centralizer ({xs} : Set ↥S0)) := by
  set C := Subgroup.centralizer ({xs} : Set ↥S0) with hC
  have hy : ys ∈ C := Subgroup.mem_centralizer_singleton_iff.2 ys_comm
  have hz : zs ∈ C := Subgroup.mem_centralizer_singleton_iff.2 zs_comm
  have hx : xs ∈ C := Subgroup.mem_centralizer_singleton_iff.2 rfl
  have o2 : orderOf ys = 2 := by
    have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
    exact orderOf_eq_prime (by rw [pow_two]; exact ys_sq) ys_ne_one
  have o3 : orderOf zs = 3 := by
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    refine orderOf_eq_prime ?_ zs_ne_one
    rw [pow_three, ← mul_assoc]; exact zs_cube
  have d2 := Subgroup.orderOf_dvd_natCard C hy
  have d3 := Subgroup.orderOf_dvd_natCard C hz
  have d7 := Subgroup.orderOf_dvd_natCard C hx
  rw [o2] at d2
  rw [o3] at d3
  rw [orderOf_xs] at d7
  have hpos : 0 < Nat.card C := Nat.card_pos
  omega

end CertificateChecks.KernelJ4Count
