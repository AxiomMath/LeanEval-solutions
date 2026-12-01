module

public import LeanEval.Ore.Sporadic.Local.BA.Abs
import Mathlib.Tactic.Group

/-!
# B-A1: `XData` with explicit tables

Given explicit tables `g`, `q` (commutator and square bits), the `ψ`-parts `A` of the action of the
generators `gH k` (as bitmasks) and explicit inverse-action data `imgInv`, we replace `gH k` by
`gH k * e` (`e ∈ E`) so that the `Z`-bits of the action vanish; the result is an `XData` with the
literal fields `img k j = (A k j, false)`, `imgInv`, `g`, `q`.  The adjustment is possible because
the pairing `g` is nondegenerate (`hsolv`).
-/

public section

namespace CFSG.LeanEval.Ore.Sporadic.Local.BA

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc

theorem sig_one_of_not_mem {G : Type*} [Group G] {n : ℕ} (s : Fin n → G) (j : Fin n) :
    ∀ l : List (Fin n), j ∉ l → sig s l (fun i => decide (i = j)) = 1
  | [], _ => rfl
  | i :: l, h => by
    rw [sig_cons, sig_one_of_not_mem s j l (fun hl => h (List.mem_cons_of_mem _ hl))]
    have : i ≠ j := fun e => h (e ▸ List.mem_cons_self)
    simp [this]

theorem sig_single {G : Type*} [Group G] {n : ℕ} (s : Fin n → G) (j : Fin n) :
    ∀ l : List (Fin n), l.Nodup → j ∈ l → sig s l (fun i => decide (i = j)) = s j
  | [], _, h => absurd h (by simp)
  | i :: l, hnd, h => by
    rw [sig_cons]
    by_cases hij : i = j
    · subst hij
      rw [sig_one_of_not_mem s i l (List.nodup_cons.1 hnd).1]
      simp
    · have hj : j ∈ l := by
        rcases List.mem_cons.1 h with e | e
        · exact absurd e.symm hij
        · exact e
      rw [sig_single s j l (List.nodup_cons.1 hnd).2 hj]
      simp [hij]

theorem valN_single {G : Type*} [Group G] {n : ℕ} (s : Fin n → G) (z : G) (j : Fin n) :
    valN s z (2 ^ (j : ℕ), false) = s j := by
  have : (bits (2 ^ (j : ℕ)) : Fin n → Bool) = fun i => decide (i = j) := by
    funext i
    simp [bits, Nat.testBit_two_pow, Fin.val_inj, eq_comm]
  simp only [valN, this]
  rw [sig_single s j _ (List.nodup_finRange n) (List.mem_finRange j)]
  simp [zb]

variable {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {n m : ℕ}

/-- explicit tables over a `Pre` -/
structure Pre2 (P : Pre G V n m) where
  g : Fin n → Fin n → Bool
  q : Fin n → Bool
  hg : ∀ i j, (P.s i : G) * P.s j = P.s j * P.s i * zb P.z (g i j)
  hq : ∀ j, (P.s j : G) * P.s j = zb P.z (q j)
  A : Fin m → Fin n → ℕ
  hA : ∀ k j, ∃ h : P.gH k * P.s j * (P.gH k)⁻¹ ∈ P.E,
    P.ψ ⟨_, h⟩ = P.ψ (P.prodE (List.finRange n) (bits (A k j)))
  hsolv : ∀ u : Fin n → Bool, ∃ w : Fin n → Bool, ∀ j, cross g (List.finRange n) w j = u j
  imgInv : Fin m → Fin n → ℕ × Bool
  hinv : ∀ k j, actN g q (fun i => (A k i, false)) (imgInv k j) = (2 ^ (j : ℕ), false)

variable {P : Pre G V n m} (Q : Pre2 P)

theorem Pre2.exists_u : ∃ u : Fin m → Fin n → Bool, ∀ k j, P.gH k * P.s j * (P.gH k)⁻¹ =
    sig (fun j => (P.s j : G)) (List.finRange n) (bits (Q.A k j)) * zb P.z (u k j) := by
  classical
  have hu : ∀ k j, ∃ c : Bool, P.gH k * P.s j * (P.gH k)⁻¹ =
      sig (fun j => (P.s j : G)) (List.finRange n) (bits (Q.A k j)) * zb P.z c := fun k j => by
    obtain ⟨h, hψ⟩ := Q.hA k j
    obtain ⟨c, hc⟩ := P.eq_zb hψ
    exact ⟨c, by rw [← P.coe_prodE]; exact hc⟩
  choose u hu using hu
  exact ⟨u, hu⟩

/-- the `Z`-bits of the action of `gH` on the `ψ`-level images -/
@[expose] noncomputable def Pre2.u : Fin m → Fin n → Bool := Classical.choose Q.exists_u

theorem Pre2.u_spec (k : Fin m) (j : Fin n) : P.gH k * P.s j * (P.gH k)⁻¹ =
    sig (fun j => (P.s j : G)) (List.finRange n) (bits (Q.A k j)) * zb P.z (Q.u k j) :=
  Classical.choose_spec Q.exists_u k j

theorem Pre2.exists_w : ∃ w : Fin m → Fin n → Bool, ∀ k j,
    cross Q.g (List.finRange n) (w k) j = Q.u k j := by
  choose w hw using fun k => Q.hsolv (Q.u k)
  exact ⟨w, hw⟩

@[expose] noncomputable def Pre2.w : Fin m → Fin n → Bool := Classical.choose Q.exists_w

theorem Pre2.w_spec (k : Fin m) (j : Fin n) : cross Q.g (List.finRange n) (Q.w k) j = Q.u k j :=
  Classical.choose_spec Q.exists_w k j

/-- the adjusting elements of `E` -/
@[expose] noncomputable def Pre2.e (k : Fin m) : G :=
  sig (fun j => (P.s j : G)) (List.finRange n) (Q.w k)

theorem Pre2.e_mem (k : Fin m) : Q.e k ∈ P.E := by
  have := (P.prodE (List.finRange n) (Q.w k)).2
  rwa [P.coe_prodE] at this

@[expose] noncomputable def Pre2.toXData : XData G n m := by
  classical
  have hzc : ∀ j, P.z * P.s j = P.s j * P.z := fun j => P.hzc _ (P.s j).2
  have hu := Q.u_spec
  have hw := Q.w_spec
  let e : Fin m → G := Q.e
  have heE : ∀ k, e k ∈ P.E := Q.e_mem
  have hec : ∀ k b, zb P.z b * e k = e k * zb P.z b := fun k b =>
    zb_comm_sig _ P.z Q.g Q.q P.hz2 hzc Q.hg Q.hq b _ _
  have hgz : ∀ k, P.gH k * e k * P.z = P.z * (P.gH k * e k) := fun k => by
    have h1 : e k * P.z = P.z * e k := by
      have := hec k true; simpa [zb] using this.symm
    rw [mul_assoc, h1, ← mul_assoc, P.hgz k, mul_assoc]
  have hzbc : ∀ k b, P.gH k * zb P.z b * (P.gH k)⁻¹ = zb P.z b := fun k b => by
    cases b
    · simp [zb]
    · simp only [zb, if_true]; rw [P.hgz k]; group
  have himg : ∀ k j, (P.gH k * e k) * P.s j * (P.gH k * e k)⁻¹ =
      valN (fun j => (P.s j : G)) P.z (Q.A k j, false) := fun k j => by
    have h1 : e k * P.s j * (e k)⁻¹ = P.s j * zb P.z (cross Q.g (List.finRange n) (Q.w k) j) := by
      have := sig_mul_s (fun j => (P.s j : G)) P.z Q.g Q.q P.hz2 hzc Q.hg Q.hq
        (List.finRange n) (Q.w k) j
      change e k * P.s j = _ at this
      rw [this]
      generalize cross Q.g (List.finRange n) (Q.w k) j = c
      have hc := hec k c
      calc (P.s j : G) * e k * zb P.z c * (e k)⁻¹ = P.s j * (e k * zb P.z c) * (e k)⁻¹ := by group
        _ = P.s j * (zb P.z c * e k) * (e k)⁻¹ := by rw [← hc]
        _ = _ := by group
    have h3 : P.gH k * e k * (P.s j : G) * (P.gH k * e k)⁻¹ =
        (P.gH k * P.s j * (P.gH k)⁻¹) * (P.gH k * zb P.z (cross Q.g (List.finRange n) (Q.w k) j) *
          (P.gH k)⁻¹) := by
      calc _ = P.gH k * (e k * P.s j * (e k)⁻¹) * (P.gH k)⁻¹ := by group
        _ = _ := by rw [h1]; group
    rw [h3, hu, hzbc, hw, mul_assoc, ← zb_xor _ P.z Q.g Q.q P.hz2 hzc Q.hg Q.hq, Bool.xor_self]
    simp [valN, zb]
  have himgInv : ∀ k j, (P.gH k * e k)⁻¹ * P.s j * (P.gH k * e k) =
      valN (fun j => (P.s j : G)) P.z (Q.imgInv k j) := fun k j => by
    have h := valN_act (fun j => (P.s j : G)) P.z Q.g Q.q P.hz2 hzc Q.hg Q.hq (hgz k)
      (fun i => (Q.A k i, false)) (himg k) (Q.imgInv k j)
    rw [Q.hinv, valN_single] at h
    calc (P.gH k * e k)⁻¹ * (P.s j : G) * (P.gH k * e k)
        = (P.gH k * e k)⁻¹ * ((P.gH k * e k) * valN (fun j => (P.s j : G)) P.z (Q.imgInv k j) *
            (P.gH k * e k)⁻¹) * (P.gH k * e k) := by rw [h]
      _ = _ := by group
  exact
    { E := P.E, z := P.z, s := fun j => P.s j, gH := fun k => P.gH k * e k, g := Q.g, q := Q.q,
      img := fun k j => (Q.A k j, false), imgInv := Q.imgInv, hz2 := P.hz2, hz1 := P.hz1,
      hzE := P.hz, hsE := fun j => (P.s j).2, hzc := hzc, hg := Q.hg, hq := Q.hq,
      hnf := P.hnf, hgz := hgz, himg := himg, himgInv := himgInv }

theorem Pre2.toXData_gH (k : Fin m) : Q.toXData.gH k = P.gH k * Q.e k := rfl

end CFSG.LeanEval.Ore.Sporadic.Local.BA
