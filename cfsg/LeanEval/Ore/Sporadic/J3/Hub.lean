module

public import Certificates.Kernel.Sporadic.J3C.GlueP
public import LeanEval.Ore.Sporadic.J3.RegCount

/-!
# J3: instantiation of the regular-pair count at the corpus two-level chain
-/

set_option maxRecDepth 400000

public section

namespace CertificateChecks.KernelSpor.J3CGlue

open scoped commutatorElement

open CFSG.KC.Enum CFSG.KS CFSG.KS.PEnum CFSG.KS.PC CFSG.KS.CentReg CFSG.ClassicalInvolution
  CFSG.ClassicalInvolution.J3Data CFSG.Monster.B CFSG.Monster.B.Co2.Native CFSG.Sporadic.J3.Native
  CFSG.Sporadic.Bridge CFSG.Sporadic.Bridge.TwoGen CertificateChecks.KernelSpor
  CertificateChecks.KernelSpor.J3K CertificateChecks.KernelSpor.J3C
  CertificateChecks.KernelSchreierFam

theorem hsigi1 : ∀ t < (lvK LJ BJ 8 1).length, ∀ x < 20520,
    actN (sig 20520 LT8 (lvAt LJ BJ 8 1 t))⁻¹ x = LJ (Nat.xor (lvAt LJ BJ 8 1 t) 1) x := by
  intro t ht x hx
  rw [xor_one]
  exact actN_sig_inv chain_hyp (lvLt ht) hx

/-- The set of elements `x` of `J3Groups.P` with `x * a = b * x` has at most `regCnt …` elements, instantiating `regCnt_sound` at the corpus two-level chain of `J3`. -/
theorem J3_regCnt {A B IDX : Nat → Nat} {a b : Equiv.Perm (Fin 20520)}
    (hA : ∀ x < 20520, A x = actN a x) (hB : ∀ x < 20520, B x = actN b x) {y e : Nat}
    (hy : y < 20520) (he : iterN A e 0 = y)
    (hIDX : ∀ j < 2448, IDX (hd (walkK LJ (PARJ 1) (LABJ 1) j (List.cons y List.nil))) = j) :
    {x : Equiv.Perm (Fin 20520) | x ∈ J3Groups.P ∧ x * a = b * x}.ncard ≤
      regCnt LJ (PTSJ 0) (PARJ 0) (LABJ 0) 20520 IDX (PTSJ 1) (PARJ 1) (LABJ 1) 2448 A B 0 1 y e :=
  regCnt_sound rep0 rep1 hsig0 hsigi0 hsig1 hP0 hP1 cardP hA hB hy he hIDX

/-- The element `t_k s_j` of `P`. -/
@[expose] noncomputable def Uel (k j : Nat) : Equiv.Perm (Fin 20520) :=
  tw (sig 20520 LT8) (PARJ 0) (LABJ 0) k * tw (sig 20520 LT8) (PARJ 1) (LABJ 1) j

theorem Uel_mem {k j : Nat} (hk : k < 20520) (hj : j < 2448) : Uel k j ∈ J3Groups.P := by
  have hP1' : ∀ t < (lvK LJ BJ 8 1).length, sig 20520 LT8 (lvAt LJ BJ 8 1 t) ∈ J3Groups.P :=
    fun t ht => (hP1 t ht).1
  exact mul_mem (tw_mem rep0 hP0 k hk) (tw_mem rep1 hP1' j hj)

/-- The commutator `⁅t_{k1} s_{j1}, t_{k2} s_{j2}⁆`. -/
@[expose] noncomputable def Rel (k1 j1 k2 j2 : Nat) : Equiv.Perm (Fin 20520) :=
  ⁅Uel k1 j1, Uel k2 j2⁆

theorem Rel_mem {k1 j1 k2 j2 : Nat} (hk1 : k1 < 20520) (hj1 : j1 < 2448) (hk2 : k2 < 20520)
    (hj2 : j2 < 2448) : Rel k1 j1 k2 j2 ∈ J3Groups.P := by
  unfold Rel
  rw [commutatorElement_def]
  exact mul_mem (mul_mem (mul_mem (Uel_mem hk1 hj1) (Uel_mem hk2 hj2)) (inv_mem (Uel_mem hk1 hj1)))
    (inv_mem (Uel_mem hk2 hj2))

theorem actN_Rel {k1 j1 k2 j2 : Nat} (hk1 : k1 < 20520) (hj1 : j1 < 2448) (hk2 : k2 < 20520)
    (hj2 : j2 < 2448) {A : Nat → Nat}
    (h : ∀ z < 20520, A z = commF LJ (PARJ 0) (LABJ 0) (PARJ 1) (LABJ 1) k1 j1 k2 j2 z) :
    ∀ x < 20520, A x = actN (Rel k1 j1 k2 j2) x := by
  classical
  intro x hx
  rw [h x hx]
  unfold commF Rel Uel
  have e1 := xinv_eq rep0 rep1 hsigi0 hsigi1 hk2 hj2 hx
  have h1 := actN_lt (tw (sig 20520 LT8) (PARJ 0) (LABJ 0) k2 * tw (sig 20520 LT8) (PARJ 1) (LABJ 1) j2)⁻¹ hx
  have e2 := xinv_eq rep0 rep1 hsigi0 hsigi1 hk1 hj1 h1
  have h2 := actN_lt (tw (sig 20520 LT8) (PARJ 0) (LABJ 0) k1 * tw (sig 20520 LT8) (PARJ 1) (LABJ 1) j1)⁻¹ h1
  have e3 := xfun_eq rep0 rep1 hsig0 hsig1 hk2 hj2 h2
  have h3 := actN_lt (tw (sig 20520 LT8) (PARJ 0) (LABJ 0) k2 * tw (sig 20520 LT8) (PARJ 1) (LABJ 1) j2) h2
  have e4 := xfun_eq rep0 rep1 hsig0 hsig1 hk1 hj1 h3
  rw [e1, e2, e3, e4]
  simp only [commutatorElement_def, actN_mul, mul_inv_rev]

theorem Rel_comm_mem {k1 j1 k2 j2 : Nat} (hk1 : k1 < 20520) (hj1 : j1 < 2448) (hk2 : k2 < 20520)
    (hj2 : j2 < 2448) :
    (⟨Rel k1 j1 k2 j2, Rel_mem hk1 hj1 hk2 hj2⟩ : ↥J3Groups.P) ∈ commutatorSet ↥J3Groups.P :=
  ⟨⟨Uel k1 j1, Uel_mem hk1 hj1⟩, ⟨Uel k2 j2, Uel_mem hk2 hj2⟩, Subtype.ext rfl⟩

theorem Rel_ne_one {T k1 j1 k2 j2 : Nat} (hk1 : k1 < 20520) (hj1 : j1 < 2448) (hk2 : k2 < 20520)
    (hj2 : j2 < 2448)
    (hT : ∀ z < 20520, rT T z = commF LJ (PARJ 0) (LABJ 0) (PARJ 1) (LABJ 1) k1 j1 k2 j2 z)
    (h0 : rT T 0 ≠ 0) :
    (⟨Rel k1 j1 k2 j2, Rel_mem hk1 hj1 hk2 hj2⟩ : ↥J3Groups.P) ≠ 1 := by
  intro h
  have h1 : Rel k1 j1 k2 j2 = 1 := congrArg Subtype.val h
  have := actN_Rel hk1 hj1 hk2 hj2 hT 0 (by norm_num)
  rw [h1, actN_one] at this
  exact h0 this

/-- Upper bound on the order of the centraliser in `J3Groups.P` of a class representative, read off from a kernel-checked `regCnt` value. -/
theorem J3_cent_le {T e y c k1 j1 k2 j2 : Nat} {IDX : Nat → Nat} (hk1 : k1 < 20520)
    (hj1 : j1 < 2448) (hk2 : k2 < 20520) (hj2 : j2 < 2448)
    (hT : ∀ z < 20520, rT T z = commF LJ (PARJ 0) (LABJ 0) (PARJ 1) (LABJ 1) k1 j1 k2 j2 z)
    (hy : y < 20520) (he : iterN (rT T) e 0 = y)
    (hidx : allN 2448 (fun j => Nat.beq (IDX (hd (walkK LJ (PARJ 1) (LABJ 1) j
      (List.cons y List.nil)))) j) = true)
    (hc : regCnt LJ (PTSJ 0) (PARJ 0) (LABJ 0) 20520 IDX (PTSJ 1) (PARJ 1) (LABJ 1) 2448
      (rT T) (rT T) 0 1 y e = c) :
    Nat.card (Subgroup.centralizer
      ({(⟨Rel k1 j1 k2 j2, Rel_mem hk1 hj1 hk2 hj2⟩ : ↥J3Groups.P)} : Set ↥J3Groups.P)) ≤ c := by
  classical
  have hA := actN_Rel hk1 hj1 hk2 hj2 hT
  have hS := J3_regCnt hA hA hy he (hIDX_of_allN hidx)
  rw [hc] at hS
  set r : ↥J3Groups.P := ⟨Rel k1 j1 k2 j2, Rel_mem hk1 hj1 hk2 hj2⟩ with hr
  have hsub : (Subtype.val '' (↑(Subgroup.centralizer ({r} : Set ↥J3Groups.P)) :
      Set ↥J3Groups.P)) ⊆ {x : Equiv.Perm (Fin 20520) | x ∈ J3Groups.P ∧
        x * Rel k1 j1 k2 j2 = Rel k1 j1 k2 j2 * x} := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨x.2, ?_⟩
    have := (Subgroup.mem_centralizer_iff.1 hx) r rfl
    exact (congrArg Subtype.val this).symm
  calc Nat.card (Subgroup.centralizer ({r} : Set ↥J3Groups.P))
      = (↑(Subgroup.centralizer ({r} : Set ↥J3Groups.P)) : Set ↥J3Groups.P).ncard :=
        (Nat.card_coe_set_eq _)
    _ = (Subtype.val '' (↑(Subgroup.centralizer ({r} : Set ↥J3Groups.P)) :
        Set ↥J3Groups.P)).ncard := (Set.ncard_image_of_injective _ Subtype.val_injective).symm
    _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ c := hS

/-- Two class representatives of `J3Groups.P` are not conjugate, certified by a vanishing regular-pair count `regCnt = 0`. -/
theorem J3_notConj {Ti Tj ei yi k1 j1 k2 j2 k3 j3 k4 j4 : Nat} {IDX : Nat → Nat}
    (hk1 : k1 < 20520) (hj1 : j1 < 2448) (hk2 : k2 < 20520) (hj2 : j2 < 2448)
    (hk3 : k3 < 20520) (hj3 : j3 < 2448) (hk4 : k4 < 20520) (hj4 : j4 < 2448)
    (hTi : ∀ z < 20520, rT Ti z = commF LJ (PARJ 0) (LABJ 0) (PARJ 1) (LABJ 1) k1 j1 k2 j2 z)
    (hTj : ∀ z < 20520, rT Tj z = commF LJ (PARJ 0) (LABJ 0) (PARJ 1) (LABJ 1) k3 j3 k4 j4 z)
    (hy : yi < 20520) (he : iterN (rT Ti) ei 0 = yi)
    (hidx : allN 2448 (fun j => Nat.beq (IDX (hd (walkK LJ (PARJ 1) (LABJ 1) j
      (List.cons yi List.nil)))) j) = true)
    (hc : regCnt LJ (PTSJ 0) (PARJ 0) (LABJ 0) 20520 IDX (PTSJ 1) (PARJ 1) (LABJ 1) 2448
      (rT Ti) (rT Tj) 0 1 yi ei = 0) :
    ¬ IsConj (⟨Rel k1 j1 k2 j2, Rel_mem hk1 hj1 hk2 hj2⟩ : ↥J3Groups.P)
      (⟨Rel k3 j3 k4 j4, Rel_mem hk3 hj3 hk4 hj4⟩ : ↥J3Groups.P) := by
  classical
  have hA := actN_Rel hk1 hj1 hk2 hj2 hTi
  have hB := actN_Rel hk3 hj3 hk4 hj4 hTj
  have hS := J3_regCnt hA hB hy he (hIDX_of_allN hidx)
  rw [hc] at hS
  intro hconj
  rw [isConj_iff] at hconj
  obtain ⟨c, hcc⟩ := hconj
  have hmem : (c : ↥J3Groups.P).1 ∈ {x : Equiv.Perm (Fin 20520) | x ∈ J3Groups.P ∧
      x * Rel k1 j1 k2 j2 = Rel k3 j3 k4 j4 * x} := by
    refine ⟨(c : ↥J3Groups.P).2, ?_⟩
    have h2 : (c : ↥J3Groups.P) * ⟨Rel k1 j1 k2 j2, Rel_mem hk1 hj1 hk2 hj2⟩ =
        ⟨Rel k3 j3 k4 j4, Rel_mem hk3 hj3 hk4 hj4⟩ * (c : ↥J3Groups.P) := by
      rw [← hcc]
      simp
    exact congrArg Subtype.val h2
  have h0 : Set.ncard {x : Equiv.Perm (Fin 20520) | x ∈ J3Groups.P ∧
      x * Rel k1 j1 k2 j2 = Rel k3 j3 k4 j4 * x} = 0 := Nat.le_zero.1 hS
  rw [Set.ncard_eq_zero (Set.toFinite _)] at h0
  rw [h0] at hmem
  exact hmem

/-- A permutation `a` of `Fin 20520` given by a table has order exactly `o`, certified by kernel-checked table evaluations. -/
theorem J3_order {T o w : Nat} {a : Equiv.Perm (Fin 20520)}
    (hA : ∀ x < 20520, rT T x = actN a x) (ho : 0 < o) (hw : w < 20520)
    (h1 : allN 20520 (fun x => Nat.beq (iterN (rT T) o x) x) = true)
    (h2 : allN (o - 1) (fun m => !(Nat.beq (iterN (rT T) (m + 1) w) w)) = true) :
    orderOf a = o := by
  rw [orderOf_eq_iff ho]
  refine ⟨?_, fun m hm hm0 => ?_⟩
  · refine Equiv.ext fun x => Fin.ext ?_
    have hx := x.isLt
    have := Nat.eq_of_beq_eq_true (Raw.Orb.allN_iff.1 h1 x hx)
    rw [iterN_eq hA o x hx] at this
    show ((a ^ o) x : ℕ) = x
    rw [← actN_fin]
    exact this
  · intro hm1
    have h3 := Raw.Orb.allN_iff.1 h2 (m - 1) (by omega)
    have e : m - 1 + 1 = m := by omega
    rw [e, iterN_eq hA m w hw, hm1, actN_one] at h3
    simp at h3

/-- Elements of `J3Groups.P` of different orders are not conjugate. -/
theorem J3_notConj_ord {a b : ↥J3Groups.P} (h : orderOf a.1 ≠ orderOf b.1) : ¬ IsConj a b := by
  intro hc
  rw [isConj_iff] at hc
  obtain ⟨c, hcc⟩ := hc
  apply h
  have e : b.1 = (c : ↥J3Groups.P).1 * a.1 * (c : ↥J3Groups.P).1⁻¹ := by
    rw [← hcc]; simp
  rw [e]
  exact ((MulAut.conj (c : ↥J3Groups.P).1).orderOf_eq a.1).symm

end CertificateChecks.KernelSpor.J3CGlue
