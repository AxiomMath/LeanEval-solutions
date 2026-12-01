module

public import LeanEval.Ore.Sporadic.ThD.C5Grp
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThFive

/-!
# `L = C(c5)`, `u0 = el5 1`: `|C_L(u0)| = 30` and `u0 ≁_L u0⁻¹`

From the kernel facts of `C5Facts.lean` and the corpus `thFive_complete`.
-/

public section

namespace CertificateChecks.KernelThList

open CFSG.Sporadic.Th CFSG.KC.Th CFSG.KC.Th.BigS CFSG.KC.Th.Spec CFSG.KC.Th.Spec.FwdRel
  CFSG.KC.ThCent CFSG.KD.ThCent.L CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThSlp
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThList
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThFiveNative CFSG.KD CFSG.KD.ThCent
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThFive

local notation "𝕄" g:max =>
  ((Subtype.val g : GL (Fin 248) (ZMod 2)) : Matrix (Fin 248) (Fin 248) (ZMod 2))

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1000000


/-! ## `c5` and the elements `c5 * u0`, `c5 * u0⁻¹` -/

theorem c5_pow5 : c5 ^ 5 = 1 := by
  obtain ⟨-, -, -, hk⟩ := KernelThCent.fwd_mats
  apply mat_inj
  have h := k_c5.1
  unfold mB at h
  rw [mat_pow, pow_succ, pow_succ, pow_succ, pow_succ, pow_one, mat_c5,
    ← pkMat_mulB hk, ← pkMat_mulB hk, ← pkMat_mulB hk, ← pkMat_mulB hk, h, pkMat_one hk, mat_one]

theorem c5_ne_one : c5 ≠ 1 := by
  have := thFive_facts.inj 0 0 1 0 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  intro h
  have := this (by simp [h])
  omega

theorem orderOf_c5 : orderOf c5 = 5 := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact orderOf_eq_prime c5_pow5 c5_ne_one

theorem orderOf_u0 : orderOf u0 = 3 := by
  rw [← coe_uL, Subgroup.orderOf_coe]
  exact orderOf_uL

theorem comm_gen {G : Type*} [Group G] {c g : G}
    (hg : g ∈ Subgroup.centralizer ({c} : Set G)) : g * c = c * g := by
  have := Subgroup.mem_centralizer_iff.1 hg c (Set.mem_singleton c)
  exact this.symm

theorem mem_cent_of {G : Type*} [Group G] {c g : G} (h : g * c = c * g) :
    g ∈ Subgroup.centralizer ({c} : Set G) :=
  Subgroup.mem_centralizer_iff.2 (fun h' hh => by rw [Set.mem_singleton_iff.1 hh]; exact h.symm)

theorem comm_pow' {G : Type*} [Group G] {x g : G} (h : g * x = x * g) :
    ∀ n : ℕ, g * x ^ n = x ^ n * g
  | 0 => by rw [pow_zero, mul_one, one_mul]
  | n + 1 => by
    rw [pow_succ, ← mul_assoc, comm_pow' h n, mul_assoc, h, ← mul_assoc]

theorem comm_c5 {g : J} (hg : g ∈ Lc) : g * c5 = c5 * g := by
  have := Subgroup.mem_centralizer_iff.1 hg c5 (Set.mem_singleton c5)
  exact this.symm

theorem comm_c5_u0 : c5 * u0 = u0 * c5 := (comm_c5 u0_mem).symm

/-- abstract version: if `x^a = c` and `x^b = u` then `C(x)` embeds in `C_{C(c)}(u)`. -/
theorem cent_le_aux {G : Type*} [Group G] [Finite G] (c u x : G) {a b : ℕ} (ha : x ^ a = c)
    (hb : x ^ b = u) (hu : u ∈ Subgroup.centralizer ({c} : Set G)) :
    Nat.card (Subgroup.centralizer ({x} : Set G)) ≤
      Nat.card (Subgroup.centralizer ({(⟨u, hu⟩ : Subgroup.centralizer ({c} : Set G))} :
        Set (Subgroup.centralizer ({c} : Set G)))) := by
  have hmem : ∀ g ∈ Subgroup.centralizer ({x} : Set G), g ∈ Subgroup.centralizer ({c} : Set G) ∧
      g * u = u * g := by
    intro g hg
    have hgx : g * x = x * g := comm_gen hg
    refine ⟨?_, ?_⟩
    · have h5 : g * c = c * g := by
        have := comm_pow' hgx a
        rwa [ha] at this
      exact mem_cent_of h5
    · have := comm_pow' hgx b
      rwa [hb] at this
  let F : Subgroup.centralizer ({x} : Set G) →
      Subgroup.centralizer ({(⟨u, hu⟩ : Subgroup.centralizer ({c} : Set G))} :
        Set (Subgroup.centralizer ({c} : Set G))) := fun g =>
    ⟨⟨g.1, (hmem g.1 g.2).1⟩, Subgroup.mem_centralizer_iff.2 (fun h hh => by
      rw [Set.mem_singleton_iff.1 hh]
      apply Subtype.ext
      exact ((hmem g.1 g.2).2).symm)⟩
  have hinj : Function.Injective F := by
    intro g h e
    exact Subtype.ext (congrArg (fun z => (z.1 : G)) e)
  exact Nat.card_le_card_of_injective F hinj

/-- if `x^a = c5` and `x^b = u0` then `|C(x)| ≤ 30`. -/
theorem card_cent_le_of_pow {x : J} {a b : ℕ} (ha : x ^ a = c5) (hb : x ^ b = u0) :
    Nat.card (Subgroup.centralizer ({x} : Set J)) ≤ 30 := by
  haveI := finite_J'
  have := cent_le_aux c5 u0 x ha hb u0_mem
  exact this.trans card_cent.le

/-- if `x^a = y^a = c5`, `x^b = u0`, `y^b = u0⁻¹` then `x`, `y` are not conjugate. -/
theorem not_isConj_of_pow {x y : J} {a b : ℕ} (hxa : x ^ a = c5) (hya : y ^ a = c5)
    (hxb : x ^ b = u0) (hyb : y ^ b = u0⁻¹) : ¬ IsConj x y := by
  intro h
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  have h1 : c * c5 * c⁻¹ = c5 := by
    calc c * c5 * c⁻¹ = c * x ^ a * c⁻¹ := by rw [hxa]
      _ = (c * x * c⁻¹) ^ a := (conj_pow).symm
      _ = y ^ a := by rw [hc]
      _ = c5 := hya
  have h2 : c * u0 * c⁻¹ = u0⁻¹ := by
    calc c * u0 * c⁻¹ = c * x ^ b * c⁻¹ := by rw [hxb]
      _ = (c * x * c⁻¹) ^ b := (conj_pow).symm
      _ = y ^ b := by rw [hc]
      _ = u0⁻¹ := hyb
  have hcL : c ∈ Lc := by
    refine Subgroup.mem_centralizer_iff.2 (fun h hh => ?_)
    rw [Set.mem_singleton_iff.1 hh]
    calc c5 * c = (c * c5 * c⁻¹) * c := by rw [h1]
      _ = c * c5 := by group
  refine uL_not_conj_inv (isConj_iff.2 ⟨⟨c, hcL⟩, Subtype.ext ?_⟩)
  exact h2

/-! ## the involution `t = el5 2996` -/

theorem el5_zero : el5 0 = 1 := by
  obtain ⟨-, -, -, hk⟩ := KernelThCent.fwd_mats
  apply mat_inj
  rw [Ew_mat 0 (by norm_num), k_Ew0, pkMat_one hk, mat_one]

noncomputable def tI : J := el5 2996

theorem tI_mem : tI ∈ Lc := el5_mem 2996 (by norm_num)

theorem tI_sq : tI ^ 2 = 1 := by
  obtain ⟨-, -, -, hk⟩ := KernelThCent.fwd_mats
  apply mat_inj
  have h := k_inv2.2.1
  unfold mB at h
  have hT : 𝕄 tI = pkMat (Ew 2996) := Ew_mat 2996 (by norm_num)
  rw [mat_pow, pow_two, hT, ← pkMat_mulB hk, h, pkMat_one hk, mat_one]

theorem tI_ne_one : tI ≠ 1 := by
  intro h
  have h0 : el5 2996 = el5 0 := by rw [el5_zero]; exact h
  exact thFive_facts.list_ne 2996 (by norm_num) 0 (by norm_num) h0

theorem comm_u0_tI : u0 * tI = tI * u0 := (el5_comm_u0 2996 (by decide)).symm

theorem comm_c5_tI : c5 * tI = tI * c5 := (comm_c5 tI_mem).symm

end CertificateChecks.KernelThList

end
