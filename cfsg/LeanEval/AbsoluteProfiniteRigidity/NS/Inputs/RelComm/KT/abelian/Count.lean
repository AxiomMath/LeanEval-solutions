module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.abelian.Perturb
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.Basic

/-! # Counting for the abelian level of the fixed-generator Key Theorem

`mq * ∏_i |C_{N}(g_i) mod Z| ≤ |N|^m` (the commutator map `N/Z → ∏_i N/C(g_i)` is injective), and the
numerical inequality that makes `k > 2m` suffice. -/

@[expose] public section

namespace NikolovSegal.RelComm.AbelianKT

universe u

open NikolovSegal.KeyThm hiding tau
open NikolovSegal.KeyThm.Abelian
open scoped IsMulCommutative

section
variable {G : Type u} [Group G]

theorem pconjZ {Z : Subgroup G} [Z.Normal] {z : G} (hz : z ∈ Z) (w : G) : pconj z w ∈ Z := by
  have := Subgroup.Normal.conj_mem inferInstance z hz w⁻¹
  simpa [pconj] using this

theorem pcomm_one_left' (x : G) : pcomm (1 : G) x = 1 := by simp [pcomm]

/-- `T_w = {x | [w,x] ∈ Z}` is a subgroup. -/
def commZ (Z : Subgroup G) [Z.Normal] (w : G) : Subgroup G where
  carrier := {x | pcomm w x ∈ Z}
  one_mem' := by simp [pcomm]
  mul_mem' := by
    intro x y hx hy
    simp only [Set.mem_setOf_eq] at *
    rw [pcomm_mul_right]
    exact Z.mul_mem hy (pconjZ hx y)
  inv_mem' := by
    intro x hx
    simp only [Set.mem_setOf_eq] at *
    have h1 : pcomm w (x * x⁻¹) = 1 := by simp [pcomm]
    rw [pcomm_mul_right] at h1
    have : pcomm w x⁻¹ = (pconj (pcomm w x) x⁻¹)⁻¹ := eq_inv_of_mul_eq_one_left h1
    rw [this]
    exact Z.inv_mem (pconjZ hx _)

theorem pcomm_conj (w x y : G) : pcomm (pconj w y⁻¹) x = pconj (pcomm w (pconj x y)) y⁻¹ := by
  simp only [pcomm, pconj]; group

end

section
variable {G : Type u} [Group G] (N Z : Subgroup G) [N.Normal] [Z.Normal]

/-- elements of `N` central modulo `Z`. -/
def centMod : Subgroup G where
  carrier := {w | w ∈ N ∧ ∀ x : G, pcomm w x ∈ Z}
  one_mem' := ⟨N.one_mem, fun x => by simp [pcomm]⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨N.mul_mem ha hb, fun x => ?_⟩
    rw [pcomm_mul_left]
    exact Z.mul_mem (pconjZ (ha' x) b) (hb' x)
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨N.inv_mem ha, fun x => ?_⟩
    have h1 : pcomm (a * a⁻¹) x = 1 := by simp [pcomm]
    rw [pcomm_mul_left] at h1
    have : pcomm a⁻¹ x = (pconj (pcomm a x) a⁻¹)⁻¹ := eq_inv_of_mul_eq_one_right h1
    rw [this]
    exact Z.inv_mem (pconjZ (ha' x) _)

theorem centMod_normal : (centMod N Z).Normal := by
  constructor
  rintro w ⟨hw, hw'⟩ y
  have e : y * w * y⁻¹ = pconj w y⁻¹ := by simp [pconj]
  rw [e]
  refine ⟨?_, fun x => ?_⟩
  · have := Subgroup.Normal.conj_mem inferInstance w hw y
    simpa [pconj] using this
  · rw [pcomm_conj]
    exact pconjZ (hw' _) _

end

section
variable {G : Type u} [Group G] (N Z : Subgroup G) [N.Normal] [Z.Normal] [IsMulCommutative N]

/-- `θ_i : n ↦ [n, x] Z` as a homomorphism `N → N/Z`. -/
def thetaHom (x : G) : N →* N ⧸ Z.subgroupOf N :=
  (QuotientGroup.mk' (Z.subgroupOf N)).comp (commL N x)

theorem mem_ker_thetaHom (x : G) (n : N) :
    n ∈ (thetaHom N Z x).ker ↔ (n : G)⁻¹ * x⁻¹ * (n : G) * x ∈ Z := by
  rw [MonoidHom.mem_ker, thetaHom, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  rfl

theorem card_prod_cent_le [Finite G] {m : ℕ} (g : Fin m → G)
    (hg : Subgroup.closure (Set.range g) = ⊤) (hZN : Z ≤ N) (hZne : Z ≠ N)
    (hmin : ∀ M : Subgroup G, M.Normal → Z ≤ M → M ≤ N → M = Z ∨ M = N)
    (hN1 : ⁅N, (⊤ : Subgroup G)⁆ = N) :
    Nat.card (N ⧸ Z.subgroupOf N) *
        ∏ i, Nat.card {n : N // (n : G)⁻¹ * (g i)⁻¹ * (n : G) * g i ∈ Z} ≤ Nat.card N ^ m := by
  classical
  haveI := centMod_normal N Z
  let θ : N →* (Fin m → N ⧸ Z.subgroupOf N) := Pi.monoidHom fun i => thetaHom N Z (g i)
  have hker : θ.ker ≤ Z.subgroupOf N := by
    intro n hn
    have hn' : ∀ i, (n : G)⁻¹ * (g i)⁻¹ * (n : G) * g i ∈ Z := fun i =>
      (mem_ker_thetaHom N Z (g i) n).1 (by
        rw [MonoidHom.mem_ker] at hn ⊢
        exact congrFun hn i)
    have hall : ∀ w ∈ N, (∀ i, pcomm w (g i) ∈ Z) → ∀ x : G, pcomm w x ∈ Z := by
      intro w _ hw x
      have : commZ Z w = ⊤ := by
        rw [eq_top_iff, ← hg, Subgroup.closure_le]
        rintro _ ⟨i, rfl⟩
        exact hw i
      have hx : x ∈ commZ Z w := by rw [this]; trivial
      exact hx
    have hmem : (n : G) ∈ centMod N Z := ⟨n.2, hall n n.2 hn'⟩
    rcases hmin (centMod N Z) inferInstance
      (fun z hz => ⟨hZN hz, fun x => by
        have : pcomm z x = z⁻¹ * pconj z x := by simp only [pcomm, pconj]; group
        rw [this]; exact Z.mul_mem (Z.inv_mem hz) (pconjZ hz x)⟩)
      (fun w hw => hw.1) with h | h
    · rw [Subgroup.mem_subgroupOf]; rw [← h]; exact hmem
    · exfalso
      apply hZne
      apply le_antisymm hZN
      refine gen_comm N g (by rw [hg]; simp) hN1 Z (fun a ha i => ?_)
      have : a ∈ centMod N Z := by rw [h]; exact ha
      exact this.2 _
  have hker' : θ.ker = Z.subgroupOf N := by
    refine le_antisymm hker ?_
    intro n hn
    rw [Subgroup.mem_subgroupOf] at hn
    rw [MonoidHom.mem_ker]
    funext i
    have : n ∈ (thetaHom N Z (g i)).ker := by
      rw [mem_ker_thetaHom]
      have h1 := Subgroup.Normal.conj_mem inferInstance _ hn (g i)⁻¹
      have h2 : (n : G)⁻¹ * (g i)⁻¹ * (n : G) * g i = ((n : G))⁻¹ * ((g i)⁻¹ * n * g i) := by group
      rw [h2]
      exact Z.mul_mem (Z.inv_mem hn) (by simpa [mul_assoc] using h1)
    exact this
  -- injectivity of `N/Z → range θ`
  have h1 : Nat.card (N ⧸ Z.subgroupOf N) = Nat.card θ.range := by
    exact Nat.card_congr ((QuotientGroup.quotientMulEquivOfEq hker'.symm).toEquiv.trans
      (QuotientGroup.quotientKerEquivRange θ).toEquiv)
  let R : Fin m → Subgroup (N ⧸ Z.subgroupOf N) := fun i => (thetaHom N Z (g i)).range
  have h2 : Nat.card θ.range ≤ ∏ i, Nat.card (R i) := by
    rw [← Nat.card_pi]
    refine Nat.card_le_card_of_injective
      (fun ρ => fun i => (⟨(ρ : Fin m → N ⧸ Z.subgroupOf N) i, ?_⟩ : R i)) ?_
    · obtain ⟨n, hn⟩ := ρ.2
      exact ⟨n, congrFun hn i⟩
    · intro a b hab
      apply Subtype.ext
      funext i
      exact congrArg Subtype.val (congrFun hab i)
  have h3 : ∀ i, Nat.card (R i) * Nat.card {n : N // (n : G)⁻¹ * (g i)⁻¹ * (n : G) * g i ∈ Z} =
      Nat.card N := by
    intro i
    have e1 : Nat.card {n : N // (n : G)⁻¹ * (g i)⁻¹ * (n : G) * g i ∈ Z} =
        Nat.card (thetaHom N Z (g i)).ker :=
      Nat.card_congr (Equiv.subtypeEquivRight fun n => (mem_ker_thetaHom N Z (g i) n).symm)
    have e2 : Nat.card (R i) = Nat.card (N ⧸ (thetaHom N Z (g i)).ker) :=
      (Nat.card_congr (QuotientGroup.quotientKerEquivRange (thetaHom N Z (g i))).toEquiv).symm
    rw [e1, e2]
    exact (Subgroup.card_eq_card_quotient_mul_card_subgroup (thetaHom N Z (g i)).ker).symm
  calc Nat.card (N ⧸ Z.subgroupOf N) * ∏ i, Nat.card {n : N // (n : G)⁻¹ * (g i)⁻¹ * (n : G) * g i ∈ Z}
      ≤ (∏ i, Nat.card (R i)) * ∏ i, Nat.card {n : N // (n : G)⁻¹ * (g i)⁻¹ * (n : G) * g i ∈ Z} := by
        rw [h1]; exact Nat.mul_le_mul_right _ h2
    _ = ∏ i, (Nat.card (R i) * Nat.card {n : N // (n : G)⁻¹ * (g i)⁻¹ * (n : G) * g i ∈ Z}) :=
        (Finset.prod_mul_distrib).symm
    _ = Nat.card N ^ m := by simp [h3]

end

theorem numeric_count {mq Nn P m k L Bc : ℕ} (hmq : 2 ≤ mq) (hN : Nn ≤ mq ^ m)
    (hP : mq * P ≤ Nn ^ m) (hk : 2 * m < k) (hL : L = k * m) (hNn : 0 < Nn)
    (hB : Bc ≤ mq ^ m * P ^ k) : Bc * Nn < Nn ^ L := by
  have h1 : (mq * P) ^ k ≤ (Nn ^ m) ^ k := Nat.pow_le_pow_left hP k
  have hmqk : 0 < mq ^ k := by positivity
  have h2 : mq ^ (2 * m) < mq ^ k := Nat.pow_lt_pow_right (by omega) hk
  have h3 : Nn ^ L = (Nn ^ m) ^ k := by rw [hL, ← pow_mul, mul_comm]
  rw [h3]
  refine Nat.lt_of_mul_lt_mul_right (a := mq ^ k) ?_
  calc Bc * Nn * mq ^ k ≤ (mq ^ m * P ^ k) * Nn * mq ^ k :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hB)
    _ = mq ^ m * Nn * (mq * P) ^ k := by rw [mul_pow]; ring
    _ ≤ mq ^ m * Nn * (Nn ^ m) ^ k := Nat.mul_le_mul_left _ h1
    _ ≤ mq ^ m * mq ^ m * (Nn ^ m) ^ k :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hN)
    _ = mq ^ (2 * m) * (Nn ^ m) ^ k := by ring
    _ < mq ^ k * (Nn ^ m) ^ k := Nat.mul_lt_mul_of_pos_right h2 (by positivity)
    _ = (Nn ^ m) ^ k * mq ^ k := by ring

end NikolovSegal.RelComm.AbelianKT
