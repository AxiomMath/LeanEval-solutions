module

public import LeanEval.Ore.Sporadic.MLoc.C5B.InstanceFinal
public import LeanEval.Ore.Sporadic.BD.P5B.No25Gen
public import Mathlib.GroupTheory.Sylow
public import LeanEval.Ore.Sporadic.MLoc.C5B.No25.Lifts

/-!
# Sylow `5`-subgroup of `C_H(w)` has exponent `5`

* `exists_Lat5_lifts` : (sorried) two lifts `c₁, c₂ ∈ Cs` of the generators of the Sylow
  `5`-subgroup `Lat5` of `Γ`, of order `5`, with commutator in `⟨z⟩` and independent modulo `⟨z⟩`.
* `pow_five_of_isPGroup_of_lifts` : the abstract group theory: such data force every `5`-element to have
  order `≤ 5` in a finite group with `|G|₅ = 125`.
-/

public section

namespace CFSG.LeanEval.Ore.BD.P5B

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G] [Finite G]

theorem zpowers_pow_five {z d : G} (hz5 : z ^ 5 = 1) (hd : d ∈ zpowers z) : d ^ 5 = 1 := by
  obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hd
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hz5, one_zpow]

/-- Abstract Sylow-5 exponent argument: `P = ⟨c₁, c₂, z⟩` is a Sylow `5`-subgroup of exponent `5`. -/
theorem pow_five_of_lifts {z c₁ c₂ : G} (hz : ∀ g : G, g * z = z * g) (hz5 : z ^ 5 = 1)
    (hz1 : z ≠ 1) (h1 : c₁ ^ 5 = 1) (h2 : c₂ ^ 5 = 1) (hcomm : c₁ * c₂ * c₁⁻¹ * c₂⁻¹ ∈ zpowers z)
    (hind : ∀ a b : ℕ, a < 5 → b < 5 → c₁ ^ a * c₂ ^ b ∈ zpowers z → a = 0 ∧ b = 0)
    {m : ℕ} (hcard : Nat.card G = 125 * m) (hm : ¬ 5 ∣ m) :
    ∀ g : G, (∃ n : ℕ, g ^ (5 ^ n) = 1) → g ^ 5 = 1 := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hZc : ∀ (g : G) (k : ℤ), g * z ^ k = z ^ k * g := fun g k =>
    (Commute.zpow_right (show Commute g z from hz g) k).eq
  set Z : Subgroup G := zpowers z with hZ
  haveI hZn : Z.Normal := ⟨fun n hn g => by
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hn
    rw [hZc g k, mul_inv_cancel_right]
    exact hn⟩
  set P : Subgroup G := closure {c₁, c₂, z} with hP
  have hc₁P : c₁ ∈ P := subset_closure (by simp)
  have hc₂P : c₂ ∈ P := subset_closure (by simp)
  have hzP : z ∈ P := subset_closure (by simp)
  let π : G →* G ⧸ Z := QuotientGroup.mk' Z
  have hπz : π z = 1 := (QuotientGroup.eq_one_iff z).2 (mem_zpowers z)
  have hπc : Commute (π c₁) (π c₂) := by
    have h : π (c₁ * c₂ * c₁⁻¹ * c₂⁻¹) = 1 := (QuotientGroup.eq_one_iff _).2 hcomm
    simp only [map_mul, map_inv] at h
    exact mul_inv_eq_iff_eq_mul.1 (mul_inv_eq_one.1 h)
  -- step 1: elements of `P` commute with generators modulo `Z`
  have hgen : ∀ x ∈ ({c₁, c₂, z} : Set G), ∀ y ∈ ({c₁, c₂, z} : Set G), Commute (π x) (π y) := by
    intro x hx y hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact Commute.refl _ | exact hπc | exact hπc.symm | simp [hπz]
  have hstep1 : ∀ u ∈ P, ∀ y ∈ ({c₁, c₂, z} : Set G), Commute (π u) (π y) := by
    intro u hu y hy
    induction hu using Subgroup.closure_induction with
    | mem x hx => exact hgen x hx y hy
    | one => rw [map_one]; exact Commute.one_left _
    | mul x x' _ _ ih ih' => rw [map_mul]; exact ih.mul_left ih'
    | inv x _ ih => rw [map_inv]; exact ih.inv_left
  have hstep2 : ∀ u ∈ P, ∀ v ∈ P, Commute (π u) (π v) := by
    intro u hu v hv
    induction hv using Subgroup.closure_induction with
    | mem y hy => exact hstep1 u hu y hy
    | one => rw [map_one]; exact Commute.one_right _
    | mul y y' _ _ ih ih' => rw [map_mul]; exact ih.mul_right ih'
    | inv y _ ih => rw [map_inv]; exact ih.inv_right
  have hpow : ∀ u ∈ P, ∀ v ∈ P, (u * v) ^ 5 = u ^ 5 * v ^ 5 := by
    intro u hu v hv
    have hc : π (u * v) = π (v * u) := by rw [map_mul, map_mul]; exact (hstep2 u hu v hv).eq
    have hd : (u * v)⁻¹ * (v * u) ∈ Z := QuotientGroup.eq.1 hc
    set d := (u * v)⁻¹ * (v * u) with hdd
    have hdc : ∀ g : G, g * d = d * g := by
      obtain ⟨k, hk⟩ := mem_zpowers_iff.1 hd
      intro g; rw [← hk]; exact hZc g k
    have h : v * u = d * (u * v) := by
      rw [← hdc (u * v)]; exact (mul_inv_cancel_left (u * v) (v * u)).symm
    have := mul_pow_of_central_comm hdc h 5
    rw [this]
    have h5 : d ^ 5 = 1 := zpowers_pow_five hz5 hd
    have : (5 : ℕ).choose 2 = 5 * 2 := by decide
    rw [this, pow_mul, h5, one_pow, one_mul]
  have hexp : ∀ g ∈ P, g ^ 5 = 1 := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx => rcases hx with rfl | rfl | rfl <;> assumption
    | one => exact one_pow _
    | mul x y hx hy ihx ihy => rw [hpow x hx y hy, ihx, ihy, one_mul]
    | inv x _ ih => rw [inv_pow, ih, inv_one]
  -- lower bound for the order of `P`
  have red : ∀ c : G, c ^ 5 = 1 → ∀ n : ℕ, c ^ n = c ^ (n % 5) := fun c hc n => by
    conv_lhs => rw [← Nat.mod_add_div n 5, pow_add, pow_mul, hc, one_pow, mul_one]
  have hreorder : ∀ (x y : G ⧸ Z), Commute x y → ∀ a b c d : ℕ,
      x ^ a * y ^ b * (x ^ c * y ^ d) = x ^ (a + c) * y ^ (b + d) := by
    intro x y hxy a b c d
    have e : y ^ b * x ^ c = x ^ c * y ^ b := (Commute.pow_pow hxy.symm b c).eq
    calc x ^ a * y ^ b * (x ^ c * y ^ d) = x ^ a * (y ^ b * x ^ c) * y ^ d := by simp only [mul_assoc]
      _ = x ^ a * (x ^ c * y ^ b) * y ^ d := by rw [e]
      _ = x ^ (a + c) * y ^ (b + d) := by rw [pow_add, pow_add]; simp only [mul_assoc]
  have hord : orderOf z = 5 := orderOf_eq_prime hz5 hz1
  have hlow : 125 ≤ Nat.card P := by
    let f : Fin 5 × Fin 5 × Fin 5 → P := fun t =>
      ⟨c₁ ^ (t.1 : ℕ) * c₂ ^ (t.2.1 : ℕ) * z ^ (t.2.2 : ℕ),
        mul_mem (mul_mem (pow_mem hc₁P _) (pow_mem hc₂P _)) (pow_mem hzP _)⟩
    have hf : Function.Injective f := by
      rintro ⟨a, b, m⟩ ⟨a', b', m'⟩ h
      have h' : c₁ ^ (a : ℕ) * c₂ ^ (b : ℕ) * z ^ (m : ℕ) =
          c₁ ^ (a' : ℕ) * c₂ ^ (b' : ℕ) * z ^ (m' : ℕ) := congrArg Subtype.val h
      have hq : π c₁ ^ (a : ℕ) * π c₂ ^ (b : ℕ) = π c₁ ^ (a' : ℕ) * π c₂ ^ (b' : ℕ) := by
        have := congrArg π h'
        simpa [hπz] using this
      have ha' := a'.2
      have hb' := b'.2
      have h51 : π c₁ ^ 5 = 1 := by rw [← map_pow, h1, map_one]
      have h52 : π c₂ ^ 5 = 1 := by rw [← map_pow, h2, map_one]
      have hone : π (c₁ ^ ((a : ℕ) + (5 - a')) * c₂ ^ ((b : ℕ) + (5 - b'))) = 1 := by
        rw [map_mul, map_pow, map_pow]
        calc π c₁ ^ ((a : ℕ) + (5 - a')) * π c₂ ^ ((b : ℕ) + (5 - b'))
            = π c₁ ^ (a : ℕ) * π c₂ ^ (b : ℕ) * (π c₁ ^ (5 - (a' : ℕ)) * π c₂ ^ (5 - (b' : ℕ))) :=
              (hreorder _ _ hπc _ _ _ _).symm
          _ = π c₁ ^ (a' : ℕ) * π c₂ ^ (b' : ℕ) * (π c₁ ^ (5 - (a' : ℕ)) * π c₂ ^ (5 - (b' : ℕ))) := by
              rw [hq]
          _ = π c₁ ^ ((a' : ℕ) + (5 - a')) * π c₂ ^ ((b' : ℕ) + (5 - b')) := hreorder _ _ hπc _ _ _ _
          _ = 1 := by
              rw [Nat.add_sub_cancel' ha'.le, Nat.add_sub_cancel' hb'.le, h51, h52, one_mul]
      have hmem := (QuotientGroup.eq_one_iff _).1 hone
      rw [red c₁ h1, red c₂ h2] at hmem
      have := hind _ _ (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)) hmem
      have haa : (a : ℕ) = a' := by have := a.2; omega
      have hbb : (b : ℕ) = b' := by have := b.2; omega
      rw [haa, hbb] at h'
      have hzz : z ^ (m : ℕ) = z ^ (m' : ℕ) := mul_left_cancel h'
      have hmm : (m : ℕ) = m' :=
        pow_injOn_Iio_orderOf (x := z) (by rw [hord]; exact m.2) (by rw [hord]; exact m'.2) hzz
      exact Prod.ext (Fin.ext haa) (Prod.ext (Fin.ext hbb) (Fin.ext hmm))
    have := Nat.card_le_card_of_injective f hf
    simpa [Nat.card_prod] using this
  have hPp : IsPGroup 5 P := fun g => ⟨1, Subtype.ext (by simpa using hexp g.1 g.2)⟩
  have hPc : Nat.card P = 125 := by
    obtain ⟨n, hn⟩ := hPp.exists_card_eq
    have hdvd : Nat.card P ∣ Nat.card G := Subgroup.card_subgroup_dvd_card P
    rw [hn, hcard] at hdvd
    have hcop : Nat.Coprime (5 ^ n) m :=
      Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 hm)
    have := Nat.le_of_dvd (by norm_num) (hcop.dvd_of_dvd_mul_right hdvd)
    omega
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero 5)
  have hfac : (Nat.card G).factorization 5 = 3 := by
    rw [hcard, Nat.factorization_mul (by norm_num) hm0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hm, show (125 : ℕ) = 5 ^ 3 by norm_num,
      Nat.Prime.factorization_pow (by norm_num)]
    simp
  let PS : Sylow 5 G := Sylow.ofCard P (by rw [hPc, hfac]; norm_num)
  intro g ⟨n, hn⟩
  have hg : IsPGroup 5 (zpowers g) := by
    refine IsPGroup.of_card_dvd_pow (n := n) ?_
    rw [Nat.card_zpowers]; exact orderOf_dvd_of_pow_eq_one hn
  obtain ⟨Q, hQ⟩ := hg.exists_le_sylow
  obtain ⟨h, hh⟩ := MulAction.exists_smul_eq G PS Q
  have hgm : g ∈ MulAut.conj h • (PS : Subgroup G) := by
    rw [← Sylow.coe_subgroup_smul, hh]; exact hQ (mem_zpowers g)
  obtain ⟨s, hs, hsg⟩ := Subgroup.mem_smul_pointwise_iff_exists _ _ _ |>.1 hgm
  have hs5 : s ^ 5 = 1 := hexp s hs
  rw [← hsg]
  show (h * s * h⁻¹) ^ 5 = 1
  rw [conj_pow, hs5]; simp

end CFSG.LeanEval.Ore.BD.P5B

namespace CFSG.LeanEval.Ore.M.C5B.Gmat

open CFSG.Monster CFSG.Monster.AxisCount CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Open CFSG.Monster.Generated CFSG.LeanEval.Ore.M.NonReal

/-- **Lifts of the Sylow `5`-subgroup of `Γ = 2.J₂`** (proved in `MLoc/C5B/No25/Lifts`).  Two elements `c₁, c₂` of
`Cs = C_H(w)` of order `5` (explicit words in `a, b` mapping to the matrices `Lat5 i₁, Lat5 i₂` of
`T5Data`), with `[c₁, c₂] ∈ ⟨z⟩`, such that the `25` products `c₁^a c₂^b` (`a, b < 5`) are pairwise
distinct modulo `⟨z⟩` (equivalently `c₁^a c₂^b ∈ ⟨z⟩ → a = b = 0`). -/
theorem exists_Lat5_lifts : ∃ c₁ c₂ : HG, c₁ ∈ JS.Cs ∧ c₂ ∈ JS.Cs ∧ c₁ ^ 5 = 1 ∧ c₂ ^ 5 = 1 ∧
    c₁ * c₂ * c₁⁻¹ * c₂⁻¹ ∈ Subgroup.zpowers DG.z ∧
    ∀ a b : ℕ, a < 5 → b < 5 → c₁ ^ a * c₂ ^ b ∈ Subgroup.zpowers DG.z → a = 0 ∧ b = 0 :=
  exists_Lat5_lifts_pf

end CFSG.LeanEval.Ore.M.C5B.Gmat
