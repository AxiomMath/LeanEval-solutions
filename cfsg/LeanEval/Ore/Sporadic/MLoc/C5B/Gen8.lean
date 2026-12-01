module

public import LeanEval.Ore.Sporadic.MLoc.C5B.Gen7

/-!
# C(5B), generic group theory VIII: the Sylow `r`-subgroup of `N` (`r ∤ |Z|`) is bounded by the centralisers of `a, b, ab`
-/

public section

namespace CFSG.LeanEval.Ore.M.C5B

variable {G : Type*} [Group G]

/-- Sylow `r`-bound: for commuting involutions `a`, `b` normalising an odd-order subgroup `N` with `[N, N] ≤ Z`, `Z` central and `r ∤ |Z|`, the `r`-part of `|N|` is at most the product of the `r`-parts of the bounds `Ca`, `Cb`, `Cc` on `|C(a)|`, `|C(b)|`, `|C(ab)|`. -/
theorem sylow_r_bound [Finite G] {N Z : Subgroup G} {a b : G} (ha : a⁻¹ = a) (hb : b⁻¹ = b)
    (hab : a * b = b * a) (haN : ∀ n ∈ N, a * n * a⁻¹ ∈ N) (hbN : ∀ n ∈ N, b * n * b⁻¹ ∈ N)
    (hZc : ∀ z ∈ Z, ∀ g : G, z * g = g * z)
    (hcomm : ∀ n ∈ N, ∀ m ∈ N, n * m * n⁻¹ * m⁻¹ ∈ Z)
    (hodd : ∀ n ∈ N, Odd (orderOf n)) {r : ℕ} [Fact r.Prime] (hrZ : ¬ r ∣ Nat.card Z)
    {Ca Cb Cc : ℕ} (hCa0 : Ca ≠ 0) (hCb0 : Cb ≠ 0) (hCc0 : Cc ≠ 0)
    (hCa : Nat.card (Subgroup.centralizer ({a} : Set G)) ∣ Ca)
    (hCb : Nat.card (Subgroup.centralizer ({b} : Set G)) ∣ Cb)
    (hCc : Nat.card (Subgroup.centralizer ({a * b} : Set G)) ∣ Cc) :
    r ^ (Nat.card N).factorization r ≤
      r ^ Ca.factorization r * r ^ Cb.factorization r * r ^ Cc.factorization r := by
  have hnil : Group.IsNilpotent ↥N := isNilpotent_of_comm_central hZc hcomm
  obtain ⟨S⟩ : Nonempty (Sylow r ↥N) := inferInstance
  have hall := (Group.isNilpotent_of_finite_tfae (G := ↥N)).out 1 4
  have hnorm : (S : Subgroup ↥N).Normal := hall.mp hnil r inferInstance S
  have hchar : (S : Subgroup ↥N).Characteristic := Sylow.characteristic_of_normal S hnorm
  set P : Subgroup ↥N := (S : Subgroup ↥N) with hPdef
  have hPp : IsPGroup r P := S.isPGroup'
  have hinv : ∀ φ : ↥N ≃* ↥N, ∀ x ∈ P, φ x ∈ P := by
    intro φ x hx
    have h1 : x ∈ P.comap φ.toMonoidHom := by rw [hchar.fixed φ]; exact hx
    exact h1
  -- abelian
  have hPab : ∀ x ∈ P, ∀ y ∈ P, x * y = y * x := by
    intro x hx y hy
    have hq : x * y * x⁻¹ * y⁻¹ ∈ P := P.mul_mem (P.mul_mem (P.mul_mem hx hy) (P.inv_mem hx))
      (P.inv_mem hy)
    have hZq : (((x * y * x⁻¹ * y⁻¹ : ↥N)) : G) ∈ Z := by
      have := hcomm x x.2 y y.2
      simpa using this
    obtain ⟨k, hk⟩ := hPp ⟨_, hq⟩
    have h1 : orderOf (((x * y * x⁻¹ * y⁻¹ : ↥N)) : G) ∣ r ^ k := by
      rw [Subgroup.orderOf_coe]
      have : orderOf (x * y * x⁻¹ * y⁻¹) = orderOf (⟨_, hq⟩ : P) := by
        exact (Subgroup.orderOf_mk _ _).symm
      rw [this]
      exact orderOf_dvd_of_pow_eq_one hk
    have h2 : orderOf (((x * y * x⁻¹ * y⁻¹ : ↥N)) : G) ∣ Nat.card Z := by
      have := orderOf_dvd_natCard (⟨_, hZq⟩ : Z)
      rwa [← Subgroup.orderOf_coe] at this
    obtain ⟨i, hi, hio⟩ := (Nat.dvd_prime_pow (Fact.out : r.Prime)).1 h1
    have : i = 0 := by
      by_contra hne
      apply hrZ
      refine dvd_trans ?_ h2
      rw [hio]
      exact dvd_pow_self r hne
    rw [this, pow_zero, orderOf_eq_one_iff] at hio
    have hone : x * y * x⁻¹ * y⁻¹ = 1 := Subtype.ext hio
    calc x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
      _ = y * x := by rw [hone, one_mul]
  have hPodd : ∀ x ∈ P, Odd (orderOf x) := by
    intro x hx
    rw [← Subgroup.orderOf_coe]
    exact hodd _ x.2
  let α := conjAut a ha haN
  let β := conjAut b hb hbN
  have hα : ∀ x, α (α x) = x := conjAut_conjAut ha haN
  have hβ : ∀ x, β (β x) = x := conjAut_conjAut hb hbN
  have hαβ : ∀ x, α (β x) = β (α x) := conjAut_comm ha hb hab haN hbN
  have key := abelian_sylow_bound P hPab hPodd α β hα hβ hαβ (hinv α) (hinv β)
  have hcard : Nat.card P = r ^ (Nat.card N).factorization r := by
    have := S.card_eq_multiplicity
    rw [this]
  rw [← hcard]
  refine key.trans (Nat.mul_le_mul (Nat.mul_le_mul ?_ ?_) ?_)
  · refine pgroup_fix_bound (P ⊓ fixAut α) (hPp.to_le inf_le_left) a ?_ hCa0 hCa
    intro x hx
    exact congrArg (fun z : ↥N => (z : G)) (mem_fixAut.1 hx.2)
  · refine pgroup_fix_bound (P ⊓ fixAut β) (hPp.to_le inf_le_left) b ?_ hCb0 hCb
    intro x hx
    exact congrArg (fun z : ↥N => (z : G)) (mem_fixAut.1 hx.2)
  · refine pgroup_fix_bound (P ⊓ fixAut (β.trans α)) (hPp.to_le inf_le_left) (a * b) ?_ hCc0 hCc
    intro x hx
    have := congrArg (fun z : ↥N => (z : G)) (mem_fixAut.1 hx.2)
    simp only [MulEquiv.trans_apply, conjAut_apply, α, β] at this
    calc a * b * (x : G) * (a * b)⁻¹ = a * (b * x * b⁻¹) * a⁻¹ := by group
      _ = x := this

end CFSG.LeanEval.Ore.M.C5B
