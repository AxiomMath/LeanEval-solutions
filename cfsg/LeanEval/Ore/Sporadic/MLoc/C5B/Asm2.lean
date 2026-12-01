module

public import LeanEval.Ore.Sporadic.MLoc.C5B.Asm1

/-!
# C(5B), assembly II: fixed points of involutions on `M / K` for an abelian odd quotient
-/

public section

namespace CFSG.LeanEval.Ore.M.C5B

variable {M : Type*} [Group M]

/-- the automorphism of `M ⧸ K` induced by an automorphism preserving `K` -/
@[expose] def quotAut (K : Subgroup M) [K.Normal] (φ : M ≃* M) (hK : ∀ k ∈ K, φ k = k) :
    M ⧸ K ≃* M ⧸ K :=
  QuotientGroup.congr K K φ (by
    ext x
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
    constructor
    · rintro ⟨y, hy, rfl⟩
      change φ y ∈ K
      rw [hK y hy]; exact hy
    · intro hx
      exact ⟨x, hx, hK x hx⟩)

/-- `quotAut` acts on the class of `m` by the class of `φ m`. -/
@[simp] theorem quotAut_mk (K : Subgroup M) [K.Normal] (φ : M ≃* M) (hK : ∀ k ∈ K, φ k = k)
    (x : M) : quotAut K φ hK (QuotientGroup.mk x) = QuotientGroup.mk (φ x) := rfl

/-- fixed points of an involution on `M ⧸ K` lift: `|fix (φ̄)|·|K| = |fix φ|` -/
theorem card_fixAut_quot [Finite M] (K : Subgroup M) [K.Normal] (φ : M ≃* M)
    (hφ : ∀ x, φ (φ x) = x) (hK : ∀ k ∈ K, φ k = k) (hKodd : ∀ k ∈ K, Odd (orderOf k)) :
    Nat.card ↥(fixAut (quotAut K φ hK)) * Nat.card K = Nat.card ↥(fixAut φ) := by
  let f : ↥(fixAut φ) →* M ⧸ K := (QuotientGroup.mk' K).comp (fixAut φ).subtype
  have hf : ∀ x : ↥(fixAut φ), f x ∈ fixAut (quotAut K φ hK) := by
    intro x
    rw [mem_fixAut]
    show quotAut K φ hK (QuotientGroup.mk (x : M)) = QuotientGroup.mk (x : M)
    rw [quotAut_mk, mem_fixAut.1 x.2]
  let ψ : ↥(fixAut φ) →* ↥(fixAut (quotAut K φ hK)) := f.codRestrict _ hf
  have hsurj : Function.Surjective ψ := by
    rintro ⟨q, hq⟩
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective q
    have h1 : quotAut K φ hK (QuotientGroup.mk n) = QuotientGroup.mk n := mem_fixAut.1 hq
    rw [quotAut_mk, QuotientGroup.eq] at h1
    set k0 : M := (φ n)⁻¹ * n with hk0
    have hk0K : k0 ∈ K := h1
    have e1 : n = φ n * k0 := by rw [hk0]; group
    have e2 : φ n = n * k0 := by
      have := congrArg φ e1
      rw [map_mul, hφ, hK k0 hk0K] at this
      exact this
    have e3 : k0 * k0 = 1 := by
      have : n = n * k0 * k0 := by
        calc n = φ n * k0 := e1
          _ = n * k0 * k0 := by rw [e2]
      calc k0 * k0 = n⁻¹ * (n * k0 * k0) := by group
        _ = 1 := by rw [← this]; group
    have e4 : k0 = 1 := by
      have hd : orderOf k0 ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [pow_two]; exact e3)
      have ho := hKodd k0 hk0K
      rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).1 hd with h | h
      · exact orderOf_eq_one_iff.1 h
      · rw [h] at ho; exact absurd ho (by decide)
    have e5 : φ n = n := by rw [e2, e4, mul_one]
    refine ⟨⟨n, mem_fixAut.2 e5⟩, ?_⟩
    apply Subtype.ext
    rfl
  have hker : Nat.card ψ.ker = Nat.card K := by
    refine Nat.card_congr
      { toFun := fun x => ⟨(x.1 : M), ?_⟩
        invFun := fun k => ⟨⟨(k : M), mem_fixAut.2 (hK k k.2)⟩, ?_⟩
        left_inv := fun x => rfl
        right_inv := fun k => rfl }
    · have := x.2
      rw [MonoidHom.mem_ker] at this
      have h2 := congrArg Subtype.val this
      exact (QuotientGroup.eq_one_iff _).1 h2
    · rw [MonoidHom.mem_ker]
      apply Subtype.ext
      exact (QuotientGroup.eq_one_iff _).2 k.2
  have h1 := Subgroup.card_ker_mul_card_range ψ
  have hr : Nat.card ψ.range = Nat.card ↥(fixAut (quotAut K φ hK)) := by
    rw [MonoidHom.range_eq_top.2 hsurj]; exact Subgroup.card_top
  rw [hker, hr] at h1
  rw [← h1, mul_comm]

end CFSG.LeanEval.Ore.M.C5B
