module

public import CFSG.LieType.Ree.ReeTorus
public import CFSG.LieType.Simplicity.ReeSmall

/-!
# A regular torus element of `²F₄`

The element `reeRegT u = T₀(u)·T₁(u³)` of the Ree torus.  `reeRegT_conj` computes its action on root
subgroups, `F4_charTable` (kernel-decided) bounds the character exponents of all positive roots, and
`not_dvd_regular` shows that `2θ²−1` does not divide the relevant exponent `A + θB`.  Together these give
`reeRegT_fpf`: for `m ≥ 2` the element acts fixed-point-freely on the unipotent radical.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps CFSG.LieType.Ree CFSG.LieType.Simplicity

/-- Simple root index of `F₄`. -/
@[expose] abbrev f4i (n : ℕ) (h : n < 4 := by decide) : Fin ReeTag.F4.tag.rank := ⟨n, h⟩

/-- Root table for the regular torus element `T₀(u)·T₁(u³)` of `²F₄`: the combined character
exponent is `A + θ B` with `A = c₀ + 3c₁`, `B = c₃ + 3c₂`, `cⱼ = ⟨αⱼ, β⟩`. -/
theorem F4_charTable : ∀ m < ReeTag.F4.tag.rootCertificate.roots.length,
    0 < height (ReeTag.F4.tag.rootCertificate.root m) →
      |ReeTag.F4.cartanPair (f4i 0) (ReeTag.F4.tag.rootCertificate.root m) +
        3 * ReeTag.F4.cartanPair (f4i 1) (ReeTag.F4.tag.rootCertificate.root m)| ≤ 5 ∧
      |ReeTag.F4.cartanPair (f4i 3) (ReeTag.F4.tag.rootCertificate.root m) +
        3 * ReeTag.F4.cartanPair (f4i 2) (ReeTag.F4.tag.rootCertificate.root m)| ≤ 6 ∧
      (ReeTag.F4.cartanPair (f4i 0) (ReeTag.F4.tag.rootCertificate.root m) +
        3 * ReeTag.F4.cartanPair (f4i 1) (ReeTag.F4.tag.rootCertificate.root m) ≠ 0 ∨
       ReeTag.F4.cartanPair (f4i 3) (ReeTag.F4.tag.rootCertificate.root m) +
        3 * ReeTag.F4.cartanPair (f4i 2) (ReeTag.F4.tag.rootCertificate.root m) ≠ 0) ∧
      ReeTag.F4.cartanPair (f4i 0) (ReeTag.F4.tag.rootCertificate.root m) +
        3 * ReeTag.F4.cartanPair (f4i 1) (ReeTag.F4.tag.rootCertificate.root m) +
        4 * (ReeTag.F4.cartanPair (f4i 3) (ReeTag.F4.tag.rootCertificate.root m) +
        3 * ReeTag.F4.cartanPair (f4i 2) (ReeTag.F4.tag.rootCertificate.root m)) ≠ 0 := by
  decide +kernel

/-- Arithmetic core of regularity: for `θ = 4` or `θ ≥ 8`, `2θ² − 1` does not divide `A + θB` when `|A| ≤ 5`, `|B| ≤ 6`, `(A,B) ≠ 0` and `A + 4B ≠ 0`. -/
theorem not_dvd_regular {θ A B : ℤ} (hθ : θ = 4 ∨ 8 ≤ θ) (hA : |A| ≤ 5) (hB : |B| ≤ 6)
    (h : A ≠ 0 ∨ B ≠ 0) (h4 : A + 4 * B ≠ 0) : ¬ (2 * θ ^ 2 - 1) ∣ (A + θ * B) := by
  intro hd
  have hA' := abs_le.1 hA
  have hB' := abs_le.1 hB
  have hθ4 : 4 ≤ θ := by omega
  have hlt : |A + θ * B| < 2 * θ ^ 2 - 1 := by
    rw [abs_lt]; constructor <;> nlinarith
  have h0 : A + θ * B = 0 := Int.eq_zero_of_abs_lt_dvd hd hlt
  rcases hθ with rfl | h8
  · exact h4 h0
  · have hA0 : A = 0 := by
      have : θ ∣ A := ⟨-B, by linarith⟩
      exact Int.eq_zero_of_abs_lt_dvd this (by rw [abs_lt]; constructor <;> linarith)
    subst hA0
    have : θ * B = 0 := by linarith
    have hB0 : B = 0 := by
      rcases mul_eq_zero.1 this with h1 | h1
      · omega
      · exact h1
    rcases h with h | h
    · exact h rfl
    · exact h hB0

variable {K : Type} [Field K] (a : ℕ)

/-- The regular torus element. -/
@[expose] def reeRegT (u : Kˣ) : adjointGroup ReeTag.F4.tag K :=
  ReeTag.F4.reeTorus a (f4i 0) u * ReeTag.F4.reeTorus a (f4i 1) (u ^ 3)

/-- Conjugation of a root element `x_β(c)` by `reeRegT a u` scales `c` by an explicit power of `u` (the character table of the regular torus element). -/
theorem reeRegT_conj (u : Kˣ) (β : Root ReeTag.F4.tag) (c : K) :
    reeRegT a u * (rootOperatorFamily ReeTag.F4.tag).eltElement β c * (reeRegT a u)⁻¹ =
      (rootOperatorFamily ReeTag.F4.tag).eltElement β
        ((((u ^ (ReeTag.F4.cartanPair (f4i 0) β.1 + ((2 ^ a : ℕ) : ℤ) * ReeTag.F4.cartanPair (f4i 3) β.1 +
          3 * (ReeTag.F4.cartanPair (f4i 1) β.1 + ((2 ^ a : ℕ) : ℤ) * ReeTag.F4.cartanPair (f4i 2) β.1)) : Kˣ)
            : K)) * c) := by
  have e : ∀ x y z : adjointGroup ReeTag.F4.tag K, (x * y) * z * (x * y)⁻¹ = x * (y * z * y⁻¹) * x⁻¹ :=
    fun x y z => by group
  rw [reeRegT, e, ReeTag.reeTorus_conj, ReeTag.reeTorus_conj]
  have hp : ReeTag.F4.perm (f4i 0) = f4i 3 := by decide
  have hp1 : ReeTag.F4.perm (f4i 1) = f4i 2 := by decide
  rw [hp, hp1]
  congr 1
  rw [← mul_assoc, ← Units.val_mul]
  congr 2
  rw [show (u ^ 3 : Kˣ) = u ^ (3 : ℤ) by simp, ← zpow_mul, ← zpow_add]
  congr 1

variable [Finite K] [CharP K ReeTag.F4.prime]

/-- `reeRegT a u` lies in the Cartan subgroup `H` of the adjoint group. -/
theorem reeRegT_mem_H (u : Kˣ) : reeRegT a u ∈ (nativeData ReeTag.F4.tag K).H :=
  mul_mem (ReeTag.F4.reeTorus_mem_H a _ u) (ReeTag.F4.reeTorus_mem_H a _ _)

/-- `reeRegT` is fixed by the Ree (Steinberg) endomorphism when `|K| = 2^(2a+1)`. -/
theorem reeRegT_mem_reeFixed (hK : Nat.card K = 2 ^ (2 * a + 1)) (u : Kˣ) :
    reeRegT a u ∈ reeFixed ReeTag.F4 K a :=
  mul_mem (ReeTag.F4.reeTorus_mem_reeFixed a hK (by decide : f4i 0 ∈ ReeTag.F4.longSet) u)
    (ReeTag.F4.reeTorus_mem_reeFixed a hK (by decide : f4i 1 ∈ ReeTag.F4.longSet) _)

omit [Finite K] [CharP K ReeTag.F4.prime] in
/-- For `a ≥ 2` and a generator `u` of `Kˣ`, the character of `reeRegT a u` on every positive root is nontrivial. -/
theorem reeRegT_char_ne_one (ha : 2 ≤ a) (hK : Nat.card K = 2 ^ (2 * a + 1)) {u : Kˣ}
    (hu : orderOf u = Nat.card K - 1) (β : Root ReeTag.F4.tag) (hβ : 0 < height β.1) :
    ((u ^ (ReeTag.F4.cartanPair (f4i 0) β.1 + ((2 ^ a : ℕ) : ℤ) * ReeTag.F4.cartanPair (f4i 3) β.1 +
      3 * (ReeTag.F4.cartanPair (f4i 1) β.1 + ((2 ^ a : ℕ) : ℤ) * ReeTag.F4.cartanPair (f4i 2) β.1))
      : Kˣ) : K) ≠ 1 := by
  have hm := F4_charTable (rootPos β) (rootPos_lt β) (by rw [root_rootPos]; exact hβ)
  rw [root_rootPos] at hm
  obtain ⟨hA, hB, hAB, h4⟩ := hm
  intro h1
  rw [Units.val_eq_one, ← orderOf_dvd_iff_zpow_eq_one, hu, hK] at h1
  have hθ : ((2 ^ a : ℕ) : ℤ) = 4 ∨ 8 ≤ ((2 ^ a : ℕ) : ℤ) := by
    push_cast
    rcases Nat.lt_or_ge a 3 with h | h
    · obtain rfl : a = 2 := by omega
      left; norm_num
    · right
      calc (8 : ℤ) = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) h
  have h1p : 1 ≤ 2 ^ (2 * a + 1) := Nat.one_le_two_pow
  have e : ((2 ^ (2 * a + 1) - 1 : ℕ) : ℤ) = 2 * ((2 ^ a : ℕ) : ℤ) ^ 2 - 1 := by
    rw [Nat.cast_sub h1p]
    push_cast
    ring
  rw [e] at h1
  refine not_dvd_regular hθ hA hB hAB h4 ?_
  convert h1 using 1
  ring

/-- `T₀(u) T₁(u³)` for `u` a generator of `Kˣ` acts fixed-point-freely on `U`. -/
theorem reeRegT_fpf (ha : 2 ≤ a) (hK : Nat.card K = 2 ^ (2 * a + 1)) {u : Kˣ}
    (hu : orderOf u = Nat.card K - 1) {x : adjointGroup ReeTag.F4.tag K}
    (hx : x ∈ (nativeData ReeTag.F4.tag K).U) (hc : reeRegT a u * x * (reeRegT a u)⁻¹ = x) :
    x = 1 :=
  eq_one_of_mem_U_of_forall_commute (A := {reeRegT a u}) 
    (by rintro _ rfl; exact reeRegT_mem_H a u)
    (fun β hβ y hy hyc => eq_one_of_conj_eltElement (reeRegT_char_ne_one a ha hK hu β hβ)
      (reeRegT_conj a u β) hy (hyc _ rfl))
    ReeTag.F4.isReduced_longWord ReeTag.F4.negCheck_longWord hx (by rintro _ rfl; exact hc)

end CFSG.LeanEval.Ore
