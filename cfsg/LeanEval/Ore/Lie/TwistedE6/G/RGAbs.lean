module

public import LeanEval.Ore.Lie.ExcSmall.ParabolicEG
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Tactic.Group

/-!
# Relative Gauss–Lang (RG) with an arbitrary torus part, abstractly (twisted ²E₆ skeleton)

Pure group theory.  `G` a finite-radical group, `Rp`, `Rm` the radicals of a parabolic and its
opposite, `L` the Levi (normalising both) and `G1 ≤ L` its semisimple part containing the unipotent
parts `vl`, `ul` of the Gauss decomposition.  If `k g k⁻¹ = x · (vl · t · ul) · y` (`x ∈ Rm`,
`y ∈ Rp`) and the torus part `t = a · b · D` has a *coset datum* (central `a b ∈ L`, `S D ∈ G1`,
`ε = ±1`, `ω ∈ G`, fpf conditions, and covering of `G1` by `{P S P⁻¹ · Q S^ε Q⁻¹}`) then `g` is a
commutator.  This is `rg_coset_mem_commutatorSet` of `ExcResidue/RGCoset.lean` with the matrix
group replaced by an arbitrary group, so it applies to `fixedGroup k θ`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LeanEval.Ore

variable {G : Type*} [Group G]

/-- **Coset factorisation in the Levi.**  `ℓ = vl · t · ul` with `t = a b D` factors as `c₀ · d₀`,
`c₀ = P (a S) P⁻¹`, `d₀ = n c₀⁻¹ n⁻¹`, both in `L`, with `c₀` fixed-point-free on `Rm` and `d₀` on `Rp`. -/
theorem coset_factor_abs (Rp Rm L G1 : Subgroup G)
    (hG1L : G1 ≤ L) (hLp : L ≤ Subgroup.normalizer (Rp : Set G))
    (hLm : L ≤ Subgroup.normalizer (Rm : Set G))
    (vl ul t a b ω S D : G) (ε : ℤ)
    (hvl : vl ∈ G1) (hul : ul ∈ G1)
    (haL : a ∈ L) (hbL : b ∈ L)
    (hac : ∀ w ∈ L, a * w = w * a) (hbc : ∀ w ∈ L, b * w = w * b)
    (hS : S ∈ G1) (hD : D ∈ G1) (hteq : t = a * b * D)
    (hfpfC : ∀ z ∈ Rm, (a * S) * z = z * (a * S) → z = 1)
    (hfpfE : ∀ z ∈ Rp, (b * S ^ ε) * z = z * (b * S ^ ε) → z = 1)
    (hω : ω * (a * S)⁻¹ * ω⁻¹ = b * S ^ ε)
    (hcov : ∀ A ∈ G1, ∃ P ∈ G1, ∃ Q ∈ G1, A = P * S * P⁻¹ * (Q * S ^ ε * Q⁻¹)) :
    ∃ c₀ d₀ n : G, c₀ ∈ L ∧ d₀ ∈ L ∧ vl * t * ul = c₀ * d₀ ∧ d₀ = n * c₀⁻¹ * n⁻¹ ∧
      (∀ z ∈ Rm, c₀ * z = z * c₀ → z = 1) ∧ (∀ z ∈ Rp, d₀ * z = z * d₀ → z = 1) := by
  obtain ⟨P, hP, Q, hQ, hA⟩ := hcov (vl * D * ul) (G1.mul_mem (G1.mul_mem hvl hD) hul)
  have hSL : S ∈ L := hG1L hS
  have hPL : P ∈ L := hG1L hP
  have hQL : Q ∈ L := hG1L hQ
  have hvlL : vl ∈ L := hG1L hvl
  have hsε : S ^ ε ∈ L := zpow_mem hSL ε
  set c₀ : G := P * (a * S) * P⁻¹ with hc₀
  set d₀ : G := Q * (b * S ^ ε) * Q⁻¹ with hd₀
  have hcd : vl * t * ul = c₀ * d₀ := by
    have hab : vl * (a * b) = (a * b) * vl := by
      rw [← mul_assoc, ← hac _ hvlL, mul_assoc, ← hbc _ hvlL, ← mul_assoc]
    have e1 : vl * (a * b * D) * ul = a * b * (vl * D * ul) := by
      calc vl * (a * b * D) * ul = (vl * (a * b)) * D * ul := by group
        _ = ((a * b) * vl) * D * ul := by rw [hab]
        _ = a * b * (vl * D * ul) := by group
    have hap : a * P = P * a := hac _ hPL
    have hbq : b * Q = Q * b := hbc _ hQL
    have hbps : b * (P * S * P⁻¹) = (P * S * P⁻¹) * b :=
      hbc _ (L.mul_mem (L.mul_mem hPL hSL) (L.inv_mem hPL))
    have h1 : c₀ = a * (P * S * P⁻¹) := by
      simp only [hc₀]
      calc P * (a * S) * P⁻¹ = (P * a) * S * P⁻¹ := by group
        _ = (a * P) * S * P⁻¹ := by rw [hap]
        _ = _ := by group
    have h2 : d₀ = b * (Q * S ^ ε * Q⁻¹) := by
      simp only [hd₀]
      calc Q * (b * S ^ ε) * Q⁻¹ = (Q * b) * S ^ ε * Q⁻¹ := by group
        _ = (b * Q) * S ^ ε * Q⁻¹ := by rw [hbq]
        _ = _ := by group
    rw [hteq, e1, hA, h1, h2]
    calc a * b * (P * S * P⁻¹ * (Q * S ^ ε * Q⁻¹))
        = a * (b * (P * S * P⁻¹)) * (Q * S ^ ε * Q⁻¹) := by group
      _ = a * ((P * S * P⁻¹) * b) * (Q * S ^ ε * Q⁻¹) := by rw [hbps]
      _ = _ := by group
  have hdn : d₀ = (Q * ω * P⁻¹) * c₀⁻¹ * (Q * ω * P⁻¹)⁻¹ := by
    calc d₀ = Q * (ω * (a * S)⁻¹ * ω⁻¹) * Q⁻¹ := by rw [hω]
      _ = _ := by simp only [hc₀]; group
  have hcL : c₀ ∈ L := L.mul_mem (L.mul_mem hPL (L.mul_mem haL hSL)) (L.inv_mem hPL)
  have hdL : d₀ ∈ L :=
    L.mul_mem (L.mul_mem hQL (L.mul_mem hbL hsε)) (L.inv_mem hQL)
  refine ⟨c₀, d₀, Q * ω * P⁻¹, hcL, hdL, hcd, hdn, ?_, ?_⟩
  · intro z hz hcz
    have hz'' : P⁻¹ * z * P ∈ Rm := by
      have := (Subgroup.mem_normalizer_iff.1 (hLm (L.inv_mem hPL)) z).1 hz
      simpa using this
    have h2 : (a * S) * (P⁻¹ * z * P) = (P⁻¹ * z * P) * (a * S) := by
      have e1 : (a * S) * (P⁻¹ * z * P) = P⁻¹ * (c₀ * z) * P := by simp only [hc₀]; group
      have e2 : (P⁻¹ * z * P) * (a * S) = P⁻¹ * (z * c₀) * P := by simp only [hc₀]; group
      rw [e1, e2, hcz]
    have h4 := hfpfC _ hz'' h2
    have : z = P * (P⁻¹ * z * P) * P⁻¹ := by group
    rw [this, h4]; simp
  · intro z hz hdz
    have hz'' : Q⁻¹ * z * Q ∈ Rp := by
      have := (Subgroup.mem_normalizer_iff.1 (hLp (L.inv_mem hQL)) z).1 hz
      simpa using this
    have h2 : (b * S ^ ε) * (Q⁻¹ * z * Q) = (Q⁻¹ * z * Q) * (b * S ^ ε) := by
      have e1 : (b * S ^ ε) * (Q⁻¹ * z * Q) = Q⁻¹ * (d₀ * z) * Q := by simp only [hd₀]; group
      have e2 : (Q⁻¹ * z * Q) * (b * S ^ ε) = Q⁻¹ * (z * d₀) * Q := by simp only [hd₀]; group
      rw [e1, e2, hdz]
    have h4 := hfpfE _ hz'' h2
    have : z = Q * (Q⁻¹ * z * Q) * Q⁻¹ := by group
    rw [this, h4]; simp

/-- **Parabolic RG step** (no coset data): `g ~ x ℓ y` with `ℓ = c d`, `d = n c⁻¹ n⁻¹`,
`c`/`d` fpf on `Rm`/`Rp` implies `g` is a commutator. -/
theorem rg_of_levi_factor (Rp Rm L : Subgroup G) [Finite Rp] [Finite Rm]
    (hLp : L ≤ Subgroup.normalizer (Rp : Set G)) (hLm : L ≤ Subgroup.normalizer (Rm : Set G))
    (g kk x y ℓ c d n : G) (hx : x ∈ Rm) (hy : y ∈ Rp)
    (hgauss : kk * g * kk⁻¹ = x * ℓ * y) (hℓ : ℓ = c * d) (hcL : c ∈ L) (hdL : d ∈ L)
    (hdn : d = n * c⁻¹ * n⁻¹)
    (hcf : ∀ z ∈ Rm, c * z = z * c → z = 1) (hdf : ∀ z ∈ Rp, d * z = z * d → z = 1) :
    g ∈ commutatorSet G :=
  mem_commutatorSet_of_parabolic Rp Rm g ⟨kk, x, c, d, n, y, hx, hy, by rw [hgauss, hℓ],
    hdn, hLm hcL, hLp hdL, hcf, hdf⟩

theorem rg_coset_abs (Rp Rm L G1 : Subgroup G) [Finite Rp] [Finite Rm]
    (hG1L : G1 ≤ L) (hLp : L ≤ Subgroup.normalizer (Rp : Set G))
    (hLm : L ≤ Subgroup.normalizer (Rm : Set G))
    (g kk x y vl ul t a b ω S D : G) (ε : ℤ)
    (hx : x ∈ Rm) (hy : y ∈ Rp) (hvl : vl ∈ G1) (hul : ul ∈ G1)
    (hgauss : kk * g * kk⁻¹ = x * (vl * t * ul) * y)
    (haL : a ∈ L) (hbL : b ∈ L)
    (hac : ∀ w ∈ L, a * w = w * a) (hbc : ∀ w ∈ L, b * w = w * b)
    (hS : S ∈ G1) (hD : D ∈ G1) (hteq : t = a * b * D)
    (hfpfC : ∀ z ∈ Rm, (a * S) * z = z * (a * S) → z = 1)
    (hfpfE : ∀ z ∈ Rp, (b * S ^ ε) * z = z * (b * S ^ ε) → z = 1)
    (hω : ω * (a * S)⁻¹ * ω⁻¹ = b * S ^ ε)
    (hcov : ∀ A ∈ G1, ∃ P ∈ G1, ∃ Q ∈ G1, A = P * S * P⁻¹ * (Q * S ^ ε * Q⁻¹)) :
    g ∈ commutatorSet G := by
  obtain ⟨c₀, d₀, n, hcL, hdL, hcd, hdn, hcf, hdf⟩ := coset_factor_abs Rp Rm L G1 hG1L hLp hLm
    vl ul t a b ω S D ε hvl hul haL hbL hac hbc hS hD hteq hfpfC hfpfE hω hcov
  exact rg_of_levi_factor Rp Rm L hLp hLm g kk x y _ c₀ d₀ n hx hy hgauss hcd hcL hdL hdn hcf hdf

/-- **Class-product factorisation (no centrality).**  If `ℓ = (P c P⁻¹)(Q e Q⁻¹)` with `P Q c e ∈ L`,
`ω c⁻¹ ω⁻¹ = e`, `c` fpf on `Rm`, `e` fpf on `Rp`, then `ℓ = c₀ d₀`, `d₀ = n c₀⁻¹ n⁻¹`, with `c₀`
fpf on `Rm` and `d₀` on `Rp`.  Only normalisation of `Rm`, `Rp` by `L` is used: `c`, `e` may lie in
*any* coset of the semisimple part of `L`. -/
theorem levi_factor_of_class_product (Rp Rm L : Subgroup G)
    (hLp : L ≤ Subgroup.normalizer (Rp : Set G)) (hLm : L ≤ Subgroup.normalizer (Rm : Set G))
    (ℓ c e ω P Q : G) (hc : c ∈ L) (he : e ∈ L) (hP : P ∈ L) (hQ : Q ∈ L)
    (hℓ : ℓ = P * c * P⁻¹ * (Q * e * Q⁻¹)) (hω : ω * c⁻¹ * ω⁻¹ = e)
    (hfc : ∀ z ∈ Rm, c * z = z * c → z = 1) (hfe : ∀ z ∈ Rp, e * z = z * e → z = 1) :
    ∃ c₀ ∈ L, ∃ d₀ ∈ L, ∃ n : G, ℓ = c₀ * d₀ ∧ d₀ = n * c₀⁻¹ * n⁻¹ ∧
      (∀ z ∈ Rm, c₀ * z = z * c₀ → z = 1) ∧ (∀ z ∈ Rp, d₀ * z = z * d₀ → z = 1) := by
  refine ⟨P * c * P⁻¹, L.mul_mem (L.mul_mem hP hc) (L.inv_mem hP), Q * e * Q⁻¹,
    L.mul_mem (L.mul_mem hQ he) (L.inv_mem hQ), Q * ω * P⁻¹, hℓ, ?_, ?_, ?_⟩
  · calc Q * e * Q⁻¹ = Q * (ω * c⁻¹ * ω⁻¹) * Q⁻¹ := by rw [hω]
      _ = _ := by group
  · intro z hz hcz
    have hz'' : P⁻¹ * z * P ∈ Rm := by
      have := (Subgroup.mem_normalizer_iff.1 (hLm (L.inv_mem hP)) z).1 hz
      simpa using this
    have h2 : c * (P⁻¹ * z * P) = (P⁻¹ * z * P) * c := by
      have e1 : c * (P⁻¹ * z * P) = P⁻¹ * ((P * c * P⁻¹) * z) * P := by group
      have e2 : (P⁻¹ * z * P) * c = P⁻¹ * (z * (P * c * P⁻¹)) * P := by group
      rw [e1, e2, hcz]
    have h4 := hfc _ hz'' h2
    have : z = P * (P⁻¹ * z * P) * P⁻¹ := by group
    rw [this, h4]; simp
  · intro z hz hdz
    have hz'' : Q⁻¹ * z * Q ∈ Rp := by
      have := (Subgroup.mem_normalizer_iff.1 (hLp (L.inv_mem hQ)) z).1 hz
      simpa using this
    have h2 : e * (Q⁻¹ * z * Q) = (Q⁻¹ * z * Q) * e := by
      have e1 : e * (Q⁻¹ * z * Q) = Q⁻¹ * ((Q * e * Q⁻¹) * z) * Q := by group
      have e2 : (Q⁻¹ * z * Q) * e = Q⁻¹ * (z * (Q * e * Q⁻¹)) * Q := by group
      rw [e1, e2, hdz]
    have h4 := hfe _ hz'' h2
    have : z = Q * (Q⁻¹ * z * Q) * Q⁻¹ := by group
    rw [this, h4]; simp

end CFSG.LeanEval.Ore.TwistedE6Core
