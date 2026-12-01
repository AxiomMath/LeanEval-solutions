module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.SR.G2U
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.SR.G2SL2
public import CFSG.Walter.Ree.Model.JTHyp

/-!
# Node `lf-SR-G2-decomp`: `²G₂(q) = ⟨z⟩-conjugate-block · U · U^n · U · U^n · U`

Bruhat (`reeGamma_G2_cases`) + `T ≤ ⟨z⟩ × ψ(SL₂)` + `SL₂ = U V U V U` + all involutions are conjugate
(`small_Ree_prime_field_involution_fusion`) show that every element is `w · p` with `w` in a
conjugate of `P = U U^n U U^n U` and `p ∈ P`.
-/

public noncomputable section

namespace NikolovSegal.Quasisimple.LargeField.SR

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree
  CFSG.Walter.Ree.Model NikolovSegal.Quasisimple NikolovSegal.Quasisimple.LargeField

variable {a : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.G2.prime]
  (hK : Nat.card K = 3 ^ (2 * a + 1)) {w₀ : WeylGroup ReeTag.G2.tag}
  (hw₀ : ∀ w, (coxeterSystem ReeTag.G2.tag).length w ≤ (coxeterSystem ReeTag.G2.tag).length w₀)

include hw₀ in
/-- `n = canonicalRep w₀` in the group. -/
@[expose] def nG : ReeTag.G2.reeGamma K a :=
  ⟨canonicalRep (coxeterSystem ReeTag.G2.tag) K w₀, ReeTag.canonicalRep_longest_mem_reeGamma hw₀⟩

include hK hw₀ in
/-- `ψ : SL₂(K) → ²G₂(K)` as a group homomorphism. -/
@[expose] def psiG : SL2 K →* ReeTag.G2.reeGamma K a :=
  (smallReePsi K a).codRestrict _ (smallReePsi_mem_reeGamma hK hw₀)

theorem coe_psiG (g : SL2 K) :
    ((psiG (a := a) hK hw₀ g : ReeTag.G2.reeGamma K a) : ModGL ReeTag.G2.tag K) =
      smallReePsi K a g := rfl

theorem psiG_uSL (b : K) : psiG (a := a) hK hw₀ (uSL b) = sU hK 0 b 0 :=
  Subtype.ext (smallReePsi_uSL b)

theorem psiG_WSL : psiG (a := a) hK hw₀ WSL = nG hw₀ :=
  Subtype.ext (smallReePsi_WSL hw₀)

/-- Unipotent sets. -/
@[expose] def Un : Set (ReeTag.G2.reeGamma K a) := MulAut.conj (nG hw₀) '' N0 hK

/-- `P = U U^n U U^n U`. -/
@[expose] def P5 : Set (ReeTag.G2.reeGamma K a) :=
  {x | ∃ x₁ ∈ N0 hK, ∃ y₂ ∈ Un hK hw₀, ∃ x₃ ∈ N0 hK, ∃ y₄ ∈ Un hK hw₀, ∃ x₅ ∈ N0 hK,
    x = x₁ * y₂ * x₃ * y₄ * x₅}

theorem N0_mul {x y : ReeTag.G2.reeGamma K a} (hx : x ∈ N0 hK) (hy : y ∈ N0 hK) :
    x * y ∈ N0 hK := by
  obtain ⟨t, b, c, rfl⟩ := hx
  obtain ⟨t', b', c', rfl⟩ := hy
  exact ⟨_, _, _, sU_mul hK _ _ _ _ _ _⟩

theorem sU_mem_N0 (t b c : K) : sU (a := a) hK t b c ∈ N0 hK := ⟨t, b, c, rfl⟩

theorem one_mem_N0 : (1 : ReeTag.G2.reeGamma K a) ∈ N0 hK := ⟨0, 0, 0, (sU_zero hK).symm⟩

theorem one_mem_P5 : (1 : ReeTag.G2.reeGamma K a) ∈ P5 hK hw₀ :=
  ⟨1, one_mem_N0 hK, 1, ⟨1, one_mem_N0 hK, by simp⟩, 1, one_mem_N0 hK, 1,
    ⟨1, one_mem_N0 hK, by simp⟩, 1, one_mem_N0 hK, by simp⟩

theorem psiG_mem_P5 (g : SL2 K) : psiG (a := a) hK hw₀ g ∈ P5 hK hw₀ := by
  obtain ⟨x₁, c₂, x₃, c₄, x₅, rfl⟩ := sr_five g
  have hv : ∀ c : K, psiG (a := a) hK hw₀ (vSL c) ∈ Un hK hw₀ := fun c =>
    ⟨sU hK 0 (-c) 0, sU_mem_N0 hK _ _ _, by
      rw [sr_vSL_eq_conj, map_mul, map_mul, map_inv, psiG_uSL, psiG_WSL]
      simp [MulAut.conj_apply]⟩
  refine ⟨psiG hK hw₀ (uSL x₁), ?_, psiG hK hw₀ (vSL c₂), hv c₂, psiG hK hw₀ (uSL x₃), ?_,
    psiG hK hw₀ (vSL c₄), hv c₄, psiG hK hw₀ (uSL x₅), ?_, by simp only [map_mul]⟩
  all_goals (rw [psiG_uSL]; exact sU_mem_N0 hK _ _ _)


theorem P5_mul_N0 {u p v : ReeTag.G2.reeGamma K a} (hu : u ∈ N0 hK) (hp : p ∈ P5 hK hw₀)
    (hv : v ∈ N0 hK) : u * p * v ∈ P5 hK hw₀ := by
  obtain ⟨x₁, h1, y₂, h2, x₃, h3, y₄, h4, x₅, h5, rfl⟩ := hp
  refine ⟨u * x₁, N0_mul hK hu h1, y₂, h2, x₃, h3, y₄, h4, x₅ * v, N0_mul hK h5 hv, ?_⟩
  simp only [mul_assoc]

theorem sr_mem_sup_zpowers {G : Type*} [Group G] (z : G) (L : Subgroup G)
    (hc : ∀ y ∈ L, Commute z y) {x : G} (hx : x ∈ Subgroup.zpowers z ⊔ L) :
    ∃ k : ℤ, ∃ y ∈ L, x = z ^ k * y := by
  let S : Subgroup G :=
    { carrier := {x | ∃ k : ℤ, ∃ y ∈ L, x = z ^ k * y}
      mul_mem' := by
        rintro _ _ ⟨k, y, hy, rfl⟩ ⟨l, y', hy', rfl⟩
        refine ⟨k + l, y * y', L.mul_mem hy hy', ?_⟩
        have : Commute (z ^ l) y := (hc y hy).zpow_left l
        calc z ^ k * y * (z ^ l * y') = z ^ k * (y * z ^ l) * y' := by group
          _ = z ^ k * (z ^ l * y) * y' := by rw [this.eq.symm]
          _ = z ^ (k + l) * (y * y') := by rw [zpow_add]; group
      one_mem' := ⟨0, 1, L.one_mem, by simp⟩
      inv_mem' := by
        rintro _ ⟨k, y, hy, rfl⟩
        refine ⟨-k, y⁻¹, L.inv_mem hy, ?_⟩
        have hcm : Commute (z ^ (-k)) y⁻¹ := ((hc y hy).zpow_left (-k)).inv_right
        calc (z ^ k * y)⁻¹ = y⁻¹ * (z ^ k)⁻¹ := mul_inv_rev _ _
          _ = y⁻¹ * z ^ (-k) := by rw [zpow_neg]
          _ = z ^ (-k) * y⁻¹ := hcm.eq.symm }
  have : Subgroup.zpowers z ⊔ L ≤ S := sup_le
    (by rintro _ ⟨k, rfl⟩; exact ⟨k, 1, L.one_mem, by simp⟩)
    (fun y hy => ⟨0, y, hy, by simp⟩)
  exact this hx


/-- The involution `z = h(-1)`. -/
@[expose] def zG : ReeTag.G2.reeGamma K a := sH hK (-1)

theorem zG_mul_self : zG (a := a) hK * zG hK = 1 :=
  Subtype.ext smallReeH_neg_one_mul_self

theorem zG_conj {x : ReeTag.G2.reeGamma K a} (hx : x ∈ N0 hK) : zG hK * x * (zG hK)⁻¹ ∈ N0 hK := by
  obtain ⟨t, b, c, rfl⟩ := hx
  have : zG hK * sU (a := a) hK t b c * (zG hK)⁻¹ = sU hK (-t) b (-c) := by
    apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
    exact smallReeH_neg_one_conj hK t b c
  rw [this]
  exact sU_mem_N0 hK _ _ _

theorem zG_inv : (zG (a := a) hK)⁻¹ = zG hK := inv_eq_of_mul_eq_one_right (zG_mul_self hK)

theorem zG_zpow (k : ℤ) : zG (a := a) hK ^ k = 1 ∨ zG hK ^ k = zG hK := by
  have h2 : zG (a := a) hK ^ (2 : ℤ) = 1 := by rw [zpow_two]; exact zG_mul_self hK
  rw [zpow_eq_zpow_emod k h2]
  rcases Int.emod_two_eq_zero_or_one k with h | h
  · left; rw [h, zpow_zero]
  · right; rw [h, zpow_one]

theorem zG_zpow_conj (k : ℤ) {x : ReeTag.G2.reeGamma K a} (hx : x ∈ N0 hK) :
    (zG hK ^ k)⁻¹ * x * zG hK ^ k ∈ N0 hK := by
  rcases zG_zpow hK k with h | h
  · rw [h]; simpa using hx
  · rw [h, zG_inv]
    have := zG_conj hK hx
    rwa [zG_inv] at this

include hw₀ in
theorem g2_assemble {x : ReeTag.G2.reeGamma K a} {k : ℤ} {g' : SL2 K} {t b c t₂ b₂ c₂ : K}
    (h : x = sU hK t b c * zG hK ^ k * psiG hK hw₀ g' * sU hK t₂ b₂ c₂) :
    ∃ k : ℤ, ∃ p ∈ P5 hK hw₀, x = zG hK ^ k * p := by
  refine ⟨k, (zG hK ^ k)⁻¹ * sU hK t b c * zG hK ^ k * psiG hK hw₀ g' * sU hK t₂ b₂ c₂,
    P5_mul_N0 hK hw₀ (zG_zpow_conj hK k (sU_mem_N0 hK _ _ _)) (psiG_mem_P5 hK hw₀ g')
      (sU_mem_N0 hK _ _ _), ?_⟩
  rw [h]
  group

include hw₀ in
theorem g2_decomp_one (x : ReeTag.G2.reeGamma K a) :
    ∃ k : ℤ, ∃ p ∈ P5 hK hw₀, x = zG hK ^ k * p := by
  -- torus part
  have htor : ∀ h : ModGL ReeTag.G2.tag K, h ∈ ReeTag.G2.reeFixedTorus K a →
      ∃ (k : ℤ) (g' : SL2 K), h = smallReeH a K (-1) ^ k * smallReePsi K a g' := by
    intro h hh
    have hC := mem_smallReeInvCentralizer_of_mem_reeFixedTorus hK hh
    rw [← zpowers_sup_range_eq hK hw₀] at hC
    obtain ⟨k, y, ⟨g', rfl⟩, hy⟩ := sr_mem_sup_zpowers _ _
      (fun y hy => by
        have := zpowers_le_centralizer_range hK hw₀ (Subgroup.mem_zpowers (smallReeH a K (-1)))
        exact ((Subgroup.mem_centralizer_iff.1 this) y hy).symm) hC
    exact ⟨k, g', hy⟩
  rcases reeGamma_G2_cases hw₀ x.2 with ⟨u, hu, h, hh, huh⟩ | ⟨-, u, hu, h, hh, v, hv, huhv⟩
  · obtain ⟨t, b, c, hu'⟩ := exists_smallReeU_eq hK hu
    obtain ⟨k, g', hk⟩ := htor h hh
    refine g2_assemble hK hw₀ (k := k) (g' := g') (t := t) (b := b) (c := c) (t₂ := 0) (b₂ := 0)
      (c₂ := 0) ?_
    apply Subtype.ext
    simp only [Subgroup.coe_mul, Subgroup.coe_zpow, coe_sU, coe_psiG, zG, coe_sH, sU_zero]
    rw [← huh, hk, hu']
    simp [mul_assoc]
  · obtain ⟨t, b, c, hu'⟩ := exists_smallReeU_eq hK hu
    obtain ⟨t₂, b₂, c₂, hv'⟩ := exists_smallReeU_eq hK hv
    obtain ⟨k, g', hk⟩ := htor h hh
    refine g2_assemble hK hw₀ (k := k) (g' := g' * WSL) (t := t) (b := b) (c := c) (t₂ := t₂)
      (b₂ := b₂) (c₂ := c₂) ?_
    apply Subtype.ext
    simp only [Subgroup.coe_mul, Subgroup.coe_zpow, coe_sU, coe_psiG, zG, coe_sH, map_mul,
      smallReePsi_WSL hw₀]
    rw [← huhv, hk, hu', hv']
    simp [mul_assoc]


include hw₀ in
theorem g2_z_conj : ∃ g : ReeTag.G2.reeGamma K a, zG hK ∈ MulAut.conj g '' P5 hK hw₀ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hn2 : orderOf (canonicalRep (coxeterSystem ReeTag.G2.tag) K w₀) = 2 := by
    refine orderOf_eq_prime ?_ ?_
    · rw [sq, ← smallReePsi_WSL hw₀ (K := K) (a := a)]
      exact smallReePsi_WSL_mul_self hK hw₀
    · intro h1
      apply ReeTag.canonicalRep_longest_not_mem_reeFixedBorel hK hw₀
      rw [h1]
      exact one_mem _
  obtain ⟨-, -, -, -, -, hfus⟩ := small_Ree_prime_field_involution_fusion a K hK w₀ hw₀
  obtain ⟨g, hg, hgn⟩ := hfus _ (ReeTag.canonicalRep_longest_mem_reeGamma hw₀) hn2
  refine ⟨⟨g, hg⟩, nG hw₀, ?_, ?_⟩
  · rw [← psiG_WSL hK hw₀]
    exact psiG_mem_P5 hK hw₀ _
  · apply Subtype.ext
    simp only [MulAut.conj_apply, Subgroup.coe_mul, Subgroup.coe_inv, zG, coe_sH]
    exact hgn

include hw₀ in
theorem g2_decomp : ∃ g : ReeTag.G2.reeGamma K a, ∀ x : ReeTag.G2.reeGamma K a,
    ∃ w ∈ MulAut.conj g '' P5 hK hw₀, ∃ p ∈ P5 hK hw₀, x = w * p := by
  obtain ⟨g, hz⟩ := g2_z_conj hK hw₀
  refine ⟨g, fun x => ?_⟩
  obtain ⟨k, p, hp, rfl⟩ := g2_decomp_one hK hw₀ x
  refine ⟨zG hK ^ k, ?_, p, hp, rfl⟩
  rcases zG_zpow hK k with h | h
  · rw [h]
    exact ⟨1, one_mem_P5 hK hw₀, map_one _⟩
  · rw [h]; exact hz

end NikolovSegal.Quasisimple.LargeField.SR
