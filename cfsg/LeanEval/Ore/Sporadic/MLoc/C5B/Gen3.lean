module

public import LeanEval.Ore.Sporadic.MLoc.C5B.Gen1
public import Mathlib.GroupTheory.Torsion
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# C(5B), generic group theory III: an abelian group of odd order with a Klein four group of automorphisms

If `A` is abelian of odd order and `f, g` are commuting involutory endomorphisms, every element is a product of an
`f`-fixed, a `g`-fixed and an `f g`-fixed element.  Hence `|A| ≤ |C_A(f)| · |C_A(g)| · |C_A(fg)|` (also for invariant
subgroups).
-/

public section

namespace CFSG.LeanEval.Ore.M.C5B

section Abelian

variable {A : Type*} [CommGroup A]

/-- If `f`, `g` are commuting involutive endomorphisms and `x` is a square, then `x = p q s` with `f p = p`, `g q = q`, `f (g s) = s`. -/
theorem abelian_decomp (f g : A →* A) (hf : ∀ x, f (f x) = x) (hg : ∀ x, g (g x) = x)
    (hfg : ∀ x, f (g x) = g (f x)) (x y : A) (hxy : y * y = x) :
    ∃ p q s : A, f p = p ∧ g q = q ∧ f (g s) = s ∧ x = p * q * s := by
  obtain ⟨b, hb⟩ : ∃ b, b = f y := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = g y := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = f (g y) := ⟨_, rfl⟩
  have hfa : f y = b := hb.symm
  have hfb : f b = y := by rw [hb, hf]
  have hfc : f c = d := by rw [hc, hd]
  have hfd : f d = c := by rw [hd, hf, hc]
  have hga : g y = c := hc.symm
  have hgb : g b = d := by rw [hb, ← hfg y, hd]
  have hgc : g c = y := by rw [hc, hg]
  have hgd : g d = b := by rw [hd, ← hfg (g y), hg, hb]
  refine ⟨(y * b) * (y * b * c * d)⁻¹, y * c, y * d, ?_, ?_, ?_, ?_⟩
  · simp only [map_mul, map_inv, hfa, hfb, hfc, hfd, mul_inv]
    ac_rfl
  · simp only [map_mul, map_inv, hga, hgb, hgc, hgd, mul_inv]
    ac_rfl
  · simp only [map_mul, hfa, hfb, hfc, hfd, hga, hgb, hgc, hgd]
    ac_rfl
  · rw [← hxy]
    have h1 : (y * b) * (y * b * c * d)⁻¹ * (y * c) * (y * d) =
        (y * y) * ((y * b * c * d)⁻¹ * (y * b * c * d)) := by ac_rfl
    rw [h1, inv_mul_cancel, mul_one]

/-- the fixed points of an endomorphism, as a subgroup -/
@[expose] def fixSub (f : A →* A) : Subgroup A := MonoidHom.eqLocus f (MonoidHom.id A)

/-- Membership in the fixed subgroup `fixSub f`. -/
theorem mem_fixSub {f : A →* A} {x : A} : x ∈ fixSub f ↔ f x = x := Iff.rfl

/-- For an odd-order group with commuting involutive endomorphisms `f`, `g`: `|A| ≤ |Fix f| · |Fix g| · |Fix (f ∘ g)|`. -/
theorem card_le_prod_fixed [Finite A] (f g : A →* A) (hf : ∀ x, f (f x) = x) (hg : ∀ x, g (g x) = x)
    (hfg : ∀ x, f (g x) = g (f x)) (hodd : ∀ x : A, Odd (orderOf x)) :
    Nat.card A ≤ Nat.card (fixSub f) * Nat.card (fixSub g) * Nat.card (fixSub (f.comp g)) := by
  classical
  have hcover : (Set.univ : Set A) ⊆ (fun t : A × A × A => t.1 * t.2.1 * t.2.2) ''
      ((fixSub f : Set A) ×ˢ (fixSub g : Set A) ×ˢ (fixSub (f.comp g) : Set A)) := by
    intro x _
    obtain ⟨y, -, hy⟩ := exists_sq_of_odd x (hodd x)
    obtain ⟨p, q, s, hp, hq, hs, hx⟩ := abelian_decomp f g hf hg hfg x y hy
    exact ⟨(p, q, s), ⟨hp, hq, hs⟩, hx.symm⟩
  have hP : Nat.card (fixSub f) = (fixSub f : Set A).ncard := by
    rw [← Nat.card_coe_set_eq]; rfl
  have hQ : Nat.card (fixSub g) = (fixSub g : Set A).ncard := by
    rw [← Nat.card_coe_set_eq]; rfl
  have hS : Nat.card (fixSub (f.comp g)) = (fixSub (f.comp g) : Set A).ncard := by
    rw [← Nat.card_coe_set_eq]; rfl
  rw [hP, hQ, hS]
  calc Nat.card A = (Set.univ : Set A).ncard := by rw [Set.ncard_univ]
    _ ≤ ((fun t : A × A × A => t.1 * t.2.1 * t.2.2) ''
        ((fixSub f : Set A) ×ˢ (fixSub g : Set A) ×ˢ (fixSub (f.comp g) : Set A))).ncard :=
      Set.ncard_le_ncard hcover (Set.toFinite _)
    _ ≤ ((fixSub f : Set A) ×ˢ (fixSub g : Set A) ×ˢ (fixSub (f.comp g) : Set A)).ncard :=
      Set.ncard_image_le (Set.toFinite _)
    _ = (fixSub f : Set A).ncard * (fixSub g : Set A).ncard * (fixSub (f.comp g) : Set A).ncard := by
      rw [Set.ncard_prod, Set.ncard_prod]; ring

end Abelian

section NonComm

variable {B : Type*} [Group B]

/-- fixed points of an endomorphism (group version) -/
@[expose] def fixSub' (f : B →* B) : Subgroup B := MonoidHom.eqLocus f (MonoidHom.id B)

/-- Variant of `card_le_prod_fixed` for a group `B` whose multiplication is commutative (hypothesis `hcomm`), with `fixSub'`. -/
theorem card_le_prod_fixed' [Finite B] (hcomm : ∀ x y : B, x * y = y * x) (f g : B →* B)
    (hf : ∀ x, f (f x) = x) (hg : ∀ x, g (g x) = x) (hfg : ∀ x, f (g x) = g (f x))
    (hodd : ∀ x : B, Odd (orderOf x)) :
    Nat.card B ≤ Nat.card (fixSub' f) * Nat.card (fixSub' g) * Nat.card (fixSub' (f.comp g)) := by
  letI : CommGroup B := { ‹Group B› with mul_comm := hcomm }
  exact card_le_prod_fixed f g hf hg hfg hodd

end NonComm

end CFSG.LeanEval.Ore.M.C5B
