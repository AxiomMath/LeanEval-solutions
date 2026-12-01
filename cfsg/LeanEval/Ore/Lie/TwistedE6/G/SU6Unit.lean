module

public import LeanEval.Ore.Lie.TwistedE6.G.SU6Twist
public import CFSG.LieType.Steinberg.TwistedE6.Local

/-!
# Unitary root elements and the weight-0 twisted root groups (the `SU₆` embedding, char 2)

For every `F₄` root `β` of relative node-0 weight `0`, `twistedRootGroup β ≤ range su6Hom`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LieType.Steinberg.Minuscule CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Universal CFSG.ClassicalInvolution.ModelFacts CFSG.LieType.Steinberg Matrix
open scoped MatrixGroups commutatorElement

variable {k : Type*} [Field k] {θ : k →+* k}

theorem rev_ne_self : ∀ a : Fin 6, a.rev ≠ a := by decide

theorem tv6_fixed_mem (h2 : (2 : k) = 0) (a b : Fin 6) (hab : a ≠ b) (hs : a.val + b.val = 5)
    (c : k) (hc : θ c = c) : tv6 a b hab c ∈ SU6 θ := by
  have e1 : b.rev = a := Fin.ext (by simp [Fin.val_rev]; omega)
  have e2 : a.rev = b := Fin.ext (by simp [Fin.val_rev]; omega)
  show tau θ (tv6 a b hab c) = tv6 a b hab c
  apply Subtype.ext
  rw [tau_val, ← tau_val, tau_tv6 θ h2, coe_tv6, coe_tv6, e1, e2, hc]

theorem commute_tv6_pair (a b : Fin 6) (hab : a ≠ b) (c d : k) :
    Commute (tv6 a b hab c) (tv6 b.rev a.rev (fun h => hab (Fin.rev_injective h).symm) d) := by
  classical
  show tv6 a b hab c * tv6 b.rev a.rev _ d = tv6 b.rev a.rev _ d * tv6 a b hab c
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, coe_tv6, coe_tv6]
  have h1 : Matrix.single a b c * Matrix.single b.rev a.rev d = (0 : Matrix (Fin 6) (Fin 6) k) :=
    Matrix.single_mul_single_of_ne c a b b.rev (rev_ne_self b).symm d
  have h2 : Matrix.single b.rev a.rev d * Matrix.single a b c = (0 : Matrix (Fin 6) (Fin 6) k) :=
    Matrix.single_mul_single_of_ne d b.rev a.rev a (rev_ne_self a) c
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h1, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_add, h2]
  simp [add_assoc, add_comm, add_left_comm]

theorem tv6_pair_mem (h2 : (2 : k) = 0) (hθ : ∀ c, θ (θ c) = c) (a b : Fin 6) (hab : a ≠ b)
    (c : k) :
    tv6 a b hab c * tv6 b.rev a.rev (fun h => hab (Fin.rev_injective h).symm) (θ c) ∈ SU6 θ := by
  show tau θ _ = _
  rw [map_mul, tau_tv6 θ h2, tau_tv6 θ h2]
  have e : tv6 a.rev.rev b.rev.rev (fun h => (fun h => hab (Fin.rev_injective h).symm)
      (Fin.rev_injective h).symm) (θ (θ c)) = tv6 a b hab c := by
    apply Subtype.ext; simp [coe_tv6, Fin.rev_rev, hθ]
  rw [e]
  exact ((commute_tv6_pair a b hab c (θ c)).eq).symm

theorem su6_proj_nf0 (γ : Fin (Tag.rank .E6) → ℤ) : proj γ (nf 0) = γ (nd 1) := by
  change orbitSum orbitMap γ (nf 0) = _
  unfold orbitSum
  have : Finset.univ.filter (fun j : Fin (Tag.rank .E6) => orbitMap j = nf 0) = {nd 1} := by
    decide +kernel
  rw [this, Finset.sum_singleton]

theorem twistSign_char2 (h2 : (2 : k) = 0) (γ : Fin (Tag.rank .E6) → ℤ) : (twistSign γ : k) = 1 := by
  rcases twistSign_eq_one_or γ with h | h <;> rw [h]
  · simp
  · simpa using neg_eq_self_char2 h2 1

/-- **weight-0 twisted root groups lie in `range su6Hom`** (char 2) -/
theorem twistedRootGroup_le_range (h2 : (2 : k) = 0) (hθ : ∀ c, θ (θ c) = c) [Finite k]
    {β : Fin (Tag.rank .F4) → ℤ} (hβ : IsRoot .F4 β) (h0 : β (nf 0) = 0) :
    twistedRootGroup k θ β ≤ (su6Hom θ).range := by
  obtain ⟨γ, hγ, hp⟩ := exists_proj_eq hβ
  have hγ1 : γ (nd 1) = 0 := by
    have := su6_proj_nf0 γ
    rw [hp] at this
    rw [← this]; exact h0
  obtain ⟨a, b, hab, rfl⟩ := gam_surj γ hγ hγ1
  intro x hx
  by_cases hfix : CFSG.LieType.Steinberg.TwistedE6.rho (gam a b) = gam a b
  · obtain ⟨c, hc, hxc⟩ := (mem_twistedRootGroup_iff_of_fixed θ hγ hp hfix x).1 hx
    rw [rho_gam a b hab] at hfix
    obtain ⟨h1, h2'⟩ := gam_inj _ _ _ _ (fun h => hab (Fin.rev_injective h).symm) hab hfix
    have hs : a.val + b.val = 5 := by
      have := congrArg Fin.val h2'; simp [Fin.val_rev] at this; omega
    refine ⟨⟨tv6 a b hab c, tv6_fixed_mem h2 a b hab hs c hc⟩, Subtype.ext ?_⟩
    rw [su6Hom_val, su6phi_tv6 h2, hxc]
  · obtain ⟨c, hxc⟩ := (mem_twistedRootGroup_iff_of_pair θ hγ hp hfix x).1 hx
    refine ⟨⟨_, tv6_pair_mem h2 hθ a b hab c⟩, Subtype.ext ?_⟩
    rw [su6Hom_val, map_mul, su6phi_tv6 h2, su6phi_tv6 h2, hxc, rho_gam a b hab,
      twistSign_char2 h2, one_mul]

end CFSG.LeanEval.Ore.TwistedE6Core
