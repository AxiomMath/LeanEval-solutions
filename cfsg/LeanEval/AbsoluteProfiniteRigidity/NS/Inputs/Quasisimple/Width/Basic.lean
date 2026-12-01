module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Defs
public import Mathlib.GroupTheory.Commutator.Basic

/-!
# Element-wise commutator width (node `qs-w-basic`)

`IsCommProd δ g` : `g` is a product of `δ` commutators (same shape as `CommWidthLE`).
-/

public section

namespace NikolovSegal.Quasisimple.Width

universe u v

variable {G : Type u} [Group G]

/-- `g` is a product of (exactly) `δ` commutators `a_k b_k a_k⁻¹ b_k⁻¹`. -/
@[expose] def IsCommProd (δ : ℕ) (g : G) : Prop :=
  ∃ a b : Fin δ → G, g = prodFin fun k => a k * b k * (a k)⁻¹ * (b k)⁻¹

theorem isCommProd_zero : IsCommProd 0 (1 : G) := ⟨Fin.elim0, Fin.elim0, by simp [prodFin]⟩

theorem isCommProd_one_any (δ : ℕ) : IsCommProd δ (1 : G) :=
  ⟨fun _ => 1, fun _ => 1, by simp [prodFin]⟩

theorem isCommProd_one (a b : G) : IsCommProd 1 (a * b * a⁻¹ * b⁻¹) :=
  ⟨fun _ => a, fun _ => b, by simp [prodFin]⟩

theorem IsCommProd.mul {m n : ℕ} {g h : G} (hg : IsCommProd m g) (hh : IsCommProd n h) :
    IsCommProd (m + n) (g * h) := by
  obtain ⟨a, b, rfl⟩ := hg
  obtain ⟨c, d, rfl⟩ := hh
  refine ⟨Fin.append a c, Fin.append b d, ?_⟩
  simp only [prodFin, List.ofFn_add, List.prod_append]
  congr 2 <;> ext k <;> simp [Fin.append_left, Fin.append_right]

theorem IsCommProd.mono {m n : ℕ} (h : m ≤ n) {g : G} (hg : IsCommProd m g) : IsCommProd n g := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have := hg.mul (isCommProd_one_any (G := G) k)
  rwa [mul_one] at this

theorem IsCommProd.map {H : Type v} [Group H] (f : G →* H) {δ : ℕ} {g : G} (hg : IsCommProd δ g) :
    IsCommProd δ (f g) := by
  obtain ⟨a, b, rfl⟩ := hg
  refine ⟨fun k => f (a k), fun k => f (b k), ?_⟩
  simp [prodFin, map_list_prod, List.map_ofFn, Function.comp_def]

theorem IsCommProd.conj {δ : ℕ} {g : G} (hg : IsCommProd δ g) (x : G) :
    IsCommProd δ (x * g * x⁻¹) :=
  hg.map (MulAut.conj x).toMonoidHom

/-- A product of `δ` commutators is a product of `δ` commutators of a bigger group containing it. -/
theorem IsCommProd.of_subgroup {H : Subgroup G} {δ : ℕ} {h : H} (hh : IsCommProd δ h) :
    IsCommProd δ (h : G) :=
  hh.map H.subtype

end NikolovSegal.Quasisimple.Width
