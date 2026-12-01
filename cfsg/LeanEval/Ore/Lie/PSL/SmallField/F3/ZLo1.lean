module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
Prescribing a linear functional on a chain of vectors, each outside the span of the previous ones, and
the functional `φ` needed by `split_exists3_four_lo`.
-/

public section

namespace CFSG.LeanEval.Ore.F3

open Module

universe u v

variable {F : Type u} [Field F] {V : Type v} [AddCommGroup V] [Module F V]

theorem ext1 (W : Submodule F V) (f : V →ₗ[F] F) (x : V) (hx : x ∉ W) (t : F) :
    ∃ g : V →ₗ[F] F, (∀ w ∈ W, g w = f w) ∧ g x = t := by
  obtain ⟨ψ, hψx, hψW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  refine ⟨f + ((t - f x) / ψ x) • ψ, fun w hw => ?_, ?_⟩
  · have : ψ w = 0 := by
      have : ψ w ∈ W.map ψ := ⟨w, hw, rfl⟩
      rw [hψW] at this; simpa using this
    simp [this]
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    field_simp
    ring

theorem mem_span2 {x y w : V} :
    w ∈ Submodule.span F ({x, y} : Set V) ↔ ∃ α β : F, w = α • x + β • y := by
  rw [Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, h⟩; exact ⟨a, b, h.symm⟩
  · rintro ⟨a, b, h⟩; exact ⟨a, b, h.symm⟩

theorem mem_span3 {x y z w : V} :
    w ∈ Submodule.span F ({x, y, z} : Set V) ↔ ∃ α β γ : F, w = α • x + β • y + γ • z := by
  rw [Submodule.mem_span_insert]
  constructor
  · rintro ⟨a, z', hz', rfl⟩
    obtain ⟨b, c, rfl⟩ := mem_span2.1 hz'
    exact ⟨a, b, c, by rw [add_assoc]⟩
  · rintro ⟨a, b, c, rfl⟩
    exact ⟨a, b • y + c • z, mem_span2.2 ⟨b, c, rfl⟩, by rw [add_assoc]⟩

theorem mem_span4 {x y z t w : V} :
    w ∈ Submodule.span F ({x, y, z, t} : Set V) ↔
      ∃ α β γ δ : F, w = α • x + β • y + γ • z + δ • t := by
  rw [Submodule.mem_span_insert]
  constructor
  · rintro ⟨a, z', hz', rfl⟩
    obtain ⟨b, c, d, rfl⟩ := mem_span3.1 hz'
    exact ⟨a, b, c, d, by rw [add_assoc, add_assoc, add_assoc]⟩
  · rintro ⟨a, b, c, d, rfl⟩
    exact ⟨a, b • y + c • z + d • t, mem_span3.2 ⟨b, c, d, rfl⟩, by rw [add_assoc, add_assoc, add_assoc]⟩

theorem prescribe2 {x y : V} {s t : F} (hy : y ≠ 0)
    (hx : x ∉ Submodule.span F ({y} : Set V)) :
    ∃ g : V →ₗ[F] F, g x = s ∧ g y = t := by
  obtain ⟨g1, -, h1⟩ := ext1 (⊥ : Submodule F V) 0 y (by simpa using hy) t
  obtain ⟨g2, h2, h3⟩ := ext1 (Submodule.span F ({y} : Set V)) g1 x hx s
  exact ⟨g2, h3, by rw [h2 y (Submodule.subset_span (by simp)), h1]⟩

theorem prescribe3 {x y z : V} {s t r : F} (hz : z ≠ 0)
    (hy : y ∉ Submodule.span F ({z} : Set V))
    (hx : x ∉ Submodule.span F ({y, z} : Set V)) :
    ∃ g : V →ₗ[F] F, g x = s ∧ g y = t ∧ g z = r := by
  obtain ⟨g1, -, h1⟩ := ext1 (⊥ : Submodule F V) 0 z (by simpa using hz) r
  obtain ⟨g2, h2, h3⟩ := ext1 (Submodule.span F ({z} : Set V)) g1 y hy t
  obtain ⟨g3, h4, h5⟩ := ext1 (Submodule.span F ({y, z} : Set V)) g2 x hx s
  have hzz : g3 z = r := by
    rw [h4 z (Submodule.subset_span (by simp)), h2 z (Submodule.subset_span (by simp)), h1]
  have hyy : g3 y = t := by
    rw [h4 y (Submodule.subset_span (by simp)), h3]
  exact ⟨g3, h5, hyy, hzz⟩

theorem prescribe4 {x y z w : V} {s t r q : F} (hw : w ≠ 0)
    (hz : z ∉ Submodule.span F ({w} : Set V))
    (hy : y ∉ Submodule.span F ({z, w} : Set V))
    (hx : x ∉ Submodule.span F ({y, z, w} : Set V)) :
    ∃ g : V →ₗ[F] F, g x = s ∧ g y = t ∧ g z = r ∧ g w = q := by
  obtain ⟨g1, hg1y, hg1z, hg1w⟩ := prescribe3 (s := t) (t := r) (r := q) hw hz hy
  obtain ⟨g2, h2, h3⟩ := ext1 (Submodule.span F ({y, z, w} : Set V)) g1 x hx s
  refine ⟨g2, h3, ?_, ?_, ?_⟩
  · rw [h2 y (Submodule.subset_span (by simp)), hg1y]
  · rw [h2 z (Submodule.subset_span (by simp)), hg1z]
  · rw [h2 w (Submodule.subset_span (by simp)), hg1w]

theorem prescribe5 {x y z w v : V} {s t r q p : F} (hv : v ≠ 0)
    (hw : w ∉ Submodule.span F ({v} : Set V))
    (hz : z ∉ Submodule.span F ({w, v} : Set V))
    (hy : y ∉ Submodule.span F ({z, w, v} : Set V))
    (hx : x ∉ Submodule.span F ({y, z, w, v} : Set V)) :
    ∃ g : V →ₗ[F] F, g x = s ∧ g y = t ∧ g z = r ∧ g w = q ∧ g v = p := by
  obtain ⟨g1, hg1y, hg1z, hg1w, hg1v⟩ := prescribe4 (s := t) (t := r) (r := q) (q := p) hv hw hz hy
  obtain ⟨g2, h2, h3⟩ := ext1 (Submodule.span F ({y, z, w, v} : Set V)) g1 x hx s
  refine ⟨g2, h3, ?_, ?_, ?_, ?_⟩
  · rw [h2 y (Submodule.subset_span (by simp)), hg1y]
  · rw [h2 z (Submodule.subset_span (by simp)), hg1z]
  · rw [h2 w (Submodule.subset_span (by simp)), hg1w]
  · rw [h2 v (Submodule.subset_span (by simp)), hg1v]

end CFSG.LeanEval.Ore.F3
