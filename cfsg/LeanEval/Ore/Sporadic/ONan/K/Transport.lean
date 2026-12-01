module

public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Algebra.Group.Conj
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# O'Nan, class certificate of `L3(7):2`: transport of class data along an isomorphism
-/

public section

namespace CFSG.LeanEval.Ore.ONK

variable {S T : Type*} [Group S] [Group T]

theorem card_centralizer_equiv (e : S ≃* T) (x : S) :
    Nat.card (Subgroup.centralizer ({e x} : Set T)) = Nat.card (Subgroup.centralizer ({x} : Set S)) := by
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (fun c => (⟨e c.1, ?_⟩ : Subgroup.centralizer ({e x} : Set T))) ⟨?_, ?_⟩)
  · rw [Subgroup.mem_centralizer_iff]
    intro h hh
    rw [Set.mem_singleton_iff] at hh
    subst hh
    have := Subgroup.mem_centralizer_iff.1 c.2 x (Set.mem_singleton _)
    rw [← map_mul, ← map_mul, this]
  · intro c c' h
    exact Subtype.ext (e.injective (congrArg Subtype.val h))
  · rintro ⟨y, hy⟩
    refine ⟨⟨e.symm y, ?_⟩, Subtype.ext (by simp)⟩
    rw [Subgroup.mem_centralizer_iff]
    intro h hh
    rw [Set.mem_singleton_iff] at hh
    rw [hh]
    have := Subgroup.mem_centralizer_iff.1 hy (e x) (Set.mem_singleton _)
    apply e.injective
    rw [map_mul, map_mul, MulEquiv.apply_symm_apply]
    exact this

theorem isConj_equiv (e : S ≃* T) {x y : S} : IsConj (e x) (e y) ↔ IsConj x y := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := isConj_iff.1 h
    refine isConj_iff.2 ⟨e.symm c, e.injective ?_⟩
    rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply]
    exact hc
  · intro h
    obtain ⟨c, hc⟩ := isConj_iff.1 h
    refine isConj_iff.2 ⟨e c, ?_⟩
    rw [← map_inv, ← map_mul, ← map_mul, hc]

theorem transport_classes (e : S ≃* T) {m : ℕ} (τ : Fin m → T) (N : Fin m → ℕ)
    (h1 : ∀ k, τ k ≠ 1)
    (hc : ∀ k, Nat.card (Subgroup.centralizer ({τ k} : Set T)) ≤ N k)
    (hn : ∀ j k, j ≠ k → ¬ IsConj (τ j) (τ k)) :
    (∀ k, e.symm (τ k) ≠ 1) ∧
      (∀ k, Nat.card (Subgroup.centralizer ({e.symm (τ k)} : Set S)) ≤ N k) ∧
      (∀ j k, j ≠ k → ¬ IsConj (e.symm (τ j)) (e.symm (τ k))) := by
  refine ⟨fun k h => h1 k ?_, fun k => ?_, fun j k hjk => ?_⟩
  · have := congrArg e h
    rwa [MulEquiv.apply_symm_apply, map_one] at this
  · have := card_centralizer_equiv e (e.symm (τ k))
    rw [MulEquiv.apply_symm_apply] at this
    rw [← this]; exact hc k
  · rw [isConj_equiv e.symm]; exact hn j k hjk

/-- class data on a subgroup `S` of `G` from class data on `T`, along `e : S ≃* T`. -/
theorem class_transfer {G : Type*} [Group G] {S : Subgroup G} {T : Type*} [Group T]
    (e : S ≃* T) {m : ℕ} (τ : Fin m → T) (N : Fin m → ℕ) (g : Fin m → G) (hg : ∀ k, g k ∈ S)
    (hgτ : ∀ k, e ⟨g k, hg k⟩ = τ k)
    (h1 : ∀ k, τ k ≠ 1)
    (hc : ∀ k, Nat.card (Subgroup.centralizer ({τ k} : Set T)) ≤ N k)
    (hn : ∀ j k, j ≠ k → ¬ IsConj (τ j) (τ k)) :
    ∃ r : Fin m → S, (∀ k, ((r k : S) : G) = g k) ∧ (∀ k, r k ≠ 1) ∧
      (∀ k, Nat.card (Subgroup.centralizer ({r k} : Set S)) ≤ N k) ∧
      (∀ j k, j ≠ k → ¬ IsConj (r j) (r k)) := by
  obtain ⟨c1, c2, c3⟩ := transport_classes e τ N h1 hc hn
  refine ⟨fun k => e.symm (τ k), fun k => ?_, c1, c2, c3⟩
  have : e.symm (τ k) = ⟨g k, hg k⟩ := (e.symm_apply_eq).2 (hgτ k).symm
  exact congrArg Subtype.val this

end CFSG.LeanEval.Ore.ONK
