module

public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.Group.Subgroup.Finite

/-!
# P7K: a finite orbit of vectors gives a homomorphism to `Perm (Fin n)`

If a group `G` acts on the right on `V`, `φ : Fin n ↪ V`, and the generators `g i` map the image
of `φ` into itself as the permutations `(s i)⁻¹`, then `⟨g i⟩` acts on `Fin n` (on the left, via
inverses) and the generator `g i` goes to `s i`.
-/

public section

namespace CFSG.LeanEval.Ore.P7K

open Equiv

variable {G V : Type*} [Group G]

/-- a right action -/
structure RAct (G V : Type*) [Group G] where
  act : V → G → V
  mul : ∀ v a b, act v (a * b) = act (act v a) b
  one : ∀ v, act v 1 = v

variable (A : RAct G V)

theorem RAct.inj (h : G) {v w : V} (hvw : A.act v h = A.act w h) : v = w := by
  have := congrArg (fun u => A.act u h⁻¹) hvw
  simpa [← A.mul, A.one] using this

theorem action_hom {ι : Type*} [Fintype ι] (g : ι → G) {n : ℕ} (φ : Fin n → V)
    (hφ : Function.Injective φ) (s : ι → Perm (Fin n))
    (hs : ∀ i x, A.act (φ x) (g i) = φ ((s i)⁻¹ x)) :
    ∃ ρ : (Subgroup.closure (Set.range g)) →* Perm (Fin n),
      ∀ i, ρ ⟨g i, Subgroup.subset_closure ⟨i, rfl⟩⟩ = s i := by
  classical
  -- stability of the image of φ under the closure
  have hstab : ∀ h ∈ Subgroup.closure (Set.range g), ∀ x, ∃ y, A.act (φ x) h = φ y := by
    intro h hh
    induction hh using Subgroup.closure_induction with
    | mem h hh =>
      obtain ⟨i, rfl⟩ := hh
      exact fun x => ⟨_, hs i x⟩
    | one => exact fun x => ⟨x, by rw [A.one]⟩
    | mul a b _ _ ha hb =>
      intro x
      obtain ⟨y, hy⟩ := ha x
      obtain ⟨z, hz⟩ := hb y
      exact ⟨z, by rw [A.mul, hy, hz]⟩
    | inv a _ ha =>
      -- injective on a finite set, hence surjective
      let f : Fin n → Fin n := fun x => (ha x).choose
      have hf : ∀ x, A.act (φ x) a = φ (f x) := fun x => (ha x).choose_spec
      have hfi : Function.Injective f := by
        intro x y hxy
        apply hφ
        apply A.inj a
        rw [hf, hf, hxy]
      have hfs : Function.Surjective f := Finite.injective_iff_surjective.1 hfi
      intro x
      obtain ⟨x', hx'⟩ := hfs x
      refine ⟨x', ?_⟩
      have := hf x'
      rw [hx'] at this
      have h2 := congrArg (fun u => A.act u a⁻¹) this
      simpa [← A.mul, A.one] using h2.symm
  -- the permutation of an element
  have hperm : ∀ h : Subgroup.closure (Set.range g), ∃ π : Perm (Fin n), ∀ x,
      A.act (φ x) h.1 = φ (π x) := by
    intro h
    let f : Fin n → Fin n := fun x => (hstab h.1 h.2 x).choose
    have hf : ∀ x, A.act (φ x) h.1 = φ (f x) := fun x => (hstab h.1 h.2 x).choose_spec
    have hfi : Function.Injective f := by
      intro x y hxy
      apply hφ
      apply A.inj h.1
      rw [hf, hf, hxy]
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfi), hf⟩
  let π : (Subgroup.closure (Set.range g)) → Perm (Fin n) := fun h => (hperm h).choose
  have hπ : ∀ h x, A.act (φ x) h.1 = φ (π h x) := fun h => (hperm h).choose_spec
  have hπmul : ∀ a b : Subgroup.closure (Set.range g), π (a * b) = π b * π a := by
    intro a b
    refine Equiv.ext fun x => ?_
    apply hφ
    rw [← hπ, Subgroup.coe_mul, A.mul, hπ a, hπ b]
    rfl
  refine ⟨{ toFun := fun h => π h⁻¹
            map_one' := ?_
            map_mul' := ?_ }, fun i => ?_⟩
  · refine Equiv.ext fun x => ?_
    apply hφ
    have := hπ (1 : Subgroup.closure (Set.range g))⁻¹ x
    simpa [A.one] using this.symm
  · intro a b
    simp only [mul_inv_rev, hπmul]
  · refine Equiv.ext fun x => ?_
    apply hφ
    show φ (π (⟨g i, Subgroup.subset_closure (Set.mem_range_self i)⟩ : Subgroup.closure (Set.range g))⁻¹ x) = φ (s i x)
    rw [← hπ]
    have h1 : A.act (φ (s i x)) (g i) = φ x := by rw [hs i (s i x)]; simp
    have h2 := congrArg (fun u => A.act u (g i)⁻¹) h1
    simpa [← A.mul, A.one] using h2.symm

end CFSG.LeanEval.Ore.P7K
