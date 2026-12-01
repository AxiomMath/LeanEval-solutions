module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Tactic.Group
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Group.Subgroup.Finite

/-!
# Parabolic Ellers–Gordeev criterion (abstract group theory)

`Q`, `Qm` finite subgroups (unipotent radical of a parabolic and of its opposite).  If `c`
normalises `Qm` and centralises no non-trivial element of it, every element of `Qm * c` is
`Qm`-conjugate to `c` (`mul_conj_of_fpf`).  Hence if `k g k⁻¹ = x * (c * d) * y` with `x ∈ Qm`,
`y ∈ Q`, `d` a conjugate of `c⁻¹`, and `c` (resp. `d`) fixed-point-free on `Qm` (resp. `Q`),
then `g` is a commutator: `g ~ (x c)(d y) ~ c^a (c⁻¹)^b`.
-/

public section

namespace CFSG.LeanEval.Ore.Ree4P

variable {G : Type*} [Group G]

/-- Coset lemma (Lemma 1.2 of Malle's Bourbaki survey, finite version). -/
theorem mul_conj_of_fpf (Q : Subgroup G) [Finite Q] (c : G)
    (hc : c ∈ Subgroup.normalizer (Q : Set G)) (hfree : ∀ y ∈ Q, c * y = y * c → y = 1) :
    ∀ x ∈ Q, ∃ a ∈ Q, x * c = a * c * a⁻¹ := by
  have hcQ : ∀ h : G, h ∈ Q → c * h * c⁻¹ ∈ Q := fun h hh =>
    (Subgroup.mem_normalizer_iff.1 hc h).1 hh
  let ψ : Q → Q := fun a => ⟨a * (c * (a : G)⁻¹ * c⁻¹), Q.mul_mem a.2 (hcQ _ (Q.inv_mem a.2))⟩
  have hinj : Function.Injective ψ := by
    intro a b hab
    have h1 : (a : G) * (c * (a : G)⁻¹ * c⁻¹) = b * (c * (b : G)⁻¹ * c⁻¹) :=
      congrArg Subtype.val hab
    have hy : ((b : G)⁻¹ * a) ∈ Q := Q.mul_mem (Q.inv_mem b.2) a.2
    have h2 : c * ((b : G)⁻¹ * a) = ((b : G)⁻¹ * a) * c := by
      have : (b : G)⁻¹ * a * c = c * ((b : G)⁻¹ * a) := by
        calc (b : G)⁻¹ * a * c = (b : G)⁻¹ * (a * (c * (a : G)⁻¹ * c⁻¹)) * c * a := by group
          _ = (b : G)⁻¹ * (b * (c * (b : G)⁻¹ * c⁻¹)) * c * a := by rw [h1]
          _ = c * ((b : G)⁻¹ * a) := by group
      exact this.symm
    have h3 := hfree _ hy h2
    exact Subtype.ext (inv_mul_eq_one.1 h3).symm
  have hsurj := Finite.injective_iff_surjective.1 hinj
  intro x hx
  obtain ⟨a, ha⟩ := hsurj ⟨x, hx⟩
  refine ⟨a, a.2, ?_⟩
  have h1 : (a : G) * (c * (a : G)⁻¹ * c⁻¹) = x := congrArg Subtype.val ha
  rw [← h1]; group

/-- Right-handed version: `c * x` is `Q`-conjugate to `c`. -/
theorem conj_mul_of_fpf (Q : Subgroup G) [Finite Q] (c : G)
    (hc : c ∈ Subgroup.normalizer (Q : Set G)) (hfree : ∀ y ∈ Q, c * y = y * c → y = 1) :
    ∀ x ∈ Q, ∃ a ∈ Q, c * x = a * c * a⁻¹ := by
  intro x hx
  have hc' : c⁻¹ ∈ Subgroup.normalizer (Q : Set G) := (Subgroup.normalizer (Q : Set G)).inv_mem hc
  have hfree' : ∀ y ∈ Q, c⁻¹ * y = y * c⁻¹ → y = 1 := by
    intro y hy h
    apply hfree y hy
    have := congrArg (fun z => c * z * c) h
    simpa [mul_assoc] using this.symm
  obtain ⟨a, ha, h⟩ := mul_conj_of_fpf Q c⁻¹ hc' hfree' x⁻¹ (Q.inv_mem hx)
  refine ⟨a, ha, ?_⟩
  have := congrArg (fun z => z⁻¹) h
  simpa [mul_assoc] using this

/-- Pointwise parabolic Ellers–Gordeev step. -/
theorem mem_commutatorSet_of_parabolic (Q Qm : Subgroup G) [Finite Q] [Finite Qm] (g : G)
    (h : ∃ (k x c d n y : G), x ∈ Qm ∧ y ∈ Q ∧ k * g * k⁻¹ = x * (c * d) * y ∧
      d = n * c⁻¹ * n⁻¹ ∧
      c ∈ Subgroup.normalizer (Qm : Set G) ∧ d ∈ Subgroup.normalizer (Q : Set G) ∧
      (∀ z ∈ Qm, c * z = z * c → z = 1) ∧ (∀ z ∈ Q, d * z = z * d → z = 1)) :
    g ∈ commutatorSet G := by
  obtain ⟨k, x, c, d, n, y, hx, hy, hkg, hd, hcn, hdn, hcf, hdf⟩ := h
  obtain ⟨a, ha, hxa⟩ := mul_conj_of_fpf Qm c hcn hcf x hx
  obtain ⟨b, hb, hyb⟩ := conj_mul_of_fpf Q d hdn hdf y hy
  have hg : g = k⁻¹ * ((x * c) * (d * y)) * k := by
    have : x * (c * d) * y = (x * c) * (d * y) := by group
    rw [← this, ← hkg]; group
  rw [hxa, hyb] at hg
  refine ⟨(k⁻¹ * a) * c * (k⁻¹ * a)⁻¹, (k⁻¹ * a) * (a⁻¹ * b * n) * (k⁻¹ * a)⁻¹, ?_⟩
  rw [hg, hd]
  simp only [commutatorElement_def]
  group

end CFSG.LeanEval.Ore.Ree4P
