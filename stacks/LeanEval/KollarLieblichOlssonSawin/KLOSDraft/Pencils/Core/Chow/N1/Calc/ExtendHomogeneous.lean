module

public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic

set_option maxSynthPendingDepth 3

/-!
# Homogeneous components of an extended ideal

For a homogeneous ideal `P ⊆ Ω[x]` and a ring map `τ : Ω → Ω'`, every homogeneous component of an
element of `P Ω'[x]` lies in the `Ω'`-span of the image of the degree-`s` part of `P`.
-/

@[expose] public noncomputable section

universe u

namespace KLOS.Chow.N1.Calc.BaseChange

open MvPolynomial

variable {σ : Type} {Ω Ω' : Type u} [Field Ω] [Field Ω'] (τ : Ω →+* Ω')

theorem hc_map (s : ℕ) (p : MvPolynomial σ Ω) :
    homogeneousComponent s (map τ p) = map τ (homogeneousComponent s p) := by
  ext d
  simp only [coeff_homogeneousComponent, coeff_map]
  split_ifs <;> simp

/-- The `Ω'`-span of the images of the degree-`s` forms of `P`. -/
def Us (P : Ideal (MvPolynomial σ Ω)) (s : ℕ) : Submodule Ω' (MvPolynomial σ Ω') :=
  Submodule.span Ω' ((fun p => map τ p) '' {p | p ∈ P ∧ p.IsHomogeneous s})

theorem X_mul_mem_Us (P : Ideal (MvPolynomial σ Ω)) (n : σ) (s : ℕ) {F : MvPolynomial σ Ω'}
    (hF : F ∈ Us τ P s) : X n * F ∈ Us τ P (s + 1) := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨p, ⟨hp, hph⟩, rfl⟩ := hF
    refine Submodule.subset_span ⟨X n * p, ⟨Ideal.mul_mem_left _ _ hp, ?_⟩, ?_⟩
    · have := (isHomogeneous_X Ω n).mul hph
      rwa [add_comm] at this
    · simp
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx

theorem hc_succ_X_mul (n : σ) (s : ℕ) (F : MvPolynomial σ Ω') :
    homogeneousComponent (s + 1) (X n * F) = X n * homogeneousComponent s F := by
  classical
  ext d
  rw [coeff_homogeneousComponent, coeff_X_mul', coeff_X_mul']
  by_cases hn : n ∈ d.support
  · simp only [hn, if_true, coeff_homogeneousComponent]
    have hd : d = (d - Finsupp.single n 1) + Finsupp.single n 1 := by
      ext i
      by_cases h : i = n
      · subst h
        have : 0 < d i := Finsupp.mem_support_iff.1 hn |> Nat.pos_of_ne_zero
        simp; omega
      · simp [h]
    have hdeg : Finsupp.degree d = Finsupp.degree (d - Finsupp.single n 1) + 1 := by
      conv_lhs => rw [hd]
      rw [map_add]; simp [Finsupp.degree_single]
    simp only [hdeg]
    simp
  · simp [hn]

theorem hc_zero_X_mul (n : σ) (F : MvPolynomial σ Ω') :
    homogeneousComponent 0 (X n * F) = 0 := by
  classical
  ext d
  rw [coeff_homogeneousComponent, coeff_X_mul']
  by_cases hd : Finsupp.degree d = 0
  · have : n ∉ d.support := by
      intro h
      have := (Finsupp.degree_eq_zero_iff d).1 hd
      rw [this] at h; simp at h
    simp [this]
  · simp [hd]

/-- The ideal of `F` all of whose homogeneous components lie in `Us`. -/
def Vid (P : Ideal (MvPolynomial σ Ω)) : Ideal (MvPolynomial σ Ω') where
  carrier := {F | ∀ s, homogeneousComponent s F ∈ Us τ P s}
  zero_mem' := fun s => by simp
  add_mem' := fun {a b} ha hb s => by
    rw [map_add]; exact Submodule.add_mem _ (ha s) (hb s)
  smul_mem' := by
    intro c F hF
    have key : ∀ c : MvPolynomial σ Ω', ∀ F : MvPolynomial σ Ω', (∀ s, homogeneousComponent s F ∈ Us τ P s) →
        ∀ s, homogeneousComponent s (c * F) ∈ Us τ P s := by
      intro c
      induction c using MvPolynomial.induction_on with
      | C a =>
        intro F hF s
        rw [C_mul', map_smul]
        exact Submodule.smul_mem _ _ (hF s)
      | add p q hp hq =>
        intro F hF s
        rw [add_mul, map_add]
        exact Submodule.add_mem _ (hp F hF s) (hq F hF s)
      | mul_X p n hp =>
        intro F hF s
        have hXF : ∀ s, homogeneousComponent s (X n * F) ∈ Us τ P s := by
          intro s
          cases s with
          | zero => rw [hc_zero_X_mul]; exact Submodule.zero_mem _
          | succ t => rw [hc_succ_X_mul]; exact X_mul_mem_Us τ P n t (hF t)
        have e : p * X n * F = p * (X n * F) := by ring
        rw [e]
        exact hp _ hXF s
    exact key c F hF

theorem hc_mem_Us (P : Ideal (MvPolynomial σ Ω))
    (hP : ∀ p ∈ P, ∀ s, homogeneousComponent s p ∈ P) {F : MvPolynomial σ Ω'}
    (hF : F ∈ P.map (map τ)) (s : ℕ) : homogeneousComponent s F ∈ Us τ P s := by
  have : P.map (map τ) ≤ Vid τ P := by
    rw [Ideal.map_le_iff_le_comap]
    intro p hp s
    show homogeneousComponent s (map τ p) ∈ _
    rw [hc_map]
    exact Submodule.subset_span ⟨_, ⟨hP p hp s, homogeneousComponent_isHomogeneous s p⟩, rfl⟩
  exact this hF s

end KLOS.Chow.N1.Calc.BaseChange

end
