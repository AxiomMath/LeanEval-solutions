module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.IsPair.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.FreshPair.BaseFree

set_option maxSynthPendingDepth 3

/-!
# Two independent sections vanishing at `x₀` (elementary)

For `m > m₁` multiply `h₀` (a section of `m₁A` vanishing at `x₀`) by `1` and a nonconstant
section `h` of `(m - m₁)A`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.NicePencil.IsPairProof

variable {X : Scheme.{u}} {k : Type u} [Field k] [IsIntegral X] [IsLocallyNoetherian X]

/-- A closed point of a scheme of dimension `≥ 1` is not the generic point. -/
theorem generic_ne_of_closed (x₀ : X) (hcl : IsClosed ({x₀} : Set X)) (n : ℕ)
    (hdX : topologicalKrullDim X = (n + 1 : ℕ)) : genericPoint X ≠ x₀ := by
  intro h
  have hs : Subsingleton X := by
    refine ⟨fun a b => ?_⟩
    have hall : ∀ y : X, y = x₀ := fun y => by
      have : y ∈ closure {genericPoint X} := by
        rw [(genericPoint_spec X).def]; trivial
      rw [h, hcl.closure_eq] at this
      exact this
    rw [hall a, hall b]
  have := topologicalKrullDim_zero_of_discreteTopology X
  rw [hdX] at this
  have h' : ((n + 1 : ℕ) : WithBot ℕ∞) ≤ 0 := this
  have h'' : n + 1 ≤ 0 := by exact_mod_cast h'
  omega

/-- Step 1. -/
theorem exists_vanishing_seed (n : ℕ) (hdX : topologicalKrullDim X = (n + 1 : ℕ)) {A : Div X}
    (hA : IsBasisAmple X A) (x₀ : X) (hcl : IsClosed ({x₀} : Set X)) :
    ∃ m₁ : ℕ, 1 ≤ m₁ ∧ ∃ h₀ : X.functionField, h₀ ≠ 0 ∧ Div.IsEffective (divisorOf h₀ + m₁ • A) ∧
      x₀ ∈ (divisorOf h₀ + m₁ • A).supp := by
  have hη := generic_ne_of_closed x₀ hcl n hdX
  obtain ⟨B, ⟨m, hm, E, rfl⟩, hxB, hBU⟩ := hA.2.2.exists_subset_of_mem_open
    (a := genericPoint X) (u := ({x₀} : Set X)ᶜ) (by simpa using hη) hcl.isOpen_compl
  obtain ⟨h, h0, hh⟩ := E.2.2
  have hdiv : ∀ x : CodimOne X, (divisorOf h + m • A) x = E.1 x := fun x => by
    have := hh x
    show X.ord h x.1 + (m • A) x = E.1 x
    simp only [Pi.sub_apply] at this
    omega
  have hD : divisorOf h + m • A = E.1 := funext hdiv
  refine ⟨m, hm, h, h0, by rw [hD]; exact E.2.1, ?_⟩
  rw [hD]
  by_contra hn
  exact hBU hn rfl

variable {f : X ⟶ Spec (.of k)}

/-- Nonconstant functions give independent pairs after multiplication by `u ≠ 0`. -/
theorem linIndep_mul [Algebra k X.functionField] {u h : X.functionField} (hu : u ≠ 0)
    (hh : h ∉ Set.range (algebraMap k X.functionField)) : LinearIndependent k ![u, u * h] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  simp only [Algebra.smul_def] at hst
  have h2 : u * (algebraMap k X.functionField s + algebraMap k X.functionField t * h) = 0 := by
    rw [← hst]; ring
  have h3 := (mul_eq_zero.1 h2).resolve_left hu
  by_cases ht : t = 0
  · subst ht
    simp only [map_zero, zero_mul, add_zero] at h3
    exact ⟨(map_eq_zero_iff _ (algebraMap k X.functionField).injective).1 h3, rfl⟩
  · exfalso
    apply hh
    refine ⟨-(s / t), ?_⟩
    have htn : algebraMap k X.functionField t ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap k X.functionField).injective).2 ht
    rw [map_neg, map_div₀]
    field_simp
    linear_combination -h3

theorem two_indep_aux [IsProper f] (hX : NPVar X k f) (d : ℕ) (hdX : topologicalKrullDim X = (d + 1 : ℕ))
    (A : Div X) (hA : IsBasisAmple X A) (x₀ : X) (hcl : IsClosed ({x₀} : Set X)) :
    letI := functionFieldAlgebra f
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ V : Submodule k X.functionField,
      IsVan k (m • A) x₀ V → ∃ s ∈ V, ∃ t ∈ V, LinearIndependent k ![s, t] := by
  letI := functionFieldAlgebra f
  have hc : IsConstantField X k := Pdeg.isConstantField_of_npVar' hX
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  obtain ⟨m₁, hm₁, h₀, h₀0, h₀e, h₀s⟩ := exists_vanishing_seed d hdX hA x₀ hcl
  -- A has a point of positive coefficient
  have hApos : ∃ y : CodimOne X, 0 < A y := by
    by_contra hno
    push Not at hno
    have hA0 : A = 0 := funext fun y => le_antisymm (hno y) (hA.1 y)
    have hq : Div.IsEffective (divisorOf h₀) := by
      intro y; simpa [hA0] using h₀e y
    obtain ⟨c, hcc⟩ := (hc h₀).1 (Or.inl hq)
    have hc0 : c ≠ 0 := fun h => h₀0 (by rw [← hcc, h, map_zero])
    have : divisorOf h₀ = 0 := by
      rw [← hcc]
      funext y
      exact ord_algebraMap_eq_zero k hc hc0 y.1
    rw [this, hA0] at h₀s
    simp [Div.supp] at h₀s
  obtain ⟨y, hy⟩ := hApos
  refine ⟨m₁ + 1, by omega, fun m hm V hV => ?_⟩
  obtain ⟨h, hh0, hhe, hhy⟩ := FreshPair.exists_eff_nonvanishing hA (m - m₁) y
  have hnc : h ∉ Set.range (algebraMap k X.functionField) := by
    rintro ⟨c, hcc⟩
    have hc0 : c ≠ 0 := fun h' => hh0 (by rw [← hcc, h', map_zero])
    have : divisorOf h = 0 := by
      rw [← hcc]
      funext z
      exact ord_algebraMap_eq_zero k hc hc0 z.1
    rw [this] at hhy
    have : ((m - m₁) • A) y = ((m - m₁ : ℕ) : ℤ) * A y := by simp
    simp only [Pi.add_apply, Pi.zero_apply, zero_add] at hhy
    rw [this] at hhy
    have : (0 : ℤ) < ((m - m₁ : ℕ) : ℤ) := by exact_mod_cast (by omega : 0 < m - m₁)
    nlinarith
  have hsum : m • A = m₁ • A + (m - m₁) • A := by
    rw [← add_smul]; congr 1; omega
  have hdiv : divisorOf (h₀ * h) + m • A = (divisorOf h₀ + m₁ • A) + (divisorOf h + (m - m₁) • A) := by
    have e : divisorOf (h₀ * h) = divisorOf h₀ + divisorOf h := funext fun z => Scheme.ord_mul h₀0 hh0
    rw [e, hsum]; abel
  have hsum_eff : ∀ (D0 D1 : Div X), Div.IsEffective D0 → Div.IsEffective D1 → x₀ ∈ D0.supp →
      Div.IsEffective (D0 + D1) ∧ x₀ ∈ (D0 + D1).supp := by
    intro D0 D1 e0 e1 hs
    refine ⟨fun z => by have := e0 z; have := e1 z; simp only [Pi.add_apply, Pi.zero_apply] at *; omega, ?_⟩
    obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.1 hs
    refine Set.mem_iUnion₂.2 ⟨z, ?_, hxz⟩
    have := e0 z; have := e1 z
    have hz' : D0 z ≠ 0 := hz
    show (D0 + D1) z ≠ 0
    simp only [Pi.add_apply]
    omega
  have hrA : Div.IsEffective ((m - m₁) • A) := fun z => by
    have := hA.1 z
    simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul] at *
    positivity
  have key : ∀ g : X.functionField, g ≠ 0 → ∀ D1 : Div X, Div.IsEffective D1 →
      divisorOf g + m • A = (divisorOf h₀ + m₁ • A) + D1 → g ∈ V := by
    intro g hg D1 e1 hgd
    obtain ⟨e, hs⟩ := hsum_eff _ D1 h₀e e1 h₀s
    refine (hV g).2 ⟨(mem_L k hc).2 (Or.inr (by rw [hgd]; exact e)), Or.inr (by rw [hgd]; exact hs)⟩
  refine ⟨h₀, key h₀ h₀0 ((m - m₁) • A) hrA ?_, h₀ * h, key _ (mul_ne_zero h₀0 hh0) _ hhe hdiv,
    linIndep_mul h₀0 hnc⟩
  rw [hsum]; abel

end KLOS.NicePencil.IsPairProof

end
