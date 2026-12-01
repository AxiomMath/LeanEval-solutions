module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.GenPos.LocalNonVert
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.IsPair.GeomIntegral.Coheight
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.Ample

set_option maxSynthPendingDepth 3

/-!
# Existence of a non-vertical pair

Using only base point freeness and the topological-basis property of an ample divisor `A`, we
construct, for `y` with `x₀ ∉ closure {y}` and `m ≫ 0`, sections `s, t ∈ V_m(x₀)` such that for a
closed point `z ∈ closure {y}` the section `s` does not vanish near `z`, `t` vanishes at `z`, and
neither vanishes along `y`.  Then `nonVert_of_local` gives `NonVertAt`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.NicePencil.GenPos

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

theorem supp_add_of_effective {D D' : Div X} (hD : Div.IsEffective D) (hD' : Div.IsEffective D') :
    (D + D').supp = D.supp ∪ D'.supp := by
  ext z
  simp only [Set.mem_union, mem_supp_iff_exists, Pi.add_apply]
  constructor
  · rintro ⟨y, hy, hz⟩
    by_cases h : D y = 0
    · right; refine ⟨y, ?_, hz⟩; intro h'; apply hy; rw [h, h']; rfl
    · left; exact ⟨y, h, hz⟩
  · rintro (⟨y, hy, hz⟩ | ⟨y, hy, hz⟩)
    · refine ⟨y, ?_, hz⟩
      have := hD y; have := hD' y; omega
    · refine ⟨y, ?_, hz⟩
      have := hD y; have := hD' y; omega

theorem coeff_eq_zero_of_not_mem_supp {D : Div X} {y : CodimOne X} {z : X}
    (hz : z ∈ closure ({y.1} : Set X)) (h : z ∉ D.supp) : D y = 0 := by
  by_contra hne
  exact h (mem_supp_iff_exists.2 ⟨y, hne, hz⟩)

section Ample

variable {A : Div X} (hA : IsBasisAmple X A)

include hA in
theorem exists_linSys_avoid (m₂ : ℕ) (p : X) : ∃ E : LinSys X (m₂ • A), p ∉ E.1.supp := by
  rcases Nat.eq_zero_or_pos m₂ with rfl | hpos
  · refine ⟨⟨0, fun _ => le_refl _, ?_⟩, ?_⟩
    · simpa using LinEquiv.refl (0 : Div X)
    · simp [Div.supp, mem_supp_iff_exists]
  · exact hA.2.1 m₂ hpos p

include hA in
/-- Padding: enlarge `E ∈ |m₁ A|` to an element of `|m A|` with larger support, still avoiding a
point `p` not in the support of `E`. -/
theorem exists_pad {m₁ m : ℕ} (hm : m₁ ≤ m) (E : LinSys X (m₁ • A)) (p : X) (hp : p ∉ E.1.supp) :
    ∃ E' : LinSys X (m • A), E.1.supp ⊆ E'.1.supp ∧ p ∉ E'.1.supp := by
  obtain ⟨E₂, hE₂⟩ := exists_linSys_avoid hA (m - m₁) p
  have hmeq : m • A = m₁ • A + (m - m₁) • A := by
    rw [← add_nsmul, Nat.add_sub_cancel' hm]
  refine ⟨⟨E.1 + E₂.1, fun x => add_nonneg (E.2.1 x) (E₂.2.1 x), ?_⟩, ?_, ?_⟩
  · rw [hmeq]; exact E.2.2.add E₂.2.2
  · show E.1.supp ⊆ (E.1 + E₂.1).supp
    rw [supp_add_of_effective E.2.1 E₂.2.1]; exact Set.subset_union_left
  · show p ∉ (E.1 + E₂.1).supp
    rw [supp_add_of_effective E.2.1 E₂.2.1]
    rintro (h | h)
    · exact hp h
    · exact hE₂ h

include hA in
theorem exists_linSys_open {U : Set X} (hU : IsOpen U) {p : X} (hp : p ∈ U) :
    ∃ m₁ : ℕ, 1 ≤ m₁ ∧ ∃ E : LinSys X (m₁ • A), p ∉ E.1.supp ∧ (E.1.supp)ᶜ ⊆ U := by
  obtain ⟨_, ⟨m₁, hm₁, E, rfl⟩, hpV, hVU⟩ := hA.2.2.exists_subset_of_mem_open hp hU
  exact ⟨m₁, hm₁, E, hpV, hVU⟩

end Ample

section Main

variable {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

theorem exists_section_of_linSys [Algebra k X.functionField] [IsNormal X]
    (hκ : IsConstantField X k) {A : Div X} {m : ℕ} {x₀ : X}
    {V : Submodule k X.functionField} (hV : IsVan k (m • A) x₀ V)
    (E : LinSys X (m • A)) (hx : x₀ ∈ E.1.supp) :
    ∃ g : X.functionField, g ≠ 0 ∧ g ∈ V ∧ divisorOf g + m • A = E.1 := by
  obtain ⟨g, hg0, hg⟩ := E.2.2
  have hdiv : divisorOf g + m • A = E.1 := by
    funext x
    have := hg x
    simp only [divisorOf, Pi.add_apply, Pi.sub_apply] at this ⊢
    omega
  refine ⟨g, hg0, (hV g).2 ⟨(mem_L k hκ).2 (Or.inr (by rw [hdiv]; exact E.2.1)), Or.inr ?_⟩, hdiv⟩
  rw [hdiv]; exact hx

theorem nonVert_exists_y [IsProper f] (hX : NPVar X k f) (d : ℕ) (hd1 : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (A : Div X) (hA : IsBasisAmple X A) (x₀ : X)
    (hcl : IsClosed ({x₀} : Set X)) (y : CodimOne X) (hy : x₀ ∉ closure ({y.1} : Set X)) :
    letI := functionFieldAlgebra f
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ V : Submodule k X.functionField,
      IsVan k (m • A) x₀ V → ∃ p : V × V, NonVertAt (k := k) (m • A) y p.1 p.2 := by
  letI := functionFieldAlgebra f
  haveI := hX.isIntegral
  haveI := hX.isLocallyNoetherian
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  have hκ : IsConstantField X k := Pdeg.isConstantField_of_npVar' hX
  haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_isProjectiveHom hX.proj
  haveI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  obtain ⟨z, hzcl, hzc⟩ := (jacobsonSpace_iff_locallyClosed.mp ‹_›) (closure ({y.1} : Set X))
    ⟨y.1, subset_closure rfl⟩ isClosed_closure.isLocallyClosed
  have hzx : z ≠ x₀ := fun h => hy (h ▸ hzcl)
  have hzy : y.1 ≠ z := by
    intro h
    have h1 := NicePencil.IsPairProof.coheight_closedPoint hX hdX z hzc
    have h2 := y.2
    rw [h] at h2
    rw [h1] at h2
    have : d + 1 = 1 := by exact_mod_cast h2
    omega
  -- data for `s`
  obtain ⟨ms, hms, Es, hzEs, hEsU⟩ := exists_linSys_open hA (U := ({x₀} : Set X)ᶜ)
    hcl.isOpen_compl (p := z) hzx
  have hx₀Es : x₀ ∈ Es.1.supp := by
    by_contra h; exact hEsU h rfl
  -- data for `t`
  have hUt : IsOpen (({x₀} ∪ {z} : Set X)ᶜ) :=
    (hcl.union hzc).isOpen_compl
  obtain ⟨mt, hmt, Et, hyEt, hEtU⟩ := exists_linSys_open hA (U := ({x₀} ∪ {z} : Set X)ᶜ)
    hUt (p := y.1) (by
      rintro (h | h)
      · exact hy (by rw [← Set.mem_singleton_iff.1 h]; exact subset_closure rfl)
      · exact hzy (Set.mem_singleton_iff.1 h))
  have hx₀Et : x₀ ∈ Et.1.supp := by
    by_contra h; exact hEtU h (Or.inl rfl)
  have hzEt : z ∈ Et.1.supp := by
    by_contra h; exact hEtU h (Or.inr rfl)
  refine ⟨max ms mt, le_trans hms (le_max_left _ _), fun m hm V hV => ?_⟩
  obtain ⟨Es', hsub_s, hz_s⟩ := exists_pad hA (le_trans (le_max_left _ _) hm) Es z hzEs
  obtain ⟨Et', hsub_t, hy_t⟩ := exists_pad hA (le_trans (le_max_right _ _) hm) Et y.1 hyEt
  obtain ⟨s, hs0, hsV, hsd⟩ := exists_section_of_linSys hκ hV Es' (hsub_s hx₀Es)
  obtain ⟨t, ht0, htV, htd⟩ := exists_section_of_linSys hκ hV Et' (hsub_t hx₀Et)
  refine ⟨(⟨s, hsV⟩, ⟨t, htV⟩), ?_⟩
  refine nonVert_of_local hX (m • A) y s t hs0 ht0 z hzcl ?_ ?_ ?_ ?_ ?_
  · rw [hsd]; exact hz_s
  · rw [htd]; exact hsub_t hzEt
  · rw [htd]; exact Et'.2.1
  · have := coeff_eq_zero_of_not_mem_supp (D := divisorOf s + m • A) (y := y) hzcl
      (by rw [hsd]; exact hz_s)
    simpa using this
  · have := coeff_eq_zero_of_not_mem_supp (D := divisorOf t + m • A) (y := y)
      (subset_closure rfl) (by rw [htd]; exact hy_t)
    simpa using this

end Main

end KLOS.NicePencil.GenPos

end
