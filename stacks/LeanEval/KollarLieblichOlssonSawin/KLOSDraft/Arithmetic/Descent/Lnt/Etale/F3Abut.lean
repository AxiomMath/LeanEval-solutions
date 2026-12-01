module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.Etale.F3Kummer

set_option maxSynthPendingDepth 3

/-!
# F3: finiteness of the abutment of a spectral sequence in one degree.

Degree-restricted form of Stacks 0132 (4): for a *Serre* class `P` (closed under subobjects and
quotients), `E_∞^{p,q}` is a subquotient of `E_2^{p,q}` alone, so `P` of the `E_2` terms along a
total degree gives `P` of the abutment in that degree.
-/

@[expose] public section

universe v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.SpectralSequence

namespace KLOS.Descent.Lnt.F3

variable {C : Type u} [Category.{v} C] [Abelian C] (P : ObjectProperty C) [P.IsSerreClass]

theorem prop_homology {K : Type*} {c : ComplexShape K} (X : HomologicalComplex C c) (i : K)
    (h : P (X.X i)) : P (X.homology i) := by
  haveI : Mono (X.iCycles i) := inferInstance
  haveI : Epi (X.homologyπ i) := inferInstance
  exact P.prop_of_epi (X.homologyπ i) (P.prop_of_mono (X.iCycles i) h)

theorem prop_page_pos {ι : Type*} {c : ℤ → ComplexShape ι} {r₀ : ℤ}
    (E : SpectralSequence C c r₀) {r : ℤ} (hr : r₀ ≤ r) (pq : ι)
    (h : P ((E.page r hr).X pq)) : ∀ r' : ℤ, r ≤ r' → ∀ (hr' : r₀ ≤ r'), P ((E.page r' hr').X pq) := by
  intro r' hle
  induction r', hle using Int.leInduction with
  | base => exact fun _ => h
  | succ m hm ih =>
    have hm0 : r₀ ≤ m := hr.trans hm
    intro _
    exact P.prop_of_iso (E.iso m (m + 1) pq rfl hm0) (prop_homology P _ pq (ih hm0))

theorem prop_pageInfinity_pos {ι : Type*} {c : ℤ → ComplexShape ι} {r₀ : ℤ}
    (E : SpectralSequence C c r₀) {r : ℤ} (hr : r₀ ≤ r) (pq : ι)
    (h : P ((E.page r hr).X pq)) [E.HasPageInfinityAt pq] : P (E.pageInfinity pq) := by
  have h₁ : E.HasEdgeMonoAtFrom pq (max r (E.rMin pq)) :=
    E.hasEdgeMonoAtFrom_of_GE pq (E.rMin pq) _ (le_max_right _ _)
  have h₂ : E.HasEdgeEpiAtFrom pq (max r (E.rMin pq)) :=
    E.hasEdgeEpiAtFrom_of_GE pq (E.rMin pq) _ (le_max_right _ _)
  exact P.prop_of_iso (E.pageInfinityIso pq (max r (E.rMin pq))).symm
    (prop_page_pos P E hr pq h (max r (E.rMin pq)) (le_max_left _ _) _)

/-- **Degree-`n` finiteness from the second page.**  For a Serre class `P`, if the terms of `E₂`
of total degree `n` lie in `P`, so does `H n`. -/
theorem AbutsTo_prop_degree {E : CohomologicalSpectralSequence C 0} {H : ℤ → C}
    (hE : AbutsTo E H) {r : ℤ} (hr : 0 ≤ r) (n : ℤ)
    (h : ∀ p q : ℤ, p + q = n → P ((E.page r hr).X (p, q))) : P (H n) := by
  obtain ⟨hinf, F, hF, hbounds, hgr⟩ := hE
  obtain ⟨a, b, hab, htop, hbot⟩ := hbounds n
  refine prop_of_filtration P (F n) (fun p => hF n (by omega)) a b hab htop hbot fun p => ?_
  obtain ⟨q, rfl⟩ : ∃ q, n = p + q := ⟨n - p, by omega⟩
  have : E.HasPageInfinityAt (p, q) := hinf p q
  exact P.prop_of_iso (hgr p q).some (prop_pageInfinity_pos P E hr (p, q) (h p q rfl))

end KLOS.Descent.Lnt.F3

end
