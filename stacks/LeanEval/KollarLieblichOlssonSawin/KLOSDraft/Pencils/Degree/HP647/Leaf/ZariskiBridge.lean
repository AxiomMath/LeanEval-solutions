module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.ZariskiBasic

set_option maxSynthPendingDepth 3

/-!
# Nonempty Zariski open subsets are `IsGeneral`

`KLOS.IsZariskiOpen` (`ProjectiveGeometry/ZariskiBasic.lean`, used for good pairs) versus
`KLOS.Bertini.IsGeneral` (`Bertini/Defs.lean`, used for Bertini): a nonempty Zariski open subset
of a finite-dimensional vector space is "general".
-/

@[expose] public noncomputable section

namespace KLOS.HP647.Leaf

variable {k : Type*} [Field k]

theorem isGeneral_of_isZariskiOpen {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {S : Set V} (hS : IsZariskiOpen (k := k) S) (hne : S.Nonempty) :
    Bertini.IsGeneral (k := k) (V := V) (fun v => v ∈ S) := by
  classical
  obtain ⟨n, b, T, hT⟩ := hS
  obtain ⟨s₀, hs₀⟩ := hne
  have h1 : ¬ ∀ p ∈ T, MvPolynomial.eval (fun i => b.repr s₀ i) p = 0 := by
    intro h
    have : s₀ ∈ Sᶜ := by rw [hT]; exact h
    exact this hs₀
  push Not at h1
  obtain ⟨p, hpT, hp⟩ := h1
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hp
  obtain ⟨G, hG0, hG⟩ := Bertini.exists_poly_of_basis (Module.finBasis k V) b p hp0
  refine ⟨G, hG0, fun v hv => ?_⟩
  by_contra hvS
  have hv' : v ∈ Sᶜ := hvS
  rw [hT] at hv'
  apply hv
  have := hG v
  have h2 : MvPolynomial.eval (fun i => b.repr v i) p = 0 := hv' p hpT
  rw [show Bertini.coords v = fun i => (Module.finBasis k V).repr v i from rfl]
  have h3 : MvPolynomial.eval (⇑((Module.finBasis k V).repr v)) G =
      MvPolynomial.eval (⇑(b.repr v)) p := this
  rw [h3]; exact h2

end KLOS.HP647.Leaf

end
