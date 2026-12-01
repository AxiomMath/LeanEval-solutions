module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.SepAmple.Rigid
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.SepAmple.Gen
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Proved.DimGe

set_option maxSynthPendingDepth 3

/-!
# Points of a fibre are closed (helpers for `isAmple_of_separating_sections`)

If `L` has sections separating closed points and `t` is a family of sections of `L^{m₀}` such that
the loci `X_{tᵢ}` are saturated for a map `p` (`H1`), then every point in the `p`-fibre of a closed
point is closed.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.Ample

universe u

namespace KLOS.Lsim

open KLOS.Link KLOS.Link.Lift

variable {X : Scheme.{u}} {k : Type u} [Field k] [IsIntegral X] [IsLocallyNoetherian X]

/-- Closed irreducible sets that are not a point contain two distinct closed points. -/
theorem exists_two_closed_points [JacobsonSpace X] {T : Set X} (hT : IsClosed T) (z : X) (hz : z ∈ T)
    (hzc : ¬ IsClosed ({z} : Set X)) :
    ∃ a b : X, a ∈ T ∧ b ∈ T ∧ a ≠ b ∧ IsClosed ({a} : Set X) ∧ IsClosed ({b} : Set X) := by
  obtain ⟨a, haT, hac⟩ := nonempty_inter_closedPoints (X := X) ⟨z, hz⟩ hT.isLocallyClosed
  have hac' : IsClosed ({a} : Set X) := by simpa [closedPoints] using hac
  have hza : z ≠ a := fun h => hzc (h ▸ hac')
  obtain ⟨b, hbT, hbc⟩ := nonempty_inter_closedPoints (X := X) (Z := T ∩ {a}ᶜ) ⟨z, hz, hza⟩
    (hT.isLocallyClosed.inter hac'.isOpen_compl.isLocallyClosed)
  refine ⟨a, b, haT, hbT.1, fun h => hbT.2 h.symm, hac', ?_⟩
  simpa [closedPoints] using hbc

theorem points_closed_in_fibre (f : X ⟶ Spec (.of k)) [IsProper f] [JacobsonSpace X] (L : X.Modules) [IsInvertibleModule X L]
    {m₀ : ℕ} (hm₀ : 0 < m₀) {r : ℕ} (t : Fin (r + 1) → Γ(tensorPowModule X L m₀, ⊤))
    (F : Set X) (hF : IsClosed F) (i : Fin (r + 1)) (hFi : F ⊆ nonvanishingLocus _ (t i))
    (hsep : ∀ a b : X, IsClosed ({a} : Set X) → IsClosed ({b} : Set X) → a ≠ b →
      ∃ (m : ℕ) (s : Γ(tensorPowModule X L m, ⊤)), 0 < m ∧ a ∈ nonvanishingLocus _ s ∧
        b ∉ nonvanishingLocus _ s)
    (z : X) (hz : z ∈ F) : IsClosed ({z} : Set X) := by
  by_contra hzc
  obtain ⟨a, b, haT, hbT, hab, hac, hbc⟩ :=
    exists_two_closed_points (X := X) (isClosed_closure : IsClosed (closure {z})) z
      (subset_closure rfl) hzc
  have hTF : closure ({z} : Set X) ⊆ F := closure_minimal (Set.singleton_subset_iff.2 hz) hF
  have hTirr : IsIrreducible (closure ({z} : Set X)) := isIrreducible_singleton.closure
  set I : X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal (X := X)
    ⟨closure {z}, isClosed_closure⟩ with hI
  let ι : I.subscheme ⟶ X := I.subschemeι
  haveI : IsClosedImmersion ι := inferInstance
  haveI hWint : AlgebraicGeometry.IsIntegral I.subscheme :=
    KLOS.Bertini.Tuple.Proved.isIntegral_subscheme_vanishingIdeal (X := X) isClosed_closure hTirr
  haveI : IsProper (ι ≫ f) := inferInstance
  have hrange : Set.range ι.base = closure {z} := by
    show Set.range I.subschemeι.base = _
    rw [Scheme.IdealSheafData.range_subschemeι]
    simp [I, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  obtain ⟨m, s, hm, has, hbs⟩ := hsep a b hac hbc hab
  obtain ⟨Pg1, -, hPg1, -, -, -⟩ := exists_secPow L hm₀ m
  obtain ⟨Pg2, -, hPg2, -, -, -⟩ := exists_secPow L hm m₀
  obtain ⟨u', hu'⟩ := nonvanishing_cast (Nat.mul_comm m₀ m) L (Pg2 (t i))
  haveI hinvN : IsInvertibleModule I.subscheme
      ((Scheme.Modules.pullback ι).obj (tensorPowModule X L (m * m₀))) :=
    Stacks.Chow.GenuineChern.isInvertible_pullback ι _
  have hu : nonvanishingLocus _ (pullbackGlobalSections ι _ u') = Set.univ := by
    rw [nonvanishingLocus_pullbackGlobalSections, hu', hPg2]
    refine Set.eq_univ_of_forall fun w => ?_
    exact hFi (hTF (hrange ▸ ⟨w, rfl⟩))
  have hdich := nv_dichotomy (ι ≫ f) _ (pullbackGlobalSections ι _ u')
    (pullbackGlobalSections ι _ (Pg1 s)) hu
  rw [nonvanishingLocus_pullbackGlobalSections, hPg1] at hdich
  obtain ⟨a', ha'⟩ : a ∈ Set.range ι.base := hrange ▸ haT
  obtain ⟨b', hb'⟩ : b ∈ Set.range ι.base := hrange ▸ hbT
  rcases hdich with h | h
  · have : a' ∈ (ι.base ⁻¹' nonvanishingLocus (tensorPowModule X L m) s) := by
      rw [Set.mem_preimage]
      have e : ι.base a' = a := ha'
      rw [e]; exact has
    rw [h] at this; exact this
  · have : b' ∈ (ι.base ⁻¹' nonvanishingLocus (tensorPowModule X L m) s) := by rw [h]; trivial
    have e : ι.base b' = b := hb'
    rw [Set.mem_preimage, e] at this
    exact hbs this

end KLOS.Lsim

end
