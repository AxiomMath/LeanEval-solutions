module

public import StacksFrontier.Algebra.Category.Ring.Epi.GenericFlatness

set_option maxSynthPendingDepth 3

/-!
# Generic surjectivity on spectra (cluster P-core, helper for `horizontal_dense`)

If `S ⊆ B` are domains with `B` a finitely generated `S`-algebra, then every prime of `S` outside
a nonempty open set `D(e)` is the contraction of a prime of `B` (Atiyah–Macdonald 5.23 / Chevalley /
generic freeness: `B[1/e]` is free over `S[1/e]` for suitable `e`, nonzero hence faithfully flat).
-/

@[expose] public noncomputable section

universe u

namespace KLOS.FibresB

theorem exists_ne_zero_forall_prime_comap {S B : Type u} [CommRing S] [IsDomain S] [CommRing B]
    [IsDomain B] [Algebra S B] (hinj : Function.Injective (algebraMap S B))
    [Algebra.FiniteType S B] :
    ∃ e : S, e ≠ 0 ∧ ∀ 𝔭 : Ideal S, 𝔭.IsPrime → e ∉ 𝔭 →
      ∃ Q : Ideal B, Q.IsPrime ∧ Q.comap (algebraMap S B) = 𝔭 := by
  obtain ⟨f, hf, -, -, hfree, -⟩ :=
    Algebra.exists_ne_zero_isFinitePresentationFreeAway (R := S) (S := B) (M := B)
  refine ⟨f, hf, fun p hp hfp => ?_⟩
  let Rf := Localization.Away f
  let Bf := Localization (Algebra.algebraMapSubmonoid B (Submonoid.powers f))
  have hfB : algebraMap S B f ≠ 0 := by
    simpa using (map_ne_zero_iff _ hinj).mpr hf
  have hle : Algebra.algebraMapSubmonoid B (Submonoid.powers f) ≤ nonZeroDivisors B := by
    rintro _ ⟨x, ⟨n, rfl⟩, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (by simpa using pow_ne_zero n hfB)
  haveI : IsDomain Bf := IsLocalization.isDomain_localization hle
  haveI : Module.FaithfullyFlat Rf Bf := Module.FaithfullyFlat.instOfNontrivialOfFree _ _
  have hsq : (algebraMap B Bf).comp (algebraMap S B) =
      (algebraMap Rf Bf).comp (algebraMap S Rf) := by
    ext x
    exact (IsLocalization.map_eq (M := Submonoid.powers f)
      (T := Algebra.algebraMapSubmonoid B (Submonoid.powers f)) (S := Rf) (Q := Bf)
      (g := algebraMap S B) (Submonoid.map_le_iff_le_comap.mp le_rfl) x).symm
  have h1 : (⟨p, hp⟩ : PrimeSpectrum S) ∈ Set.range (PrimeSpectrum.comap (algebraMap S Rf)) := by
    rw [PrimeSpectrum.localization_away_comap_range Rf f]
    exact hfp
  obtain ⟨q', hq'⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := Rf) (B := Bf)
    h1.choose
  have hq'' := congrArg PrimeSpectrum.asIdeal hq'
  have hc := congrArg PrimeSpectrum.asIdeal h1.choose_spec
  refine ⟨(PrimeSpectrum.comap (algebraMap B Bf) q').asIdeal, inferInstance, ?_⟩
  simp only [PrimeSpectrum.comap_asIdeal] at hq'' hc ⊢
  rw [Ideal.comap_comap, hsq, ← Ideal.comap_comap, hq'']
  exact hc

end KLOS.FibresB

end
