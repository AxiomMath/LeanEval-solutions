module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.WeilAlg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.WeilSpread
public import StacksFrontier.AlgebraicGeometry.Chow.FibreCycles.StalkPrimes
public import StacksFrontier.AlgebraicGeometry.BlowupTwistUnit.StalkAtCentre

set_option maxSynthPendingDepth 3

/-!
# Weil's extension theorem: purity along the diagonal (interface, agent 2)

Scheme-level form of `KLOS.AV.exists_prime_height_le_one_not_mem_localization`.
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace KLOS.AV

/-- The image of the stalk at `v` in the stalk at the generic point (the local subring of the
function field). -/
def localSubring (T : Scheme.{u}) [IsIntegral T] (v : T) : Subring (T.presheaf.stalk (genericPoint T)) :=
  (T.presheaf.stalkSpecializes (genericPoint_specializes v)).hom.range

/-- The stalk at the generic point is a localization (indeed the fraction field) of any stalk of
an integral scheme. -/
theorem isFractionRing_stalk_genericPoint (P : Scheme.{u}) [IsIntegral P] (w : P) :
    letI : Algebra (P.presheaf.stalk w) (P.presheaf.stalk (genericPoint P)) :=
      (P.presheaf.stalkSpecializes (genericPoint_specializes w)).hom.toAlgebra
    IsFractionRing (P.presheaf.stalk w) (P.presheaf.stalk (genericPoint P)) := by
  letI : Algebra (P.presheaf.stalk w) (P.presheaf.stalk (genericPoint P)) :=
    (P.presheaf.stalkSpecializes (genericPoint_specializes w)).hom.toAlgebra
  have hbot : P.fromSpecStalk w (⟨⊥, inferInstance⟩ : PrimeSpectrum (P.presheaf.stalk w)) =
      genericPoint P := by
    obtain ⟨q, hq⟩ : genericPoint P ∈ Set.range (P.fromSpecStalk w) := by
      rw [Scheme.range_fromSpecStalk]; exact genericPoint_specializes w
    refine (Specializes.antisymm ?_ ?_).eq
    · rw [← hq]
      exact ((PrimeSpectrum.le_iff_specializes _ _).mp bot_le).map (P.fromSpecStalk w).continuous
    · exact genericPoint_specializes _
  have := Stacks.Chow.isLocalization_stalk_of_specializes (genericPoint_specializes w)
    ⟨⊥, inferInstance⟩ hbot
  unfold IsFractionRing
  rw [← Ideal.primeCompl_bot]
  exact this

/-- **Purity along a closed subscheme (diagonal).**  `P` integral Noetherian with UFD stalks, `X`
integral Noetherian, `δ : X ⟶ P` a closed immersion, `z : X`, `g` in the function field of `P` not
in the local subring at `δ z`.  Then some generization `y` of `z` in `X` of codimension `≤ 1` has
`g ∉ localSubring P (δ y)`. -/
theorem exists_codim_le_one_not_mem_localSubring {X P : Scheme.{u}} [IsIntegral X] [IsIntegral P]
    [IsNoetherian X] [IsNoetherian P] (δ : X ⟶ P) [IsClosedImmersion δ]
    (hUFD : ∀ p : P, UniqueFactorizationMonoid (P.presheaf.stalk p))
    (z : X) (g : P.presheaf.stalk (genericPoint P)) (hg : g ∉ localSubring P (δ z)) :
    ∃ y : X, y ⤳ z ∧ ringKrullDim (X.presheaf.stalk y) ≤ 1 ∧ g ∉ localSubring P (δ y) := by
  classical
  set w := δ z with hw
  set π := (δ.stalkMap z).hom with hπdef
  have hπ : Function.Surjective π := (δ.stalkMap_surjective z)
  letI : Algebra (P.presheaf.stalk w) (P.presheaf.stalk (genericPoint P)) :=
    (P.presheaf.stalkSpecializes (genericPoint_specializes w)).hom.toAlgebra
  haveI := isFractionRing_stalk_genericPoint P w
  haveI : UniqueFactorizationMonoid (P.presheaf.stalk w) := hUFD w
  have hg' : ∀ x : P.presheaf.stalk w, algebraMap _ _ x ≠ g := by
    intro x hx
    exact hg ⟨x, hx⟩
  obtain ⟨Q', hQ', hht, hnot⟩ := exists_prime_height_le_one_not_mem_localization π hπ g hg'
  let q : PrimeSpectrum (X.presheaf.stalk z) := ⟨Q', hQ'⟩
  refine ⟨X.fromSpecStalk z q, Stacks.Chow.specializes_fromSpecStalk z q, ?_, ?_⟩
  · letI : Algebra (X.presheaf.stalk z) (X.presheaf.stalk (X.fromSpecStalk z q)) :=
      (X.presheaf.stalkSpecializes (Stacks.Chow.specializes_fromSpecStalk z q)).hom.toAlgebra
    haveI := Stacks.Chow.isLocalization_stalk_of_specializes
      (Stacks.Chow.specializes_fromSpecStalk z q) q rfl
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q' (X.presheaf.stalk (X.fromSpecStalk z q))]
    exact_mod_cast hht
  · rintro ⟨u, hu⟩
    let p : PrimeSpectrum (P.presheaf.stalk w) := ⟨Q'.comap π, Ideal.comap_isPrime _ _⟩
    have hp : P.fromSpecStalk w p = δ (X.fromSpecStalk z q) :=
      by
        have h := Scheme.SpecMap_stalkMap_fromSpecStalk δ (x := z)
        have key : (P.fromSpecStalk w) ((Spec.map (δ.stalkMap z)) q) =
            δ (X.fromSpecStalk z q) := by
          have h2 := congrArg (fun φ : Spec (X.presheaf.stalk z) ⟶ P => φ q) h
          exact h2
        exact key
    have hspec : δ (X.fromSpecStalk z q) ⤳ w := hp ▸ Stacks.Chow.specializes_fromSpecStalk w p
    letI : Algebra (P.presheaf.stalk w) (P.presheaf.stalk (δ (X.fromSpecStalk z q))) :=
      (P.presheaf.stalkSpecializes hspec).hom.toAlgebra
    haveI := Stacks.Chow.isLocalization_stalk_of_specializes hspec p hp
    obtain ⟨a, s, hs⟩ := IsLocalization.exists_mk'_eq p.asIdeal.primeCompl u
    have hspec' := IsLocalization.mk'_spec (P.presheaf.stalk (δ (X.fromSpecStalk z q)))
      a s
    rw [hs] at hspec'
    have hcomp : ∀ x : P.presheaf.stalk w,
        (P.presheaf.stalkSpecializes (genericPoint_specializes (δ (X.fromSpecStalk z q)))).hom
          (algebraMap _ (P.presheaf.stalk (δ (X.fromSpecStalk z q))) x) =
        algebraMap (P.presheaf.stalk w) (P.presheaf.stalk (genericPoint P)) x := by
      intro x
      change (P.presheaf.stalkSpecializes (genericPoint_specializes (δ (X.fromSpecStalk z q)))).hom
        ((P.presheaf.stalkSpecializes hspec).hom x) = _
      rw [← ConcreteCategory.comp_apply, TopCat.Presheaf.stalkSpecializes_comp]
      rfl
    apply hnot
    refine ⟨a, s, s.2, ?_⟩
    rw [← hcomp s, ← hcomp a, ← hu, ← map_mul, mul_comm, hspec']

end KLOS.AV

end
