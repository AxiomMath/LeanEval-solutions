module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.TanGenField
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.TanSep
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.TanVeroneseMul
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.VanSysAux
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LinkProofs.ZGroup.MulCross

set_option maxSynthPendingDepth 3

/-!
# Ratio bookkeeping for Ji 2.12 (`n ≥ 3`)

* `exists_frac_ratios`: every element of `K(X)` is a quotient of polynomials in the ratios
  `ρ_j = s_j/s_i` (variant of `adjoin_ratios_eq_top`).
* `exists_jetOne_family`: sections `a_j = s_j - c_j s_i` with germ in `𝔪ₓ`, and their ratios.
* `isRatio_mulSec_right_nat`: ratios are compatible with multiplication by a fixed first factor.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample KLOS.Bertini KLOS.Bertini.Jouanolou
  KLOS.LeanEvalDefs
open Stacks.ProjectiveFromSections Stacks.ProjectiveSpaceChartRatio
open Stacks.ImmersionEvaluationSurjective

universe u

namespace KLOS.Ji.Tan

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  {L : X.Modules} [IsInvertibleModule X L]

theorem exists_frac_ratios [IsIntegral X] [LocallyOfFiniteType f] {N : ℕ}
    (s : Fin (N + 1) → Γ(L, ⊤)) (hs : GeneratesStalks s)
    (hcl : IsClosedImmersion (toProjectiveSpaceOver s hs f))
    {i : Fin (N + 1)} (hi : genericPoint X ∈ nvCover s i) :
    letI := KLOS.functionFieldAlgebra f
    ∃ ρ : {j : Fin (N + 1) // j ≠ i} → X.functionField,
      (∀ j, IsRatio (L := L) (s i) (s j.1) (ρ j)) ∧
      ∀ κ : X.functionField, ∃ p q : MvPolynomial {j : Fin (N + 1) // j ≠ i} k,
        MvPolynomial.aeval ρ q ≠ 0 ∧ κ * MvPolynomial.aeval ρ q = MvPolynomial.aeval ρ p := by
  letI := KLOS.functionFieldAlgebra f
  have hφ : SurjectiveOnStalks (toPolynomialModel s hs f) := by
    unfold toPolynomialModel
    infer_instance
  refine ⟨fun j => X.presheaf.germ (nvCover s i) (genericPoint X) hi (ratio s i j.1),
    fun j => ⟨nvCover s i, hi, ratio s i j.1, ratio_smul s i j.1, rfl⟩, fun κ => ?_⟩
  obtain ⟨p, q, hq, hpq⟩ := KLOS.Gen.exists_frac_of_surjectiveOnStalks s hs f hφ hi κ
  exact ⟨p, q, hq.ne_zero, hpq⟩

theorem exists_jetOne_family [IsAlgClosed k] [LocallyOfFiniteType f] {N : ℕ}
    (s : Fin (N + 1) → Γ(L, ⊤)) {i : Fin (N + 1)} {x : X} (hx : IsClosed ({x} : Set X))
    (hi : x ∈ nvCover s i) :
    ∃ c : Fin (N + 1) → k, ∀ j, (ofSec f L (s j) - c j • ofSec f L (s i) :
      Stacks.Bertini.globalSections k f L) ∈ jetSub f L x 1 := by
  have hrat : ∀ j, ∃ c : k, (X.presheaf.germ (nvCover s i) x hi).hom (ratio s i j)
      - baseGerm f x c ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) :=
    fun j => exists_sub_baseGerm_mem_maximalIdeal f hx _
  choose c hc using hrat
  refine ⟨c, fun j => ?_⟩
  have hgerm : (L.presheaf.Γgerm x).hom ((ofSec f L (s j) - c j • ofSec f L (s i) :
      Stacks.Bertini.globalSections k f L) : Γ(L, ⊤)) =
      (L.presheaf.Γgerm x).hom (s j) - baseGerm f x (c j) • (L.presheaf.Γgerm x).hom (s i) := by
    have h1 : (L.presheaf.Γgerm x).hom ((ofSec f L (s j) - c j • ofSec f L (s i) :
        Stacks.Bertini.globalSections k f L) : Γ(L, ⊤)) =
        (L.presheaf.Γgerm x).hom (s j) -
          (L.presheaf.Γgerm x).hom ((c j • ofSec f L (s i) :
            Stacks.Bertini.globalSections k f L) : Γ(L, ⊤)) := map_sub _ _ _
    rw [h1, germ_smul_ofSec]
  show (L.presheaf.Γgerm x).hom _ ∈ maxPowSmul L x 1
  rw [hgerm, ← germ_ratio_smul_Γgerm, ← sub_smul, maxPowSmul]
  exact Submodule.smul_mem_smul (by simpa using hc j) Submodule.mem_top

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive
  Stacks.SectionRingGeometric.schemeTensorRightAdditive

/-- Ratios are compatible with multiplication by a fixed *first* factor. -/
theorem isRatio_mulSec_right_nat [IsIntegral X] (n m : ℕ) (w : Γ(tensorPowModule X L (n : ℤ), ⊤))
    {u u' : Γ(tensorPowModule X L (m : ℤ), ⊤)} {τ : X.functionField}
    (h : IsRatio (L := tensorPowModule X L (m : ℤ)) u u' τ) :
    IsRatio (L := tensorPowModule X L ((n + m : ℕ) : ℤ))
      (KLOS.Ji.mulSec (L₀ := L) (a := (n : ℤ)) (b := (m : ℤ)) (c := ((n + m : ℕ) : ℤ))
        (by push_cast; rfl) w u)
      (KLOS.Ji.mulSec (L₀ := L) (a := (n : ℤ)) (b := (m : ℤ)) (c := ((n + m : ℕ) : ℤ))
        (by push_cast; rfl) w u') τ := by
  obtain ⟨U, hU, g, e, r⟩ := h
  refine ⟨U, hU, g, ?_, r⟩
  rw [KLOS.Ji.CIA.mulSec_eq_mulSections, KLOS.Ji.CIA.mulSec_eq_mulSections]
  have := KLOS.Gen.mulSections_cross_right L w (V := U) (p := 1) (q := g)
    (by rw [one_smul]; exact e)
  rw [one_smul] at this
  exact this

/-- Multiplication of a global section `w` of `L^(e+1)` by a global section `a` of `L^1`, landing in `L^(e+2)`. -/
abbrev mul1 {e : ℕ} (w : Γ(tensorPowModule X L ((e + 1 : ℕ) : ℤ), ⊤))
    (a : Γ(tensorPowModule X L ((1 : ℕ) : ℤ), ⊤)) :
    Γ(tensorPowModule X L ((e + 1 + 1 : ℕ) : ℤ), ⊤) :=
  KLOS.Ji.mulSec (L₀ := L) (a := ((e + 1 : ℕ) : ℤ)) (b := ((1 : ℕ) : ℤ))
    (c := ((e + 1 + 1 : ℕ) : ℤ)) (by push_cast; rfl) w a

theorem mul1_eq_secMul {e : ℕ} (w : Γ(tensorPowModule X L ((e + 1 : ℕ) : ℤ), ⊤))
    (a : Γ(tensorPowModule X L ((1 : ℕ) : ℤ), ⊤)) : mul1 (L := L) w a = secMul L w a :=
  mulSec_eq_secMul L (e + 1) 1 w a

/-- The common factor `w` of Ji's tangent sections: `w = m · a_p`, with `m` a monomial of degree
`e` not vanishing at the generic point, so `w · a_j ∈ Veronese(e+2) ∩ {germ ∈ 𝔪ₓ²}`. -/
theorem exists_mulFactor [IsIntegral X] {N : ℕ} (s : Fin (N + 1) → Γ(L, ⊤)) (hs : GeneratesStalks s)
    {x : X} (e : ℕ) (a1 : Fin (N + 1) → Γ(tensorPowModule X L ((1 : ℕ) : ℤ), ⊤))
    (ha : ∀ j, (show Stacks.Bertini.globalSections k f (tensorPowModule X L ((1 : ℕ) : ℤ)) from a1 j) ∈
      KLOS.Ji.Veronese f s 1)
    (hag : ∀ j, tgerm L 1 x (a1 j) ∈ maxPowSmul (tensorPowModule X L ((1 : ℕ) : ℤ)) x 1)
    (p : Fin (N + 1))
    (hp : genericPoint X ∈ nonvanishingLocus (tensorPowModule X L ((1 : ℕ) : ℤ)) (a1 p)) :
    ∃ w : Γ(tensorPowModule X L ((e + 1 : ℕ) : ℤ), ⊤),
      genericPoint X ∈ nonvanishingLocus (tensorPowModule X L ((e + 1 : ℕ) : ℤ)) w ∧
      ∀ j, (show Stacks.Bertini.globalSections k f (tensorPowModule X L ((e + 1 + 1 : ℕ) : ℤ)) from
          mul1 (L := L) w (a1 j)) ∈ KLOS.Ji.Veronese f s (e + 1 + 1) ∧
        tgerm L (e + 1 + 1) x (mul1 (L := L) w (a1 j)) ∈
          maxPowSmul (tensorPowModule X L ((e + 1 + 1 : ℕ) : ℤ)) x 2 := by
  rcases e with _ | e'
  · refine ⟨a1 p, hp, fun j => ⟨mulSec_mem_veronese L s 0 _ (ha p) _ (ha j), ?_⟩⟩
    show tgerm L (0 + 1 + 1) x _ ∈ maxPowSmul (tensorPowModule X L ((0 + 1 + 1 : ℕ) : ℤ)) x 2
    rw [mul1_eq_secMul]
    exact tgerm_secMul_mem L x (0 + 1) 1 1 1 _ _ (hag p) (hag j)
  · obtain ⟨i', hi'⟩ := exists_mem_nvCover_of_generatesStalks s hs (genericPoint X)
    obtain ⟨m, hm, hym⟩ := KLOS.Ji.exists_monomial_nonvanishing s i' (genericPoint X) hi' (e' + 1)
      (by omega)
    have hmV : (show Stacks.Bertini.globalSections k f (tensorPowModule X L ((e' + 1 : ℕ) : ℤ)) from m) ∈
        KLOS.Ji.Veronese f s (e' + 1) := Submodule.subset_span ⟨m, hm, rfl⟩
    have hpV := mulSec_mem_veronese L s e' _ hmV _ (ha p)
    refine ⟨mul1 (L := L) m (a1 p), nonvanishing_mulSec L (e' + 1) 1 m (a1 p) hym hp,
      fun j => ⟨mulSec_mem_veronese L s (e' + 1) _ hpV _ (ha j), ?_⟩⟩
    show tgerm L (e' + 1 + 1 + 1) x _ ∈
      maxPowSmul (tensorPowModule X L ((e' + 1 + 1 + 1 : ℕ) : ℤ)) x 2
    rw [mul1_eq_secMul]
    refine tgerm_secMul_mem L x (e' + 1 + 1) 1 1 1 _ _ ?_ (hag j)
    rw [mul1_eq_secMul]
    exact tgerm_secMul_mem L x (e' + 1) 1 0 1 m (a1 p) (by rw [maxPowSmul_zero]; trivial) (hag p)

end KLOS.Ji.Tan

end
