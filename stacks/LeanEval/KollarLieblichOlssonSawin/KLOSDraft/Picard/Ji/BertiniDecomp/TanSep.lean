module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.TanSections
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.Main

set_option maxSynthPendingDepth 3

/-!
# Very ample sections vanishing at a closed point separate it from other points (WP5)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample KLOS.Bertini
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Ji.Tan

open Stacks.ProjectiveFromSections Stacks.ProjectiveSpaceChartRatio Stacks.ImmersionEvaluationSurjective in
theorem isImmersion_toPolynomialModel {N : ℕ} {k : Type u} [Field k] {X : Scheme.{u}} {L : X.Modules}
    [IsInvertibleModule X L] (s : Fin (N + 1) → Γ(L, ⊤)) (hs : GeneratesStalks s)
    (f : X ⟶ Spec (.of k)) [IsImmersion (toProjectiveSpaceOver s hs f)] :
    IsImmersion (toPolynomialModel s hs f) := by
  have h1 := AlgebraicGeometry.isImmersion_toProjectiveSpaceOfModule_iff
    (Pi.basisFun k (Fin (N + 1))) s hs f
  haveI := h1.2 inferInstance
  rw [← toProjectiveSpaceOfModule_comp_eq_toPolynomialModel s hs f (Pi.basisFun k (Fin (N + 1)))]
  infer_instance

section Core

open Stacks.ProjectiveFromSections Stacks.ProjectiveSpaceChartRatio
  Stacks.ImmersionEvaluationSurjective Stacks.AlgebraicGeometry.ProjPolyChart
  IsLocalRing

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Two points of `X_{sᵢ}` whose ratios `s_j/sᵢ` have the same values `c_j ∈ k` modulo the maximal
ideals have the same image in `ℙᴺ_k` (the image is the point `[c]` of the chart). -/
theorem toPolynomialModel_eq_of_ratio {k : Type u} [Field k] {X : Scheme.{u}} {L : X.Modules}
    [IsInvertibleModule X L] {N : ℕ} (s : Fin (N + 1) → Γ(L, ⊤)) (hs : GeneratesStalks s)
    (f : X ⟶ Spec (.of k)) {i : Fin (N + 1)}
    (c : {j : Fin (N + 1) // j ≠ i} → k) {x y : X} (hx : x ∈ nvCover s i) (hy : y ∈ nvCover s i)
    (hcx : ∀ j, (X.presheaf.germ (nvCover s i) x hx).hom (ratio s i j.1)
        - baseGerm f x (c j) ∈ maximalIdeal (X.presheaf.stalk x))
    (hcy : ∀ j, (X.presheaf.germ (nvCover s i) y hy).hom (ratio s i j.1)
        - baseGerm f y (c j) ∈ maximalIdeal (X.presheaf.stalk y)) :
    toPolynomialModel s hs f x = toPolynomialModel s hs f y := by
  have e : nvCover s i ≤ toPolynomialModel s hs f ⁻¹ᵁ
      AlgebraicGeometry.Proj.basicOpen (polyGrading k N) (MvPolynomial.X i) :=
    nvCover_le_preimage_basicOpen_toPolynomialModel s hs f i
  have hWaff : IsAffineOpen
      (AlgebraicGeometry.Proj.basicOpen (polyGrading k N) (MvPolynomial.X i)) :=
    AlgebraicGeometry.Proj.isAffineOpen_basicOpen _ _ (X_mem_one k N i) Nat.one_pos
  let cs : MvPolynomial {j : Fin (N + 1) // j ≠ i} k →+*
      Γ(AlgebraicGeometry.Proj (polyGrading k N),
        AlgebraicGeometry.Proj.basicOpen (polyGrading k N) (MvPolynomial.X i)) :=
    (AlgebraicGeometry.Proj.awayToSection (polyGrading k N) (MvPolynomial.X i)).hom.comp
      (chartHom k N i)
  have hiso : IsIso (AlgebraicGeometry.Proj.awayToSection (polyGrading k N)
      (MvPolynomial.X i)) :=
    (AlgebraicGeometry.Proj.basicOpenIsoAway (polyGrading k N) (MvPolynomial.X i)
      (X_mem_one k N i) Nat.one_pos).isIso_hom
  have hcs : Function.Surjective cs :=
    (CategoryTheory.ConcreteCategory.bijective_of_isIso
      (AlgebraicGeometry.Proj.awayToSection (polyGrading k N) (MvPolynomial.X i))).2.comp
      (chartHom_surjective k N i)
  let gen : {j : Fin (N + 1) // j ≠ i} → MvPolynomial {j : Fin (N + 1) // j ≠ i} k :=
    fun j => MvPolynomial.X j - MvPolynomial.C (c j)
  have hgen : ∀ j, gen j = MvPolynomial.X j - MvPolynomial.C (c j) := fun _ => rfl
  have key : ∀ (z : X) (hz : z ∈ nvCover s i),
      (∀ j, (X.presheaf.germ (nvCover s i) z hz).hom (ratio s i j.1)
        - baseGerm f z (c j) ∈ maximalIdeal (X.presheaf.stalk z)) →
      (hWaff.primeIdealOf ⟨toPolynomialModel s hs f z, e hz⟩).asIdeal =
        Ideal.span (cs '' Set.range gen) := by
    intro z hz hc
    have hkey : ∀ j, (X.presheaf.germ (nvCover s i) z hz).hom
        ((toPolynomialModel s hs f).appLE _ (nvCover s i) e (cs (gen j))) =
        (X.presheaf.germ (nvCover s i) z hz).hom (ratio s i j.1) - baseGerm f z (c j) := by
      intro j
      have h1 : (toPolynomialModel s hs f).appLE _ (nvCover s i) e (cs (gen j)) =
          chartPullback s hs f i (gen j) := rfl
      rw [h1, chartPullback_eq s hs f i, hgen j, map_sub, MvPolynomial.eval₂Hom_X',
        MvPolynomial.eval₂Hom_C, map_sub, germ_chartBaseHom s f i hz (c j)]
    have hmem : ∀ j, cs (gen j) ∈ (hWaff.primeIdealOf ⟨_, e hz⟩).asIdeal := by
      intro j
      rw [← AlgebraicGeometry.IsAffineOpen.germ_mem_maximalIdeal_iff hWaff _ (e hz),
        ← IsLocalRing.maximalIdeal_comap ((toPolynomialModel s hs f).stalkMap z).hom,
        Ideal.mem_comap, ← germ_appLE (toPolynomialModel s hs f) e z hz (e hz), hkey j]
      exact hc j
    have hJ : (Ideal.span (Set.range gen)).IsMaximal := MvPolynomial.isMaximal_span_X_sub_C c
    have hle : Ideal.span (Set.range gen) ≤
        (hWaff.primeIdealOf ⟨_, e hz⟩).asIdeal.comap cs := by
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact hmem j
    have hne : (hWaff.primeIdealOf ⟨_, e hz⟩).asIdeal.comap cs ≠ ⊤ := by
      intro h
      refine (hWaff.primeIdealOf ⟨_, e hz⟩).isPrime.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
      simpa using (Ideal.eq_top_iff_one _).1 h
    rw [← Ideal.map_span, hJ.eq_of_le hne hle, Ideal.map_comap_of_surjective cs hcs]
  have hpx := key x hx hcx
  have hpy := key y hy hcy
  have hpeq : hWaff.primeIdealOf ⟨toPolynomialModel s hs f x, e hx⟩ =
      hWaff.primeIdealOf ⟨toPolynomialModel s hs f y, e hy⟩ :=
    PrimeSpectrum.ext (hpx.trans hpy.symm)
  have h1 := hWaff.fromSpec_primeIdealOf ⟨toPolynomialModel s hs f x, e hx⟩
  have h2 := hWaff.fromSpec_primeIdealOf ⟨toPolynomialModel s hs f y, e hy⟩
  rw [hpeq] at h1
  exact h1.symm.trans h2

end Core

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  {L : X.Modules} [IsInvertibleModule X L]

open Stacks.ProjectiveFromSections Stacks.ProjectiveSpaceChartRatio
  Stacks.ImmersionEvaluationSurjective

/-- A global section as an element of the `k`-module of global sections. -/
def ofSec (f : X ⟶ Spec (.of k)) (L : X.Modules) (t : Γ(L, ⊤)) :
    Stacks.Bertini.globalSections k f L := t

theorem germ_smul_ofSec (f : X ⟶ Spec (.of k)) (z : X) (c : k) (t : Γ(L, ⊤)) :
    (L.presheaf.Γgerm z).hom ((c • ofSec f L t : Stacks.Bertini.globalSections k f L) : Γ(L, ⊤)) =
      baseGerm f z c • (L.presheaf.Γgerm z).hom t :=
  Stacks.ModuleStalk.Γgerm_smul L z _ _

theorem maxPowSmul_one_eq (z : X) :
    maxPowSmul L z 1 = Stacks.ModuleStalk.maximalSmul L z := by
  rw [maxPowSmul, pow_one]; rfl

theorem zeroLocus_iff_germ_mem (z : X) (a : Γ(L, ⊤)) :
    z ∈ KLOS.Bertini.zeroLocus L a ↔ (L.presheaf.Γgerm z).hom a ∈ maxPowSmul L z 1 := by
  have := AlgebraicGeometry.mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme L a z
  have h2 := Stacks.Ample.mem_nonvanishingLocus_iff L a z
  have h3 : z ∈ KLOS.Bertini.zeroLocus L a ↔ z ∉ Stacks.Ample.nonvanishingLocus L a := by
    simp only [KLOS.Bertini.zeroLocus, this, not_not]
    rfl
  rw [h3, h2, not_not]
  rw [maxPowSmul_one_eq]

theorem germ_notMem_of_mem_nvCover {N : ℕ} (s : Fin (N + 1) → Γ(L, ⊤)) {i : Fin (N + 1)} {z : X}
    (hz : z ∈ nvCover s i) : (L.presheaf.Γgerm z).hom (s i) ∉ maxPowSmul L z 1 := by
  have := (Stacks.Ample.mem_nonvanishingLocus_iff L (s i) z).1 hz
  rwa [maxPowSmul_one_eq]

theorem mem_maximalIdeal_of_smul_mem {N : ℕ} (s : Fin (N + 1) → Γ(L, ⊤)) {i : Fin (N + 1)}
    {z : X} (hz : z ∈ nvCover s i) (r : X.presheaf.stalk z)
    (hr : r • (L.presheaf.Γgerm z).hom (s i) ∈ maxPowSmul L z 1) :
    r ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk z) := by
  by_contra hr'
  have hu : IsUnit r := by simpa using hr'
  obtain ⟨u, rfl⟩ := hu
  apply germ_notMem_of_mem_nvCover s hz
  have := Submodule.smul_mem _ (↑u⁻¹ : X.presheaf.stalk z) hr
  rwa [smul_smul, Units.inv_mul, one_smul] at this

/-- **WP5.**  `k` algebraically closed, `X` locally of finite type over `k`, `L` very ample,
`x` a closed point and `y ≠ x` any point.  Then some section `a` of `L` whose germ at `x` lies in
`𝔪ₓ Lₓ` does not vanish at `y`.
Proof idea: write the closed immersion `φ : X → ℙᴺ` by `s_0..s_N`.  If `s_i(y) = 0` for an
`i` with `s_i(x) ≠ 0`, take `a = s_j - c_j s_i` where `s_j(y) ≠ 0` and `c_j ∈ k` with
`s_j - c_j s_i ∈ 𝔪ₓ Lₓ` (closed points are `k`-rational: `exists_sub_baseGerm_mem_maximalIdeal`).
Otherwise `x, y ∈ X_{s_i} = Spec A`, `A` generated by the ratios `r_j = s_j/s_i`; the ideal
`(r_j - c_j)` is the maximal ideal of `x`; if all `r_j - c_j` vanished at `y`, then `y ∈ V(m_x) = {x}`. -/
theorem exists_jetOne_sections [IsAlgClosed k] [LocallyOfFiniteType f] {N : ℕ}
    (s : Fin (N + 1) → Γ(L, ⊤)) (hs : GeneratesStalks s)
    (him : IsClosedImmersion (toProjectiveSpaceOver s hs f))
    {x : X} (hx : IsClosed ({x} : Set X)) {y : X} (hy : y ≠ x) :
    ∃ (i j : Fin (N + 1)) (c : k), x ∈ nvCover s i ∧
      (ofSec f L (s j) - c • ofSec f L (s i) : Stacks.Bertini.globalSections k f L) ∈ jetSub f L x 1 ∧
      y ∉ KLOS.Bertini.zeroLocus L
        ((ofSec f L (s j) - c • ofSec f L (s i) : Stacks.Bertini.globalSections k f L) : Γ(L, ⊤)) := by
  classical
  haveI : IsImmersion (toProjectiveSpaceOver s hs f) := inferInstance
  haveI := isImmersion_toPolynomialModel s hs f
  have hinj := Scheme.Hom.injective (toPolynomialModel s hs f)
  obtain ⟨i, hi⟩ := exists_mem_nvCover_of_generatesStalks s hs x
  have hrat : ∀ j, ∃ c : k, (X.presheaf.germ (nvCover s i) x hi).hom (ratio s i j)
      - baseGerm f x c ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) :=
    fun j => exists_sub_baseGerm_mem_maximalIdeal f hx _
  choose c hc using hrat
  let a : Fin (N + 1) → Stacks.Bertini.globalSections k f L :=
    fun j => ofSec f L (s j) - c j • ofSec f L (s i)
  have hgerm : ∀ (z : X) (j : Fin (N + 1)), (L.presheaf.Γgerm z).hom (a j : Γ(L, ⊤)) =
      (L.presheaf.Γgerm z).hom (s j) - baseGerm f z (c j) • (L.presheaf.Γgerm z).hom (s i) := by
    intro z j
    have h1 : (L.presheaf.Γgerm z).hom (a j : Γ(L, ⊤)) =
        (L.presheaf.Γgerm z).hom (s j) -
          (L.presheaf.Γgerm z).hom ((c j • ofSec f L (s i) :
            Stacks.Bertini.globalSections k f L) : Γ(L, ⊤)) := map_sub _ _ _
    rw [h1, germ_smul_ofSec]
  have hgermN : ∀ (z : X) (hz : z ∈ nvCover s i) (j : Fin (N + 1)),
      (L.presheaf.Γgerm z).hom (a j : Γ(L, ⊤)) =
      ((X.presheaf.germ (nvCover s i) z hz).hom (ratio s i j) - baseGerm f z (c j)) •
        (L.presheaf.Γgerm z).hom (s i) := by
    intro z hz j
    rw [hgerm, sub_smul, germ_ratio_smul_Γgerm]
  have ha : ∀ j, a j ∈ jetSub f L x 1 := by
    intro j
    show (L.presheaf.Γgerm x).hom (a j : Γ(L, ⊤)) ∈ maxPowSmul L x 1
    rw [hgermN x hi j, maxPowSmul]
    exact Submodule.smul_mem_smul (by simpa using hc j) Submodule.mem_top
  by_contra hcon
  push Not at hcon
  have hz : ∀ j, y ∈ KLOS.Bertini.zeroLocus L (a j : Γ(L, ⊤)) := fun j => hcon i j (c j) hi (ha j)
  by_cases hyi : y ∈ nvCover s i
  · apply hy
    refine hinj (toPolynomialModel_eq_of_ratio s hs f (fun j => c j.1) hyi hi ?_ (fun j => hc j.1))
    intro j
    have := (zeroLocus_iff_germ_mem y _).1 (hz j.1)
    rw [hgermN y hyi] at this
    exact mem_maximalIdeal_of_smul_mem s hyi _ this
  · obtain ⟨j, hj⟩ := exists_mem_nvCover_of_generatesStalks s hs y
    have h1 := (zeroLocus_iff_germ_mem y _).1 (hz j)
    have h2 : (L.presheaf.Γgerm y).hom (s i) ∈ maxPowSmul L y 1 := by
      by_contra hn
      exact hyi ((Stacks.Ample.mem_nonvanishingLocus_iff L (s i) y).2 (by rwa [maxPowSmul_one_eq] at hn))
    have h3 : baseGerm f y (c j) • (L.presheaf.Γgerm y).hom (s i) ∈ maxPowSmul L y 1 :=
      Submodule.smul_mem _ _ h2
    rw [hgerm] at h1
    exact germ_notMem_of_mem_nvCover s hj (by simpa using Submodule.add_mem _ h1 h3)

theorem exists_jetOne_not_mem_zeroLocus [IsAlgClosed k] [LocallyOfFiniteType f]
    (h : IsVeryAmpleModule f L) {x : X} (hx : IsClosed ({x} : Set X)) {y : X} (hy : y ≠ x) :
    ∃ a ∈ jetSub f L x 1, y ∉ KLOS.Bertini.zeroLocus L (a : Γ(L, ⊤)) := by
  obtain ⟨N, s, hs, him⟩ := h
  obtain ⟨i, j, c, -, h1, h2⟩ := exists_jetOne_sections s hs him hx hy
  exact ⟨_, h1, h2⟩

end KLOS.Ji.Tan

end
