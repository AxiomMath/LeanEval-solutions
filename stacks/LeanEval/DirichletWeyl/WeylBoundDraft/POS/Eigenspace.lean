module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Operator
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.EquivDelta
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.EquivReflection
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.EquivHecke
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalCubicSpectralBasis
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalPoincareBessel
public import LeanEval.DirichletWeyl.WeylBoundDraft.SmoothInfinityCoefficient
public import LeanEval.DirichletWeyl.WeylBoundDraft.PlaneHyperbolicAE
public import LeanEval.DirichletWeyl.WeylBoundDraft.ClassicalTwistCuspidal
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.TwistGradDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.TwistHecke

set_option maxSynthPendingDepth 3

/-!
# POS: the joint eigenspace `V`, the first-coefficient functional `ℓ`, and the twist

* `jointEigenspace lam par μ`: cuspidal level-`q²` trivial-character functions that are eigen for Δ (`lam`),
  the reflection (`par`) and `T_p` for all primes `p ∤ 2q` (eigenvalue `μ p`).
* `Mop_mem_V`: `Mop b` maps regular elements of `V` into `V` (from the three `Mop_*_eigen` equivariances and `Mop_mem_cusp`).
* `ell y`: first Fourier coefficient at height `y`, a linear functional.
* `twistVec B k`: the Gauss twist `u ⊗ χ` of the basis vector, an element of `V` (no depletion at 2 is needed:
  `T_p` is only used for `p ∤ 2q`, and orthogonality for odd `q` uses the Atkin–Lehner-type vanishing
  `POS.Two.AtkinLehner`, see `BLUEPRINT-POS-2.md`).
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup
open TernaryThetaPrincipalDomain EffectiveNebentypus AutomorphicLaplacian CompactQuotientL2
open scoped InnerProductSpace

variable {q : ℕ} [NeZero q]

/-- The joint eigenspace `V` (cuspidal, level q², trivial character) of Δ (eigenvalue `lam`),
reflection (`par`) and `T_p`, `p ∤ 2q` (eigenvalue `μ p`).  Finite-dimensional by `Basis.bounded`
(compact resolvent) — not needed by the abstract theorem. -/
def jointEigenspace (lam par : ℝ) (μ : ℕ → ℝ) : Submodule ℂ (DomainL2 (q*q)) where
  carrier := {f | f ∈ CuspidalZeroModeClosed.closedSubmodule (1 : DirichletCharacter ℂ (q*q)) ∧
    (∃ hd : f ∈ Domain (character (1 : DirichletCharacter ℂ (q*q)))
        (norm_character (1 : DirichletCharacter ℂ (q*q))),
      (laplacian (character (1 : DirichletCharacter ℂ (q*q)))
        (norm_character (1 : DirichletCharacter ℂ (q*q))) ⟨f, hd⟩ : DomainL2 (q*q)) = (lam:ℂ) • f) ∧
    OriginalReflection.operator (1 : DirichletCharacter ℂ (q*q)) f = (par:ℂ) • f ∧
    ∀ p : ℕ, ∀ hp : p.Prime, ∀ hpq : p.Coprime (q*q), p ≠ 2 →
      (haveI : Fact p.Prime := ⟨hp⟩
       PrimeHeckeL2.operator p hpq (1 : DirichletCharacter ℂ (q*q)) f = (μ p:ℂ) • f)}
  add_mem' := by
    rintro f g ⟨hf1, ⟨hdf, hf2⟩, hf3, hf4⟩ ⟨hg1, ⟨hdg, hg2⟩, hg3, hg4⟩
    refine ⟨add_mem hf1 hg1, ⟨add_mem hdf hdg, ?_⟩, ?_, ?_⟩
    · have := (laplacian (character (1 : DirichletCharacter ℂ (q*q)))
        (norm_character (1 : DirichletCharacter ℂ (q*q)))).map_add ⟨f, hdf⟩ ⟨g, hdg⟩
      have e : (⟨f + g, add_mem hdf hdg⟩ : Domain (character (1 : DirichletCharacter ℂ (q*q)))
          (norm_character (1 : DirichletCharacter ℂ (q*q)))) = ⟨f, hdf⟩ + ⟨g, hdg⟩ := rfl
      rw [e, this, hf2, hg2, smul_add]
    · rw [map_add, hf3, hg3, smul_add]
    · intro p hp hpq h2
      rw [map_add, hf4 p hp hpq h2, hg4 p hp hpq h2, smul_add]
  zero_mem' := by
    refine ⟨zero_mem _, ⟨zero_mem _, ?_⟩, ?_, ?_⟩
    · have e : (⟨0, zero_mem _⟩ : Domain (character (1 : DirichletCharacter ℂ (q*q)))
          (norm_character (1 : DirichletCharacter ℂ (q*q)))) = 0 := rfl
      rw [e, LinearPMap.map_zero, smul_zero]
    · simp
    · intro p hp hpq h2; simp
  smul_mem' := by
    rintro c f ⟨hf1, ⟨hdf, hf2⟩, hf3, hf4⟩
    refine ⟨Submodule.smul_mem _ c hf1, ⟨Submodule.smul_mem _ c hdf, ?_⟩, ?_, ?_⟩
    · have := (laplacian (character (1 : DirichletCharacter ℂ (q*q)))
        (norm_character (1 : DirichletCharacter ℂ (q*q)))).map_smul c ⟨f, hdf⟩
      have e : (⟨c • f, Submodule.smul_mem _ c hdf⟩ : Domain (character (1 : DirichletCharacter ℂ (q*q)))
          (norm_character (1 : DirichletCharacter ℂ (q*q)))) = c • ⟨f, hdf⟩ := rfl
      rw [e, this, hf2, smul_comm]
    · rw [map_smul, hf3, smul_comm]
    · intro p hp hpq h2
      rw [map_smul, hf4 p hp hpq h2, smul_comm]

theorem mem_jointEigenspace_iff (lam par : ℝ) (μ : ℕ → ℝ) (f : DomainL2 (q*q)) :
    f ∈ jointEigenspace (q := q) lam par μ ↔
      (f ∈ CuspidalZeroModeClosed.closedSubmodule (1 : DirichletCharacter ℂ (q*q)) ∧
    (∃ hd : f ∈ Domain (character (1 : DirichletCharacter ℂ (q*q)))
        (norm_character (1 : DirichletCharacter ℂ (q*q))),
      (laplacian (character (1 : DirichletCharacter ℂ (q*q)))
        (norm_character (1 : DirichletCharacter ℂ (q*q))) ⟨f, hd⟩ : DomainL2 (q*q)) = (lam:ℂ) • f) ∧
    OriginalReflection.operator (1 : DirichletCharacter ℂ (q*q)) f = (par:ℂ) • f ∧
    ∀ p : ℕ, ∀ hp : p.Prime, ∀ hpq : p.Coprime (q*q), p ≠ 2 →
      (haveI : Fact p.Prime := ⟨hp⟩
       PrimeHeckeL2.operator p hpq (1 : DirichletCharacter ℂ (q*q)) f = (μ p:ℂ) • f)) := Iff.rfl

/-- A regular representative of an element of the joint eigenspace `V` (with `lam ≠ 0`) is a `Δ`-eigenfunction
a.e. on the principal domain (this is the hypothesis needed for the constant-term argument). -/
theorem deltaEigenAE_of_mem_V {lam par : ℝ} (hlam : lam ≠ 0) {μ : ℕ → ℝ} {v : DomainL2 (q*q)} {F : ℍ → ℂ}
    (hv : v ∈ jointEigenspace (q := q) lam par μ) (hF : IsRegTest q F)
    (hrep : CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) v
      =ᵐ[volume.restrict (domain (q*q))] F) : DeltaEigenAE q F := by
  obtain ⟨-, ⟨hd, hv2⟩, -, -⟩ := hv
  exact ⟨(lam : ℂ), by exact_mod_cast hlam, Delta_ae_of_eigen (lam : ℂ) hF hrep hd hv2⟩

/-- `Mop` maps a regular element of `V` into `V` (POS refactor: only on the regular class, pointwise):
combine `Mop_laplacian_eigen`, `Mop_reflection_eigen`, `Mop_hecke_eigen`, `Mop_mem_cusp`. -/
theorem Mop_mem_V (b : Bool) (lam par : ℝ) (hlam : lam ≠ 0) (μ : ℕ → ℝ) {v : DomainL2 (q*q)} {F : ℍ → ℂ}
    (hv : v ∈ jointEigenspace (q := q) lam par μ) (hF : IsRegTest q F)
    (hrep : CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) v
      =ᵐ[volume.restrict (domain (q*q))] F) :
    Mop b v ∈ jointEigenspace (q := q) lam par μ := by
  obtain ⟨hv1, ⟨hd, hv2⟩, hv3, hv4⟩ := hv
  have hlamC : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam
  have hev : DeltaEigenAE q F := ⟨(lam : ℂ), hlamC, Delta_ae_of_eigen (lam : ℂ) hF hrep hd hv2⟩
  obtain ⟨hd', hl⟩ := Mop_laplacian_eigen b (lam : ℂ) hlamC hv1 hF hrep hd hv2
  refine ⟨Mop_mem_cusp b (lam : ℂ) hlamC hv1 hF hrep hd hv2, ⟨hd', hl⟩, ?_, ?_⟩
  · exact Mop_reflection_eigen b (par : ℂ) hv1 hF hev hrep hv3
  · intro p hp hpq h2
    haveI : Fact p.Prime := ⟨hp⟩
    exact Mop_hecke_eigen b p hpq h2 (μ p : ℂ) hv1 hF hev hrep (hv4 p hp hpq h2)

/-- The reflection eigenvalue of the twist `u ⊗ χ`: `parity(u) · χ(-1)` (real since `χ(-1) = ±1`). -/
def twistPar {χ : DirichletCharacter ℂ q} (B : OriginalCubicSpectralBasis.Basis χ) (k : B.ι) : ℝ :=
  B.parity k * (χ (-1)).re

/-- The functions of `DomainL2 (q*q)` having a *continuous* representative (a.e. equal to a continuous function). -/
def contRep : Submodule ℂ (DomainL2 (q*q)) where
  carrier := {f | ∃ F : ℍ → ℂ, Continuous F ∧
    CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) f =ᵐ[volume] F}
  add_mem' := by
    rintro f g ⟨F, hF, hf⟩ ⟨G, hG, hg⟩
    refine ⟨F + G, hF.add hG, ?_⟩
    exact (CuspidalZeroMode.representative_add _ f g).trans (hf.add hg)
  zero_mem' := ⟨0, continuous_const, CuspidalZeroMode.representative_zero _⟩
  smul_mem' := by
    rintro c f ⟨F, hF, hf⟩
    refine ⟨c • F, hF.const_smul c, ?_⟩
    exact (CuspidalZeroMode.representative_smul _ c f).trans (hf.const_smul c)

/-- A continuous function a.e. equal to another continuous function on `ℍ` is equal to it. -/
theorem continuous_ae_eq {F G : ℍ → ℂ} (hF : Continuous F) (hG : Continuous G)
    (h : F =ᵐ[volume] G) : F = G := by
  exact PlaneHyperbolicAE.eq_of_ae h hF hG

/-- The (unique) continuous representative of an element of `contRep`. -/
def contRepFun (f : contRep (q := q)) : ℍ → ℂ := f.2.choose

theorem contRepFun_continuous (f : contRep (q := q)) : Continuous (contRepFun f) := f.2.choose_spec.1

theorem contRepFun_spec (f : contRep (q := q)) :
    CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) f.1 =ᵐ[volume] contRepFun f :=
  f.2.choose_spec.2

theorem contRepFun_eq (f : contRep (q := q)) {F : ℍ → ℂ} (hF : Continuous F)
    (h : CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) f.1 =ᵐ[volume] F) :
    contRepFun f = F :=
  continuous_ae_eq (contRepFun_continuous f) hF ((contRepFun_spec f).symm.trans h)

private theorem coefficient_add {F G : ℍ → ℂ} (hF : Continuous F) (hG : Continuous G) {y : ℝ}
    (hy : 0 < y) :
    SmoothInfinityCoefficient.coefficient (F + G) 1 y =
      SmoothInfinityCoefficient.coefficient F 1 y + SmoothInfinityCoefficient.coefficient G 1 y := by
  have hc : ∀ H : ℍ → ℂ, Continuous H →
      IntegrableOn (fun x : ℝ => CuspFourierPhase.phase (-1) x *
        H (UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ))) (Set.Ico (0:ℝ) 1) := by
    intro H hH
    have : Continuous (fun x : ℝ => CuspFourierPhase.phase (-1) x *
        H (UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ))) := by
      refine ((CuspFourierPhase.smooth (-1)).continuous).mul ?_
      have : (fun x : ℝ => H (UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ))) =
          fun x : ℝ => H ⟨(⟨x, y⟩ : ℂ), hy⟩ := by
        funext x; congr 1; exact UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy
      rw [this]
      refine hH.comp (Continuous.upperHalfPlaneMk ?_ _)
      exact Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)
    exact this.continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  simp only [SmoothInfinityCoefficient.coefficient, UnitIntervalFourier.coeff, Pi.add_apply, mul_add]
  exact integral_add (hc F hF) (hc G hG)

private theorem coefficient_smul (c : ℂ) (F : ℍ → ℂ) (y : ℝ) :
    SmoothInfinityCoefficient.coefficient (c • F) 1 y = c * SmoothInfinityCoefficient.coefficient F 1 y := by
  simp only [SmoothInfinityCoefficient.coefficient, UnitIntervalFourier.coeff, Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  congr 1; funext x; ring

/-- The first Fourier coefficient at height `y` of the continuous representative, as a linear map on `contRep`. -/
def ellCont (y : ℝ) : contRep (q := q) →ₗ[ℂ] ℂ where
  toFun f := if 0 < y then SmoothInfinityCoefficient.coefficient (contRepFun f) 1 y else 0
  map_add' f g := by
    split_ifs with hy
    · have : contRepFun (f + g) = contRepFun f + contRepFun g :=
        contRepFun_eq (f + g) ((contRepFun_continuous f).add (contRepFun_continuous g))
          ((CuspidalZeroMode.representative_add _ f.1 g.1).trans
            ((contRepFun_spec f).add (contRepFun_spec g)))
      rw [this, coefficient_add (contRepFun_continuous f) (contRepFun_continuous g) hy]
    · simp
  map_smul' c f := by
    split_ifs with hy
    · have : contRepFun (c • f) = c • contRepFun f :=
        contRepFun_eq (c • f) ((contRepFun_continuous f).const_smul c)
          ((CuspidalZeroMode.representative_smul _ c f.1).trans ((contRepFun_spec f).const_smul c))
      simp only [RingHom.id_apply, smul_eq_mul]
      rw [this, coefficient_smul]
    · simp

/-- Linear first-Fourier-coefficient functional on `DomainL2 (q*q)` at height `y`: for `f` with a continuous
representative `F` it is `SmoothInfinityCoefficient.coefficient F 1 y`; extended (by choice) to all of `DomainL2`. -/
def ell (y : ℝ) : DomainL2 (q*q) →ₗ[ℂ] ℂ :=
  (LinearMap.exists_extend (ellCont (q := q) y)).choose

theorem ell_apply (y : ℝ) (f : contRep (q := q)) : ell y f.1 = ellCont y f := by
  have := (LinearMap.exists_extend (ellCont (q := q) y)).choose_spec
  exact congrArg (fun g => g f) this

/-- `ell` computes the first Fourier coefficient of any continuous representative. -/
theorem ell_eq_coefficient (y : ℝ) (hy : 0 < y) (f : DomainL2 (q*q)) {F : ℍ → ℂ} (hF : Continuous F)
    (h : CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) f =ᵐ[volume] F) :
    ell y f = SmoothInfinityCoefficient.coefficient F 1 y := by
  have hm : f ∈ contRep (q := q) := ⟨F, hF, h⟩
  have := ell_apply y ⟨f, hm⟩
  simp only at this
  rw [this]
  simp only [ellCont, LinearMap.coe_mk, AddHom.coe_mk, if_pos hy]
  rw [contRepFun_eq ⟨f, hm⟩ hF h]

/-- Smooth members of `V` have a continuous representative; `ell` is then their first Fourier coefficient.
(Restated from the skeleton: the original form with the `CuspidalZeroMode.representative` chosen pointwise is not
provable, `representative` being an arbitrary representative of an a.e.-class.)  TODO: regularity of `V`. -/
theorem ell_spec (y : ℝ) (hy : 0 < y) (lam par : ℝ) (μ : ℕ → ℝ) (v : DomainL2 (q*q))
    (hv : v ∈ jointEigenspace (q := q) lam par μ) {F : ℍ → ℂ} (hF : Continuous F)
    (h : CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) v =ᵐ[volume] F) :
    ell y v = SmoothInfinityCoefficient.coefficient F 1 y :=
  ell_eq_coefficient y hy v hF h

/-- `twistL2` represents the Gauss twist a.e. on all of `ℍ`. -/
theorem twistL2_represents_volume (χ : DirichletCharacter ℂ q)
    (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
    (he : laplacian (character χ) (norm_character χ) u = (lam:ℂ) • u.val)
    (hc : u.val ∈ CuspidalZeroModeClosed.closedSubmodule χ) :
    CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) (twistL2 χ u lam he)
      =ᵐ[volume] OriginalGaussTwist.function χ u lam he := by
  have h : twistL2 χ u lam he = (ClassicalTwistL2.actual χ u lam he hc).toLp
      (OriginalGaussTwist.function χ u lam he) := by
    unfold twistL2; rw [dif_pos hc]
  rw [h]
  exact (EquivariantDomainL2.ae_domain_iff (character (1 : DirichletCharacter ℂ (q*q)))
    (CuspidalZeroMode.representative_automorphic _ _)
    (ClassicalTwistCuspidal.automorphic χ u lam he hc)).mp
    ((CuspidalZeroMode.representative_ae_domain _ _).trans
      (ClassicalTwistL2.actual χ u lam he hc).coeFn_toLp)

/-! ### Analytic facts about the Gauss twist `twistL2` (sorried; one task each) -/

/-- The Gauss twist `twistL2` of a cuspidal Δ-eigenvector lies in the domain of Δ (level `q²`, trivial
character) and has the same eigenvalue. -/
theorem twistL2_laplacian (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
    (he : laplacian (character χ) (norm_character χ) u = (lam:ℂ) • u.val)
    (hc : u.val ∈ CuspidalZeroModeClosed.closedSubmodule χ) :
    ∃ hd : twistL2 χ u lam he ∈ Domain (character (1 : DirichletCharacter ℂ (q*q)))
        (norm_character (1 : DirichletCharacter ℂ (q*q))),
      (laplacian (character (1 : DirichletCharacter ℂ (q*q)))
        (norm_character (1 : DirichletCharacter ℂ (q*q))) ⟨twistL2 χ u lam he, hd⟩ : DomainL2 (q*q)) =
        (lam:ℂ) • twistL2 χ u lam he := by
  have hmem := mem_domain_of_smooth_eigen (twistL2 χ u lam he) (OriginalGaussTwist.function χ u lam he) lam
    (twistL2_represents_volume χ u lam he hc) (OriginalGaussTwist.smooth χ u lam he)
    (fun γ z => by
      obtain ⟨γ', rfl⟩ := HyperbolicQuotient.gamma0Projection_surjective (q*q) γ
      rw [HyperbolicQuotient.gamma0Projection_smul]
      exact ClassicalTwistCuspidal.level χ u lam he hc γ' z)
    (OriginalClassicalGaussTwist.eigen χ u lam he)
    (ActualClassicalThetaLift.all_cusp_decay χ u lam he hc)
    (twist_hypGradNorm_decay χ u lam he hc)
  exact hmem

/-- Reflection eigenvalue of the Gauss twist: `c · χ(-1)` if `u` has reflection eigenvalue `c` (`c = ±1`). -/
theorem twistL2_reflection (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
    (he : laplacian (character χ) (norm_character χ) u = (lam:ℂ) • u.val)
    (hc : u.val ∈ CuspidalZeroModeClosed.closedSubmodule χ) (c : ℝ)
    (hR : OriginalReflection.operator χ u.val = (c:ℂ) • u.val) :
    OriginalReflection.operator (1 : DirichletCharacter ℂ (q*q)) (twistL2 χ u lam he) =
      ((c * (χ (-1)).re : ℝ) : ℂ) • twistL2 χ u lam he := by
  set F := twistL2 χ u lam he with hF
  have h1 : χ (-1) = ((χ (-1)).re : ℂ) := by
    have hsq : χ (-1) * χ (-1) = 1 := by rw [← map_mul]; simp
    rcases mul_self_eq_one_iff.mp hsq with h | h <;> rw [h] <;> simp
  have ha : ((c * (χ (-1)).re : ℝ) : ℂ) = χ (-1) * (c : ℂ) := by
    rw [Complex.ofReal_mul, ← h1, mul_comm]
  rw [ha]
  have hrep := twistL2_represents_volume χ u lam he hc
  have hq := (measurePreserving_smul UpperHalfPlane.J (volume : Measure ℍ)).quasiMeasurePreserving.ae_eq_comp hrep
  have hpar := OriginalGaussTwistSymmetry.parity χ u lam he hc (c : ℂ) hR
  have hsm := CuspidalZeroMode.representative_smul (1 : DirichletCharacter ℂ (q*q)) (χ (-1) * (c : ℂ)) F
  have hopr := OriginalReflection.operator_representative (1 : DirichletCharacter ℂ (q*q)) F
  have key : CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q))
      (OriginalReflection.operator (1 : DirichletCharacter ℂ (q*q)) F) =ᵐ[volume]
      CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) ((χ (-1) * (c : ℂ)) • F) := by
    filter_upwards [hopr, hq, hsm, hrep] with z h2 h3 h4 h5
    rw [h2, h4]
    simp only [Function.comp_def] at h3
    rw [h3, hpar z, Pi.smul_apply, smul_eq_mul, h5]
  have key' := (EquivariantDomainL2.ae_domain_iff (character (1 : DirichletCharacter ℂ (q*q)))
    (CuspidalZeroMode.representative_automorphic _ _)
    (CuspidalZeroMode.representative_automorphic _ _)).mpr key
  apply Lp.ext
  exact (CuspidalZeroMode.representative_ae_domain _ _).symm.trans
    (key'.trans (CuspidalZeroMode.representative_ae_domain _ _))

/-- Hecke eigenvalue of the Gauss twist at `p ∤ q`: `ρ_F(n) = χ(n) ρ_u(n)` and `χ(p) T_p u = μ u` give
`T_p F = μ F` (`OriginalHeckeCoefficients.recurrence`; uniqueness of an L² cusp form from its modes). -/
theorem twistL2_hecke (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
    (he : laplacian (character χ) (norm_character χ) u = (lam:ℂ) • u.val)
    (hc : u.val ∈ CuspidalZeroModeClosed.closedSubmodule χ) (p : ℕ) (hp : p.Prime)
    (hpq : p.Coprime q) (hpq2 : p.Coprime (q*q)) (μ : ℝ)
    (hT : haveI : Fact p.Prime := ⟨hp⟩
      χ (p : ZMod q) • PrimeHeckeL2.operator p hpq χ u.val = (μ:ℂ) • u.val) :
    haveI : Fact p.Prime := ⟨hp⟩
    PrimeHeckeL2.operator p hpq2 (1 : DirichletCharacter ℂ (q*q)) (twistL2 χ u lam he) =
      (μ:ℂ) • twistL2 χ u lam he := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp0 : 0 < p := hp.pos
  have hpR : (0:ℝ) < p := by exact_mod_cast hp0
  have hpZ : (p:ℤ) ≠ 0 := by exact_mod_cast hp0.ne'
  set F := twistL2 χ u lam he with hF
  set ρ := OriginalSignedTwistedCoefficients.coefficient χ u lam he with hρ
  set ν : ℂ := Complex.sqrt (1/4 - (lam:ℂ)) with hν
  have hrep := twistL2_represents_volume χ u lam he hc
  have hm : ∀ n : ℤ, CuspFourierMode.mode (1 : DirichletCharacter ℂ (q*q)) F 1 n =ᵐ[volume.restrict (Set.Ioi (0:ℝ))]
      fun y => ρ n * OriginalPoincareBessel.profile ν n y := fun n =>
    twist_mode χ hχ u lam he hc hrep n
  have hunit : IsUnit (p : ZMod (q*q)) := (ZMod.isUnit_iff_coprime p (q*q)).mpr hpq2
  have hone : ((1 : DirichletCharacter ℂ (q*q))⁻¹ (p : ZMod (q*q)))^2 = 1 := by
    rw [inv_one, MulChar.one_apply hunit, one_pow]
  have hTm : ∀ n : ℤ, CuspFourierMode.mode (1 : DirichletCharacter ℂ (q*q))
      (PrimeHeckeL2.operator p hpq2 (1 : DirichletCharacter ℂ (q*q)) F) 1 n
        =ᵐ[volume.restrict (Set.Ioi (0:ℝ))] fun y => (μ:ℂ) * (ρ n * OriginalPoincareBessel.profile ν n y) := by
    intro n
    have hop := OriginalPrimeHeckeFourier.operator_mode p hpq2 (1 : DirichletCharacter ℂ (q*q)) F n
    have hs := AffinePeriodicZeroMean.ae_mul (inv_pos.mpr hpR) (hm ((p:ℤ)*n))
    rw [hone] at hop
    by_cases hn : n = 0
    · subst hn
      have hs0 := AffinePeriodicZeroMean.ae_mul hpR (hm 0)
      have h0 := hm 0
      have hz : ρ 0 = 0 := OriginalSignedTwistedCoefficients.zero χ u lam he
      filter_upwards [hop, hs, hs0, h0] with y h1 h2 h3 h4
      rw [h1]
      simp only [mul_zero, Int.zero_ediv, dvd_zero, if_true] at h2 h3 ⊢
      rw [hz] at h2 h3
      have h2' : CuspFourierMode.mode (1 : DirichletCharacter ℂ (q*q)) F 1 0 (y / p) = 0 := by
        rw [div_eq_mul_inv, mul_comm y]; simpa using h2
      have h3' : CuspFourierMode.mode (1 : DirichletCharacter ℂ (q*q)) F 1 0 ((p:ℝ) * y) = 0 := by simpa using h3
      simp [h2', h3', hz]
    · have hpn : (p:ℤ) * n ≠ 0 := mul_ne_zero hpZ hn
      have hrec := twist_recurrence χ u lam he p hpq μ hT n hn
      by_cases hd : (p:ℤ) ∣ n
      · have hediv : (p:ℤ) * (n / (p:ℤ)) = n := Int.mul_ediv_cancel' hd
        have hb := AffinePeriodicZeroMean.ae_mul hpR (hm (n / (p:ℤ)))
        filter_upwards [hop, hs, hb, ae_restrict_mem measurableSet_Ioi] with y h1 h2 h3 hyp
        rw [h1, if_pos hd]
        have h2' : CuspFourierMode.mode (1 : DirichletCharacter ℂ (q*q)) F 1 ((p:ℤ)*n) (y / p) =
            ρ ((p:ℤ)*n) * OriginalPoincareBessel.profile ν ((p:ℤ)*n) (y / p) := by
          rw [div_eq_mul_inv, mul_comm y]; exact h2
        rw [h2', h3]
        have hf := HeckeBesselProfiles.finite_profile ν p hp0 n hyp
        have hi := HeckeBesselProfiles.infinite_profile ν p hp0 (n / (p:ℤ)) y
        rw [hediv] at hi
        rw [if_pos hd] at hrec
        linear_combination (ρ ((p:ℤ)*n)) * hf + ρ (n / (p:ℤ)) * hi -
          OriginalPoincareBessel.profile ν n y * hrec
      · filter_upwards [hop, hs, ae_restrict_mem measurableSet_Ioi] with y h1 h2 hyp
        rw [h1, if_neg hd, mul_zero, add_zero]
        have h2' : CuspFourierMode.mode (1 : DirichletCharacter ℂ (q*q)) F 1 ((p:ℤ)*n) (y / p) =
            ρ ((p:ℤ)*n) * OriginalPoincareBessel.profile ν ((p:ℤ)*n) (y / p) := by
          rw [div_eq_mul_inv, mul_comm y]; exact h2
        rw [h2']
        have hf := HeckeBesselProfiles.finite_profile ν p hp0 n hyp
        rw [if_neg hd, add_zero] at hrec
        linear_combination (ρ ((p:ℤ)*n)) * hf -
          OriginalPoincareBessel.profile ν n y * hrec
  have hsub : PrimeHeckeL2.operator p hpq2 (1 : DirichletCharacter ℂ (q*q)) F - (μ:ℂ) • F =
      PrimeHeckeL2.operator p hpq2 (1 : DirichletCharacter ℂ (q*q)) F + (-(μ:ℂ)) • F := by
    simp [sub_eq_add_neg]
  rw [← sub_eq_zero, hsub]
  apply eq_zero_of_modes (1 : DirichletCharacter ℂ (q*q))
  intro n
  have h1 := mode_add (1 : DirichletCharacter ℂ (q*q))
    (PrimeHeckeL2.operator p hpq2 (1 : DirichletCharacter ℂ (q*q)) F) ((-(μ:ℂ)) • F) n
  have h2 := OriginalPrimeHeckeFourier.mode_smul (1 : DirichletCharacter ℂ (q*q)) F (-(μ:ℂ)) n
  filter_upwards [h1, h2, hTm n, hm n] with y a b c d
  rw [a, b, c, d]
  simp

/-- The Gauss twist `u ⊗ χ` of the basis vector `k`, as an element of `DomainL2 (q*q)` (all `q`, no depletion). -/
def twistVec {χ : DirichletCharacter ℂ q} (B : OriginalCubicSpectralBasis.Basis χ) (k : B.ι) :
    DomainL2 (q*q) := twistL2 χ (B.vector k) (B.lam k) (B.he k)

theorem twistVec_mem_cusp {χ : DirichletCharacter ℂ q} (B : OriginalCubicSpectralBasis.Basis χ) (k : B.ι) :
    twistVec B k ∈ CuspidalZeroModeClosed.closedSubmodule (1 : DirichletCharacter ℂ (q*q)) :=
  twistL2_mem_cusp χ (B.vector k) (B.lam k) (B.he k) (B.e k).property

/-- The twist lies in `V` for the data of the basis vector: `Δ F = lam F` (Gauss twist commutes with Δ),
reflection eigenvalue `twistPar`, and `T_p F = μ p F` for `p ∤ 2q`. -/
theorem twist_mem_V {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    (B : OriginalCubicSpectralBasis.Basis χ) (k : B.ι) :
    twistVec B k ∈ jointEigenspace (q := q) (B.lam k) (twistPar B k) (fun p => B.μ p k) := by
  have hc : (B.vector k).val ∈ CuspidalZeroModeClosed.closedSubmodule χ := (B.e k).property
  rw [mem_jointEigenspace_iff]
  refine ⟨twistL2_mem_cusp χ (B.vector k) (B.lam k) (B.he k) hc,
    twistL2_laplacian χ hχ (B.vector k) (B.lam k) (B.he k) hc, ?_, ?_⟩
  · exact twistL2_reflection χ hχ (B.vector k) (B.lam k) (B.he k) hc (B.parity k) (B.reflection k)
  · intro p hp hpq hp2
    exact twistL2_hecke χ hχ (B.vector k) (B.lam k) (B.he k) hc p hp (Nat.Coprime.coprime_mul_right_right hpq) hpq _
      (B.prime p hp (Nat.Coprime.coprime_mul_right_right hpq) k)

/-- ℓ of the twist is `ρ_u(1)` times the K-profile (`n = 1`, `χ 1 = 1`). -/
theorem ell_twist {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    (B : OriginalCubicSpectralBasis.Basis χ) (k : B.ι)
    {y : ℝ} (hy : 0 < y) :
    ell y (twistVec B k) =
      OriginalHeckeCoefficients.coefficient χ (B.vector k) (B.lam k) (B.he k) 1 *
        OriginalPoincareBessel.profile (Complex.sqrt (1/4 - (B.lam k : ℂ))) 1 y := by
  have hc : (B.vector k).val ∈ CuspidalZeroModeClosed.closedSubmodule χ := (B.e k).property
  unfold twistVec
  rw [ell_eq_coefficient y hy _ (OriginalGaussTwist.continuous χ (B.vector k) (B.lam k) (B.he k))
    (twistL2_represents_volume χ (B.vector k) (B.lam k) (B.he k) hc)]
  rw [OriginalGaussTwistFourier.coefficient χ (B.vector k) (B.lam k) (B.he k) hc hχ 1 hy]
  simp [OriginalSignedTwistedCoefficients.coefficient]

end DirichletWeylBound.POS
