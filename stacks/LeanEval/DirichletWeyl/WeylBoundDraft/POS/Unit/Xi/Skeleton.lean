module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Operator
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.Lattice
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.Conj
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.Unfold
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.Fourier
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.Hecke2
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.Eval
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.Shim1Vec

set_option maxSynthPendingDepth 3

/-!
# POS-Ξ SKELETON: `shim1U_pos` from `shim1_vec` (S) and `xi_eval` (X11) (BLUEPRINT-POS-R7.md §1, §3, §6)

Leaf map (all in `POS/Unit/Xi/`):
* `Shim1Vec.lean`: S = `shim1_vec` (proved from S3 `shim1_unfolded`, S4a–c `xi_whittaker`, `whittaker_mellin`, `whittaker_pos`;
  leaves S1 `kernel_poisson`, S2 `zero_mode_freq_one`, O1 `shim1_vec_odd`).
* `Lattice.lean` X1 `uCoeff_lattice`, X2 `xi_lattice`; `Conj.lean` X3 `plusEnd_conj`, X4 `conj_mem_iff`, `conj_ramanujan`;
  `Unfold.lean` X5 `unfold_orbits`; `Fourier.lean` X6 `ramanujan_avg`, `ramanujan_coprime`, X7 `translate_combination`;
  `Hecke2.lean` X8 `J_translate_half`, X9a `hecke_bound`, X9b `lam2_le`, X10 `Ao_gt_Ae`;
  `Eval.lean` X0 `coef_residue`, X11 `xi_eval`, `Lambda_pos` (proved).
* This file: bridge leaves `ell_MopU_eq_coefficient`, `twistFun_regular`, `prim_not_two_mod_four`, and the assembly
  `shim1U_pos_of_leaves` (the statement of `Unit.shim1U_pos`, which is closed by it).
-/

@[expose] public section

noncomputable section

namespace DirichletWeylBound.POS.Unit.Xi

open UpperHalfPlane MeasureTheory CompactQuotientL2

variable {q : ℕ} [NeZero q]

/-- **Bridge (B1).**  For a cusp vector `f` with regular representative `F`, `ell y (MopU b f)` is the first Fourier
coefficient of `MvecU b F` (`MopU_represents` gives the a.e. identity on the fundamental domain; `MvecU` is
`Γ₀(q²)`-equivariant so it extends to `ℍ`; `isTestFun_MvecU` gives continuity; then `ell_eq_coefficient`). -/
theorem ell_MopU_eq_coefficient (b : Bool) {f : DomainL2 (q * q)} {F : ℍ → ℂ}
    (hf : f ∈ CuspidalZeroModeClosed.closedSubmodule (1 : DirichletCharacter ℂ (q * q)))
    (hF : POS.IsRegTest q F) (hev : POS.DeltaEigenAE q F)
    (hrep : CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q * q)) f
      =ᵐ[volume.restrict (TernaryThetaPrincipalDomain.domain (q * q))] F) (y : ℝ) (hy : 0 < y) :
    POS.ell y (MopU b f) = SmoothInfinityCoefficient.coefficient (MvecU (q := q) b F) 1 y :=
  POS.ell_eq_coefficient y hy _ (CompactQuotientGreen.continuous_of_coord
      ((MvecU_contDiff b hF).continuousOn))
    (MopU_ae_volume_of_witness b (mopWitnessU_of_regTest b hf hF hev hrep))

/-- **Bridge (B2).**  The Gauss twist function of `B k` is a regular test function representing `twistVec B k`
(the content of `POS.twistVec_regular`, whose witness is `twistFun`; refactor to expose it). -/
theorem twistFun_regular {χ : DirichletCharacter ℂ q} (B : OriginalCubicSpectralBasis.Basis χ) (k : B.ι) :
    POS.IsRegTest q (twistFun B k) ∧
      CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q * q)) (POS.twistVec B k)
        =ᵐ[volume.restrict (TernaryThetaPrincipalDomain.domain (q * q))] twistFun B k :=
  POS.twistVec_regular' B k

/-- **Bridge (B3).**  A primitive Dirichlet character modulo `q` has `q ≢ 2 (mod 4)` (so `q` is odd or `4 ∣ q`). -/
theorem prim_not_two_mod_four {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) : ¬ q % 4 = 2 := by
  intro h4
  have hq0 : q ≠ 0 := NeZero.ne q
  obtain ⟨m, hm⟩ : ∃ m, q = 2 * m ∧ Odd m := ⟨q / 2, by omega, ⟨q / 4, by omega⟩⟩
  have hm0 : m ≠ 0 := by rintro rfl; omega
  obtain ⟨rfl, hmo⟩ := hm
  haveI : NeZero m := ⟨hm0⟩
  have hd : m ∣ 2 * m := dvd_mul_left m 2
  have hcop : Nat.Coprime 2 m := (Nat.coprime_two_left).2 hmo
  have hft : χ.FactorsThrough m := by
    rw [χ.factorsThrough_iff_ker_unitsMap hd]
    intro x hx
    have hx1 : x = 1 := by
      have hxm : ((ZMod.unitsMap hd x : (ZMod m)ˣ) : ZMod m) = 1 := by
        rw [MonoidHom.mem_ker.mp hx]; rfl
      rw [ZMod.unitsMap_def] at hxm
      have h2 : (ZMod.castHom (dvd_mul_right 2 m) (ZMod 2)) (x : ZMod (2 * m)) = 1 := by
        have hu : IsUnit ((ZMod.castHom (dvd_mul_right 2 m) (ZMod 2)) (x : ZMod (2 * m))) :=
          x.isUnit.map _
        revert hu
        generalize (ZMod.castHom (dvd_mul_right 2 m) (ZMod 2)) (x : ZMod (2 * m)) = t
        revert t; decide
      apply Units.ext
      apply (ZMod.chineseRemainder hcop).injective
      ext
      · simpa [ZMod.chineseRemainder] using h2
      · simpa [ZMod.chineseRemainder] using hxm
    simp [hx1]
  have := DirichletCharacter.conductor_dvd_of_mem_conductorSet χ hft
  rw [hχ] at this
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) this
  omega

/-- The Gauss twist is a `Δ`-eigenfunction with eigenvalue `B.lam k`. -/
theorem twistFun_delta {χ : DirichletCharacter ℂ q} (B : OriginalCubicSpectralBasis.Basis χ) (k : B.ι) :
    CompactQuotientGreen.Delta (twistFun B k) = fun z => ((B.lam k : ℝ) : ℂ) * twistFun B k z :=
  funext fun z => OriginalClassicalGaussTwist.eigen χ (B.vector k) (B.lam k) (B.he k) z

/-- **`shim1U_pos` from the named leaves** (statement of `POS.Unit.shim1U_pos`):
`ell y (MopU b (twistVec B k)) = parityUnit b · κ · profile(y) · conj(coef_{residueIndex}(v))`, `κ > 0`, `v` large.
`shim1_vec` gives `κ₀`, `Ξ(projectU θ*F, v)`; `xi_eval` and `Lambda_pos` turn `Ξ` into `Λ_q(F) · coef`, `κ = κ₀ Λ_q`. -/
theorem shim1U_pos_of_leaves {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    (B : OriginalCubicSpectralBasis.Basis χ) (k : B.ι) (_hk : B.parity k = 1) (b : Bool)
    (_hb : χ (-1) = (POS.sgn b : ℂ))
    (hρ : OriginalHeckeCoefficients.coefficient χ (B.vector k) (B.lam k) (B.he k) 1 ≠ 0) :
    ∃ V : ℝ, ∀ (v : ℝ) (hv : 0 < v), V < v → ∃ κ : ℝ, 0 < κ ∧ ∀ y : ℝ, 0 < y →
      POS.ell y (MopU b (POS.twistVec B k)) = POS.parityUnit b * (κ : ℂ) *
        OriginalPoincareBessel.profile (Complex.sqrt (1 / 4 - (B.lam k : ℂ))) 1 y *
        star (TernaryThetaKernelCoefficient.coefficient (q * q) 0 1 (POS.affineLift B k b) v hv) := by
  have hq : Odd q ∨ 4 ∣ q := by
    have h := prim_not_two_mod_four hχ
    rcases Nat.even_or_odd q with he | ho
    · right; obtain ⟨m, hm⟩ := he; omega
    · exact Or.inl ho
  obtain ⟨hreg, hrep⟩ := twistFun_regular B k
  obtain ⟨V, hV⟩ := shim1_vec (q := q) b (B.lam k) (B.positive k)
  refine ⟨V, fun v hv hVv => ?_⟩
  obtain ⟨κ₀, hκ₀, hS⟩ := hV v hv hVv
  have hΛ := Lambda_pos hχ hq B k hρ
  refine ⟨κ₀ * Lambda q (B.μ 2 k), mul_pos hκ₀ hΛ, fun y hy => ?_⟩
  have hev : POS.DeltaEigenAE q (twistFun B k) :=
    ⟨(B.lam k : ℂ), by exact_mod_cast (B.positive k).ne',
      Filter.Eventually.of_forall fun z => by rw [twistFun_delta B k]; rfl⟩
  rw [ell_MopU_eq_coefficient b (POS.twistVec_mem_cusp B k) hreg hev hrep y hy,
    hS _ hreg (twistFun_delta B k) y hy, xi_eval hχ hq B k hreg b v hv, coef_residue B k b v hv]
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
  push_cast
  ring

end DirichletWeylBound.POS.Unit.Xi
