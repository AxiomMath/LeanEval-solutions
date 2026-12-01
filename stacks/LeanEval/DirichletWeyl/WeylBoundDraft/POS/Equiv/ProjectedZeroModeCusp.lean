module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.ProjectedZeroModeAction
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaIsotropicVanishing
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalCuspTranslations

set_option maxSynthPendingDepth 3

/-!
# Cusp strips for the isotropic lattice points

Normal form of the nonzero isotropic physical vectors, the stabilizer of a good lattice point in
`group N`
(cusp translations by `N · ord(ρ(T))`), and the vanishing of the stabilizer-domain period by
`cusp_mean`.
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ProjectedZeroMode
open MeasureTheory Set UpperHalfPlane CongruenceSubgroup TernaryThetaAffineCoordinates
open TernaryThetaAffineSourceSpace TernaryThetaRectangularDiscriminant
    TernaryThetaRectangularCosetArithmetic
open TernaryThetaAffineSourceAction TernaryThetaAffineSourceDual TernaryThetaAffineSourceCovariance
open TernaryThetaInvariant TernaryTraceZero HyperbolicQuotient TernaryThetaRectangularVectorKernel
open ProjectedLiftExpDecay TernaryThetaSelectedDilation
open scoped MatrixGroups

variable {N : ℕ} [NeZero N]

/-- Normal form of a nonzero isotropic physical vector. -/
lemma exists_normal_form (c : Fin 3 → ℤ) (hq : quadratic (parameter N c) = 0)
    (hne : parameter N c ≠ 0) :
    ∃ σ : SL(2,ℤ), ∃ t : ℝ, t ≠ 0 ∧ parameter N c = conjugate (realMatrix σ) ![0, t, 0] := by
  let u : Fin 3 → ℚ := ![(c 0 : ℚ) / (4 * N), (c 1 : ℚ) / (2 * N), (c 2 : ℚ) / 2]
  have hu : parameter N c = fun i => (u i : ℝ) := by
    rw [parameter_formula]
    funext i
    fin_cases i <;> simp [u]
  have hq' : quadratic u = 0 := by
    have : ((quadratic u : ℚ) : ℝ) = 0 := by
      rw [← hq, hu]; simp [quadratic]
    exact_mod_cast this
  have hne' : u ≠ 0 := by
    intro h
    apply hne
    rw [hu, h]; funext i; simp
  obtain ⟨σ, t, ht0, ht⟩ := TernaryThetaIsotropicNormalForm.rational_nonzero_normal_form u hq' hne'
  refine ⟨σ, (t : ℝ), by exact_mod_cast ht0, ?_⟩
  have hh := congrArg (fun a : Fin 3 → ℚ => fun i => (a i : ℝ)) ht
  rw [TernaryThetaNilpotentCusp.real_conjugate] at hh
  have hc : (fun i => ((![0, t, 0] i : ℚ) : ℝ)) = ![0, (t : ℝ), 0] := by
    ext i
    fin_cases i <;> simp
  rw [hc] at hh
  rw [hu]
  exact hh

/-- The weight × Gaussian along the nilpotent line `(0,t,0)` depends on `Im z` only. -/
def psi (b : Bool) (v t y : ℝ) : ℝ :=
  (if b then t / y else 1) * Real.exp (-(2 * Real.pi * v) * (t ^ 2 / (2 * y ^ 2)))

lemma Phi_nilpotent (b : Bool) (v t : ℝ) (z : ℍ) : Phi b v z ![0, t, 0] = psi b v t z.im := by
  unfold Phi wt Eg psi
  rw [TernaryThetaCoordinates.majorant_coordinates]
  congr 1
  · split_ifs
    · rw [TernaryThetaOddSchwartz.negative_formula]
      simp
    · rfl
  · congr 2
    simp

/-- Periodic integral over `m` periods. -/
lemma integral_Ico_period (G : ℝ → ℂ) (hG : Continuous G) (P : ℝ) (hP : 0 < P)
    (hper : Function.Periodic G P) (m : ℕ) :
    (∫ x in Ico 0 (P * m), G x) = m • ∫ x in Ico 0 P, G x := by
  have hint : ∀ t₁ t₂, IntervalIntegrable G volume t₁ t₂ := fun _ _ => hG.intervalIntegrable _ _
  have hm : (0 : ℝ) ≤ P * m := by positivity
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hm,
    integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hP.le]
  have := hper.intervalIntegral_add_zsmul_eq (m : ℤ) 0 hint
  simp only [zero_add, zsmul_eq_mul, Int.cast_natCast, smul_eq_mul, natCast_zsmul] at this
  rw [show P * (m : ℝ) = (m : ℝ) * P by ring]
  simpa [nsmul_eq_mul, mul_comm] using this

/-- **The horocycle strip integral vanishes.** -/
lemma strip_integral_zero (F : ℍ → ℂ) (hF : Continuous F) (σ : SL(2,ℤ)) (ψ : ℝ → ℝ) (m : ℕ)
    (hper : ∀ (y : ℝ) (hy : 0 < y) (x : ℝ),
      F (σ • TernaryThetaKernelCoefficient.horizontal y hy (x + N)) =
        F (σ • TernaryThetaKernelCoefficient.horizontal y hy x))
    (hcusp : ∀ (y : ℝ) (hy : 0 < y),
      (∫ x in Set.Ico (0 : ℝ) (N : ℝ), F (σ • TernaryThetaKernelCoefficient.horizontal y hy x)) = 0)
    (hint : IntegrableOn (fun z : ℍ => star (F (σ • z)) * ((ψ z.im : ℝ) : ℂ))
      (HorocycleFundamentalDomain.strip ((N : ℝ) * m))) :
    ∫ z in HorocycleFundamentalDomain.strip ((N : ℝ) * m), star (F (σ • z)) * ((ψ z.im : ℝ) : ℂ) =
        0 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  rw [HorocycleIntegral.integral_coordinates _ _ hint]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  change 0 < y at hy
  have he (x : ℝ) :
      PoincareUnfolding.complexLift (fun z : ℍ => star (F (σ • z)) * ((ψ z.im : ℝ) : ℂ)) (⟨x, y⟩ :
          ℂ) =
      (((1 / y) ^ 2 : ℝ) : ℂ) * (star (F (σ • TernaryThetaKernelCoefficient.horizontal y hy x)) *
        ((ψ y : ℝ) : ℂ)) := by
    simp only [PoincareUnfolding.complexLift, UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x,
        y⟩ : ℂ)) hy,
      TernaryThetaKernelCoefficient.horizontal, UpperHalfPlane.im, Complex.real_smul]
  simp_rw [he]
  have hcont : Continuous (fun x : ℝ => F (σ • TernaryThetaKernelCoefficient.horizontal y hy x)) :=
    hF.comp ((continuous_const_smul (Matrix.SpecialLinearGroup.mapGL ℝ σ)).comp
      (TernaryThetaKernelCoefficient.continuous_horizontal y hy))
  have hp := integral_Ico_period (fun x : ℝ => F (σ • TernaryThetaKernelCoefficient.horizontal y hy
      x))
    hcont N hN (fun x => hper y hy x) m
  rw [integral_const_mul, integral_mul_const]
  simp only [Complex.star_def]
  rw [integral_conj, hp, hcusp]
  simp

/-! ### The stabilizer of a good lattice point -/

section Stabilizer
open TernaryThetaPrincipalDomain TernaryThetaEffectiveOrbits PrincipalCuspTranslations

variable (N) in
/-- Translation generator of the cusp `σ∞` in `group N`. -/
def Tg (σ : SL(2,ℤ)) : group N := projection N (generator N σ)

variable (N) in
/-- Permutation of the residues induced by the cusp generator. -/
def rho0 (σ : SL(2,ℤ)) : Equiv.Perm (Residues (width N) (period N)) :=
  representation N (toG0 N (generator N σ))

variable (N) in
/-- Order of the permutation induced by the cusp generator. -/
def per (σ : SL(2,ℤ)) : ℕ := orderOf (rho0 N σ)

lemma per_pos (σ : SL(2,ℤ)) : 0 < per N σ := orderOf_pos _

lemma effectiveProjection_neg (g : SL(2,ℤ)) : effectiveProjection (-g) = effectiveProjection g := by
  apply Subtype.ext
  apply Equiv.ext
  intro z
  exact ModularGroup.SL_neg_smul g z

lemma projection_eq_of_neg (a b : Gamma N) (h : a.val = -b.val) : projection N a = projection N b
    := by
  apply Subtype.ext
  change effectiveProjection a.val = effectiveProjection b.val
  rw [h, effectiveProjection_neg]

lemma fixes_of_shape (σ : SL(2,ℤ)) {t : ℝ} (ht : t ≠ 0) (a : Gamma N) (n : ℤ)
    (h : a.val = ((generator N σ) ^ n).val ∨ a.val = -((generator N σ) ^ n).val) :
    conjugate (realMatrix a.val) (conjugate (realMatrix σ) ![0, t, 0]) =
      conjugate (realMatrix σ) ![0, t, 0] :=
  (TernaryThetaNilpotentCusp.fixes_cusp_iff σ a.val ht).mpr ((fixes_shape N σ a).mpr ⟨n, h⟩)

lemma rep_zpow (σ : SL(2,ℤ)) (n : ℤ) :
    representation N (toG0 N ((generator N σ) ^ n)) = (rho0 N σ) ^ n := by
  rw [map_zpow, map_zpow]; rfl

variable (r : Residues (width N) (period N)) (σ : SL(2,ℤ)) {t : ℝ} (ht : t ≠ 0)
  (i : IdxR N r) (hq : parameter N (coord r i.val) = conjugate (realMatrix σ) ![0, t, 0])

include ht hq in
lemma smul_Tpow (k : ℤ) : (Tg N σ) ^ ((per N σ : ℤ) * k) • i = i := by
  set a : Gamma N := (generator N σ) ^ ((per N σ : ℤ) * k) with ha
  have hT : (Tg N σ) ^ ((per N σ : ℤ) * k) = projection N a := by
    rw [ha, map_zpow]; rfl
  have hrho : representation N (toG0 N a) = 1 := by
    rw [ha, rep_zpow, zpow_mul, per, zpow_natCast, pow_orderOf_eq_one, one_zpow]
  have hact : ∀ s, act (toG0 N a) s = s := fun s => by
    have := congrArg (fun f : Equiv.Perm _ => f s) hrho
    exact this
  have hfix : action (toG0 N a) (coord r i.val) = coord r i.val := by
    apply parameter_injective N
    rw [parameter_action, hq]
    exact fixes_of_shape σ ht a _ (Or.inl rfl)
  rw [hT]
  have hv : ((projection N a) • i).val = i.val := by
    rw [smul_projection]
    refine Prod.ext (Subtype.ext ?_) ?_
    · simp [smulG0, hrho]
    · symm
      refine reindex_eq_of_coords (hact _).symm ?_
      exact hfix.symm
  exact hv

include ht hq in
lemma exists_of_mem_stabilizer (g : group N) (hg : g • i = i) :
    ∃ k : ℤ, g = (Tg N σ) ^ ((per N σ : ℤ) * k) := by
  obtain ⟨a, rfl⟩ := projection_surjective N g
  have hv := smul_projection r a i
  rw [hg] at hv
  -- `a` fixes the physical vector, hence the cusp
  have hc : action (toG0 N a) (coord r i.val) = coord r i.val := by
    have := congrArg (coord r) hv.symm
    rw [coord_smulG0] at this
    exact this
  have hfix : conjugate (realMatrix a.val) (conjugate (realMatrix σ) ![0, t, 0]) =
      conjugate (realMatrix σ) ![0, t, 0] := by
    have := congrArg (parameter N) hc
    rw [parameter_action, hq] at this
    exact this
  obtain ⟨n, hn⟩ := (fixes_shape N σ a).mp ((TernaryThetaNilpotentCusp.fixes_cusp_iff σ a.val
      ht).mp hfix)
  have hproj : projection N a = Tg N σ ^ n := by
    rcases hn with hn | hn
    · have : a = (generator N σ) ^ n := Subtype.ext hn
      rw [this, map_zpow]; rfl
    · rw [projection_eq_of_neg a ((generator N σ) ^ n) hn, map_zpow]; rfl
  -- the permutation part is trivial
  have hv2 := smul_projection r ((generator N σ) ^ n) i
  have hT : Tg N σ ^ n = projection N ((generator N σ) ^ n) := by rw [map_zpow]; rfl
  rw [hproj] at hg
  rw [hT] at hg
  rw [hg] at hv2
  have h1 := congrArg (fun p => p.1.1) hv2
  simp only [smulG0] at h1
  have h2 : rho0 N σ ^ n = 1 := by
    have : representation N (toG0 N ((generator N σ) ^ n)) = 1 := by
      have h1' : representation N (toG0 N ((generator N σ) ^ n)) * i.val.1.1 = i.val.1.1 := h1.symm
      exact mul_eq_right.mp h1'
    rw [← rep_zpow]; exact this
  obtain ⟨k, hk⟩ := (orderOf_dvd_iff_zpow_eq_one.mpr h2 : (orderOf (rho0 N σ) : ℤ) ∣ n)
  exact ⟨k, by rw [hproj, hk]; rfl⟩

end Stabilizer

/-! ### Vanishing of the stabilizer-domain period -/

section Vanish
open TernaryThetaPrincipalDomain TernaryThetaEffectiveOrbits PrincipalCuspTranslations
open CuspWidthArithmetic KloostermanCosets Matrix.SpecialLinearGroup
open scoped Pointwise

lemma Tg_zpow_smul (σ : SL(2,ℤ)) (k : ℤ) (z : ℍ) :
    (Tg N σ) ^ k • (σ • z) = σ • (((k : ℝ) * (N : ℝ)) +ᵥ z) := by
  have hT : (Tg N σ) ^ k = projection N ((generator N σ) ^ k) := by rw [map_zpow]; rfl
  rw [hT]
  change ((generator N σ) ^ k).val • (σ • z) = _
  rw [generator_zpow, conjugateTranslation, mul_smul, mul_smul, inv_smul_smul]
  have he : KloostermanCosets.translation ((N : ℤ) * k) • z = (((N : ℤ) * k : ℤ) : ℝ) +ᵥ z := by
    rw [KloostermanCosets.translation_eq_T_zpow]
    exact modular_T_zpow_smul z _
  rw [he]
  push_cast
  rw [mul_comm (N : ℝ)]

variable (b : Bool) (v : ℝ) {F : ℍ → ℂ} (hF : Continuous F)
  (hFg : ∀ (g : group N) (z : ℍ), F (g • z) = F z)
  (hcusp : ∀ σ : SL(2,ℤ), ∀ (y : ℝ) (hy : 0 < y),
    (∫ x in Set.Ico (0 : ℝ) (N : ℝ), F (σ • TernaryThetaKernelCoefficient.horizontal y hy x)) = 0)
  (r : Residues (width N) (period N)) (i : IdxR N r)

include hF hFg hcusp in
/-- **The period over the stabilizer domain of a good lattice point vanishes.** -/
lemma vanish_stab (hgood : Good r i.val)
    (hint : IntegrableOn (fun z => star (F z) * aFam b v r i z)
      (RelativePrincipalDomain.domain (group N) (MulAction.stabilizer (group N) i))) :
    ∫ z in RelativePrincipalDomain.domain (group N) (MulAction.stabilizer (group N) i),
      star (F z) * aFam b v r i z = 0 := by
  obtain ⟨σ, t, ht, hq⟩ := exists_normal_form (coord r i.val) hgood.1 hgood.2
  set m := per N σ with hm
  have hmpos : 0 < m := per_pos σ
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hL : (0 : ℝ) < (N : ℝ) * m := by positivity
  let aS : ℤ → MulAction.stabilizer (group N) i := fun k =>
    ⟨(Tg N σ) ^ ((m : ℤ) * k), MulAction.mem_stabilizer_iff.mpr (smul_Tpow r σ ht i hq k)⟩
  have ha0 : aS 0 = 1 := Subtype.ext (by simp [aS])
  have has : Function.Surjective aS := by
    intro g
    obtain ⟨k, hk⟩ := exists_of_mem_stabilizer r σ ht i hq g.val (MulAction.mem_stabilizer_iff.mp
        g.property)
    exact ⟨k, Subtype.ext hk.symm⟩
  have hact : ∀ (n : ℤ) (z : ℍ), aS n • (σ • z) = σ • (((n : ℝ) * ((N : ℝ) * m)) +ᵥ z) := by
    intro n z
    change (Tg N σ) ^ ((m : ℤ) * n) • (σ • z) = _
    rw [Tg_zpow_smul]
    congr 2
    push_cast
    ring
  have hfund := HorocycleFundamentalDomain.fundamental σ ((N : ℝ) * m) hL aS ha0 has hact
  have hinvS : ∀ (g : MulAction.stabilizer (group N) i) (z : ℍ),
      star (F (g • z)) * aFam b v r i (g • z) = star (F z) * aFam b v r i z := by
    intro g z
    have hgi : (g.val : group N) • i = i := MulAction.mem_stabilizer_iff.mp g.property
    have h1 := aFam_smul b v r g.val i z
    rw [hgi] at h1
    change star (F (g.val • z)) * aFam b v r i (g.val • z) = _
    rw [hFg, h1]
  rw [(RelativePrincipalDomain.fundamental (group N) (MulAction.stabilizer (group N)
      i)).setIntegral_eq
    hfund hinvS]
  have hint' := ((RelativePrincipalDomain.fundamental (group N) (MulAction.stabilizer (group N)
      i)).integrableOn_iff
    hfund hinvS).mp hint
  -- pass to the strip
  have he : ∀ G : ℍ → ℂ, (∫ z in σ • HorocycleFundamentalDomain.strip ((N : ℝ) * m), G z) =
      ∫ z in HorocycleFundamentalDomain.strip ((N : ℝ) * m), G (σ • z) := fun G =>
    (measurePreserving_smul (mapGL ℝ σ) volume).setIntegral_image_emb
      (measurableEmbedding_const_smul _) _ _
  have hia := ((measurePreserving_smul (mapGL ℝ σ) volume).integrableOn_image
    (measurableEmbedding_const_smul _)).mp hint'
  have hform : ∀ z : ℍ, star (F (σ • z)) * aFam b v r i (σ • z) =
      star (F (σ • z)) * ((psi b v t z.im : ℝ) : ℂ) := by
    intro z
    unfold aFam
    rw [if_pos hgood, hq, Phi_action, Phi_nilpotent]
  rw [he]
  simp_rw [hform]
  refine strip_integral_zero (N := N) F hF σ (psi b v t) m ?_ (hcusp σ) ?_
  · intro y hy x
    have h1 := Tg_zpow_smul (N := N) σ 1 (TernaryThetaKernelCoefficient.horizontal y hy x)
    have h2 : TernaryThetaKernelCoefficient.horizontal y hy (x + N) =
        (((1 : ℤ) : ℝ) * (N : ℝ)) +ᵥ TernaryThetaKernelCoefficient.horizontal y hy x := by
      apply UpperHalfPlane.ext
      simp [TernaryThetaKernelCoefficient.horizontal]
      apply Complex.ext <;> simp [add_comm]
    rw [h2, ← h1]
    exact hFg _ _
  · exact hia.congr_fun (fun z _ => hform z) (HorocycleFundamentalDomain.measurable_strip _)

end Vanish

end DirichletWeylBound.ProjectedZeroMode
