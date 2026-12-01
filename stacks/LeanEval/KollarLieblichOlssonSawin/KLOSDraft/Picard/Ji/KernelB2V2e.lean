module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelB2V2c2
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelB2V2d
public import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPullback

set_option maxSynthPendingDepth 3

/-!
# (E) The core: a rational function whose divisor is `φ^* V₊(F) - d · div σ_a`

For `φ_U : U ⟶ ℙᵐ` the graph map, `F` a form of degree `d` not vanishing at `φ(η)`, and `a` with
`x_a(φ(η)) ≠ 0`, put `g = φ^*(F/x_a^d) ∈ K(U) = K(X)`.  At a codimension-one point `u` of `U`
we have `ord_u g + d · ord_u(σ_a) = ord_u (φ^*(F/x_j^d))` for any `j` with `σ_j(u) ≠ 0`, and the
right-hand side is `0` if `F(φ u) ≠ 0` and positive otherwise.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical KLOS.Lsim
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Ji.V2

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The open immersion `U ⟶ X` maps the generic point to the generic point. -/
theorem ι_genericPoint {X : Scheme.{u}} [IsIntegral X] (U : X.Opens) [Nonempty U] :
    U.ι (genericPoint (U : Scheme.{u})) = genericPoint X := by
  have h1 := (genericPoint_spec (U : Scheme.{u})).image U.ι.continuous
  have hd : Dense (Set.range U.ι) := by
    haveI : Nonempty (Set.range U.ι) := by
      obtain ⟨u⟩ := (inferInstance : Nonempty U)
      exact ⟨⟨U.ι u, u, rfl⟩⟩
    exact (U.ι.isOpenEmbedding.isOpen_range).dense ⟨U.ι (genericPoint (U : Scheme.{u})), _, rfl⟩
  rw [Set.image_univ, hd.closure_eq] at h1
  exact h1.eq (genericPoint_spec X)

/-- Some coordinate does not vanish at any given point of `Y`. -/
theorem exists_X_notMem_pt' {Y : Scheme.{u}} {K : Type u} [Field K] {n : ℕ}
    (ι : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin n) K)) (y : Y) :
    ∃ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) K) ∉ pt ι y := by
  by_contra! h
  have htop := Proj.iSup_basicOpen_eq_top (MvPolynomial.homogeneousSubmodule (Fin n) K)
    (fun i => (MvPolynomial.X i : MvPolynomial (Fin n) K)) ?_
  · have hy : ι.base y ∈ (⊤ : (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin n) K)).Opens) := trivial
    rw [← htop, TopologicalSpace.Opens.mem_iSup] at hy
    obtain ⟨i, hi⟩ := hy
    exact (Proj.mem_basicOpen _ _ _).1 hi (h i)
  · intro p hp
    have h0 : MvPolynomial.homogeneousComponent 0 p = 0 := by
      rw [← MvPolynomial.decomposition.decompose'_apply]
      exact (HomogeneousIdeal.mem_irrelevant_iff _ p).1 hp
    rw [MvPolynomial.homogeneousComponent_zero, MvPolynomial.C_eq_zero] at h0
    have := (MvPolynomial.mem_pow_idealOfVars_iff' 1 p).2 fun x hx => by
      obtain rfl : x = 0 := (Finsupp.degree_eq_zero_iff x).1 (by omega)
      exact h0
    simpa [MvPolynomial.idealOfVars] using this

theorem quot_congr' {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y] {K : Type u} [Field K]
    {n : ℕ} {ι : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin n) K)}
    {m m' : ℕ} {F F' G G' : MvPolynomial (Fin n) K} (hmm : m = m') (hFF : F = F')
    (hGG : G = G') (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous m)
    (hGP : G ∉ pt ι (genericPoint Y)) (hF' : F'.IsHomogeneous m') (hG' : G'.IsHomogeneous m')
    (hGP' : G' ∉ pt ι (genericPoint Y)) :
    quot ι F G hF hG hGP = quot ι F' G' hF' hG' hGP' := by
  subst hmm hFF hGG; rfl

theorem quot_pow_one {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y] {K : Type u} [Field K]
    {n : ℕ} {ι : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin n) K)}
    {F G : MvPolynomial (Fin n) K} (hF : F.IsHomogeneous 1) (hG : G.IsHomogeneous 1)
    (hGP : G ∉ pt ι (genericPoint Y)) (d : ℕ) (hFd : (F ^ d).IsHomogeneous d)
    (hGd : (G ^ d).IsHomogeneous d) (hGPd : G ^ d ∉ pt ι (genericPoint Y)) :
    quot ι F G hF hG hGP ^ d = quot ι (F ^ d) (G ^ d) hFd hGd hGPd := by
  rw [quot_pow]
  exact quot_congr' (by simp) rfl rfl _ _ _ _ _ _

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  {L : X.Modules} [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
  [Stacks.Ample.IsInvertibleModule X L] {m : ℕ} (σ : Fin (m + 1) → Γ(L, ⊤))

/-- **(E) Core.**  -/
theorem core_X [IsIntegral X] [IsLocallyNoetherian X] [Nonempty (baseFreeOpen σ)] {d : ℕ}
    (F : MvPolynomial (Fin (m + 1)) k) (hFh : F.IsHomogeneous d)
    (hFgen : F ∉ pt (piota σ f) (genericPoint (baseFreeOpen σ : Scheme.{u}))) :
    ∃ (a : Fin (m + 1)) (g : X.functionField), g ≠ 0 ∧ genVal L (σ a) ≠ 0 ∧
      ∀ u : (baseFreeOpen σ : Scheme.{u}), coheight ((baseFreeOpen σ).ι u) = 1 →
        (F ∉ pt (piota σ f) u →
          X.ord g ((baseFreeOpen σ).ι u) + d * ordAt L (genVal L (σ a)) ((baseFreeOpen σ).ι u) = 0) ∧
        (F ∈ pt (piota σ f) u →
          0 < X.ord g ((baseFreeOpen σ).ι u) + d * ordAt L (genVal L (σ a)) ((baseFreeOpen σ).ι u)) := by
  classical
  set U : X.Opens := baseFreeOpen σ with hU
  set ηU : (U : Scheme.{u}) := genericPoint (U : Scheme.{u}) with hηU
  obtain ⟨a, ha⟩ := exists_X_notMem_pt' (piota σ f) ηU
  have hpowP : ∀ (y : (U : Scheme.{u})) (j : Fin (m + 1)),
      (MvPolynomial.X j : MvPolynomial (Fin (m + 1)) k) ∉ pt (piota σ f) y →
      (MvPolynomial.X j : MvPolynomial (Fin (m + 1)) k) ^ d ∉ pt (piota σ f) y :=
    fun y j hj h => hj (Ideal.IsPrime.mem_of_pow_mem inferInstance d h)
  have hpowH : ∀ j : Fin (m + 1),
      ((MvPolynomial.X j : MvPolynomial (Fin (m + 1)) k) ^ d).IsHomogeneous d := fun j => by
    simpa using (MvPolynomial.isHomogeneous_X k j).pow d
  have haP := hpowP ηU a ha
  set q0 : (U : Scheme.{u}).functionField :=
    quot (piota σ f) F ((MvPolynomial.X a : MvPolynomial (Fin (m + 1)) k) ^ d) hFh (hpowH a) haP
    with hq0def
  have hq0 : q0 ≠ 0 := fun h => hFgen ((quot_eq_zero_iff _ _ _).1 h)
  set E := Stacks.Chow.functionFieldEquiv_openImmersion U.ι with hE
  have hga : genVal L (σ a) ≠ 0 := by
    have h1 : U.ι ηU ∈ Stacks.ProjectiveFromSections.nvCover σ a :=
      (mem_nvCover_iff_notMem_pt σ ηU a).2 ha
    rw [ι_genericPoint U] at h1
    refine genVal_ne_zero_of_notMem_zeroSetOf (y := genericPoint X) ?_
    exact fun h => h h1
  refine ⟨a, E.symm q0, by simpa using hq0, hga, ?_⟩
  intro u hu
  have huc : coheight u = 1 := by
    rw [← hu]; exact (coheight_eq_of_isOpenImmersion U.ι (x := u)).symm
  obtain ⟨j, hj⟩ := exists_X_notMem_pt' (piota σ f) u
  have hjP := hpowP u j hj
  have hjη : (MvPolynomial.X j : MvPolynomial (Fin (m + 1)) k) ∉ pt (piota σ f) ηU :=
    fun h => hj (pt_generic_le' h)
  have hjηP := hpowP ηU j hjη
  have hXH : ∀ j : Fin (m + 1), (MvPolynomial.X j : MvPolynomial (Fin (m + 1)) k).IsHomogeneous 1 :=
    fun j => MvPolynomial.isHomogeneous_X k j
  set qj : (U : Scheme.{u}).functionField :=
    quot (piota σ f) F ((MvPolynomial.X j : MvPolynomial (Fin (m + 1)) k) ^ d) hFh (hpowH j) hjηP
    with hqj
  set rr : (U : Scheme.{u}).functionField :=
    quot (piota σ f) (MvPolynomial.X j) (MvPolynomial.X a) (hXH j) (hXH a) ha with hrr
  have hqj0 : qj ≠ 0 := fun h => hFgen ((quot_eq_zero_iff _ _ _).1 h)
  have hrr0 : rr ≠ 0 := fun h => hjη ((quot_eq_zero_iff _ _ _).1 h)
  have hdec : q0 = qj * rr ^ d := by
    rw [hq0def, hqj, hrr, quot_pow_one (hXH j) (hXH a) ha d (hpowH j) (hpowH a) haP,
      quot_cancel hFh (hpowH j) (hpowH a) hjηP haP]
  have hord : (U : Scheme.{u}).ord q0 u = (U : Scheme.{u}).ord qj u + d * (U : Scheme.{u}).ord rr u := by
    rw [hdec, Scheme.ord_mul hqj0 (pow_ne_zero d hrr0), Scheme.ord_pow hrr0]
  have hordE : ∀ c : (U : Scheme.{u}).functionField,
      X.ord (E.symm c) (U.ι u) = (U : Scheme.{u}).ord c u := fun c => by
    have := Stacks.Chow.ord_functionFieldEquiv_openImmersion U.ι (E.symm c) u
    rw [hE, RingEquiv.apply_symm_apply] at this
    exact this.symm
  have hC2 := genVal_eq_smul_quot (f := f) σ a j ha
  have hnv : U.ι u ∉ zeroSetOf L (σ j) := by
    have h1 : U.ι u ∈ Stacks.ProjectiveFromSections.nvCover σ j :=
      (mem_nvCover_iff_notMem_pt σ u j).2 hj
    exact fun h => h h1
  have hD := ordAt_genVal_eq_neg_ord hC2 hga hnv
  have key : X.ord (E.symm q0) (U.ι u) + d * ordAt L (genVal L (σ a)) (U.ι u) =
      (U : Scheme.{u}).ord qj u := by
    rw [hD, hordE, hordE, hord]; ring
  rw [key]
  refine ⟨fun hF => ord_quot_eq_zero hFh (hpowH j) hjηP u huc hjP hF, fun hF => ?_⟩
  exact lt_of_le_of_ne (ord_quot_nonneg hFh (hpowH j) hjηP u huc hjP)
    (ord_quot_ne_zero hFh (hpowH j) hjηP hFgen u huc hjP hF).symm

end KLOS.Ji.V2

end
