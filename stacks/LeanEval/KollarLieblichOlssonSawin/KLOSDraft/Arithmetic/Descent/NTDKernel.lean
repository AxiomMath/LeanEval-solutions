module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NTDTrace
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.FiniteKernel
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.FinitePoints

set_option maxSynthPendingDepth 3

/-!
# D2 for `TraceData`: finiteness of the kernel at all but finitely many rational points

From the scheme-level `finite_kernel_open` (kernel finite over a nonempty open `W ⊆ U₁`) we get
finiteness of `{x ∈ B(Ω) | τ x = 1}` for all rational points `a ∈ k` outside a finite set.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial KLOS.Neron.Spec MonObj

universe u

namespace KLOS.Descent

theorem exists_nonvanishing_of_open {R : Type u} [CommRing R] [IsDomain R]
    (W : (Spec (CommRingCat.of R)).Opens) (hW : (W : Set (Spec (CommRingCat.of R))).Nonempty) :
    ∃ g0 : R, g0 ≠ 0 ∧ ∀ (Ω : Type u) [Field Ω] (ψ : R →+* Ω), ψ g0 ≠ 0 →
      Set.range (Spec.map (CommRingCat.ofHom ψ)) ⊆ (W : Set (Spec (CommRingCat.of R))) := by
  classical
  set X := Spec (CommRingCat.of R) with hX
  obtain ⟨w, hw⟩ := hW
  have hb := isBasis_basicOpen X
  obtain ⟨_, ⟨s, rfl⟩, hws, hsW⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp hb) hw
  set g0 := (Scheme.ΓSpecIso (CommRingCat.of R)).hom s with hg0
  have hs : s = (Scheme.ΓSpecIso (CommRingCat.of R)).inv g0 := by simp [hg0]
  have hD : X.basicOpen s = PrimeSpectrum.basicOpen g0 := by
    rw [hs]; exact basicOpen_eq_of_affine g0
  rw [hD] at hws hsW
  refine ⟨g0, ?_, ?_⟩
  · intro h0
    rw [h0] at hws
    exact (PrimeSpectrum.mem_basicOpen _ _).mp hws (Ideal.zero_mem _)
  · intro Ω _ ψ hψ
    rintro _ ⟨y, rfl⟩
    apply hsW
    let y' : PrimeSpectrum Ω := y
    show PrimeSpectrum.comap ψ y' ∈ PrimeSpectrum.basicOpen g0
    rw [PrimeSpectrum.mem_basicOpen]
    intro h
    have hy : y'.asIdeal = ⊥ := @Ideal.eq_bot_of_prime Ω _ y'.asIdeal y'.isPrime
    rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, hy, Ideal.mem_bot] at h
    exact hψ h

variable {k : Type u} [Field k] {f : k[X]}
  {J : Over (Spec (CommRingCat.of (Localization.Away f)))} [GrpObj J]

/-- The generic kernel of `τsch : 𝒜 ⟶ 𝒥` is finite: the preimage of the generic point of
`U₁ = Spec k₁[X]_f` in the kernel scheme is a finite set. -/
def GenericKernelFinite (Tr : TraceData f J) : Prop :=
  ∃ gp : Spec (CommRingCat.of (A1 f Tr.k₁)), IsGenericPoint gp ⊤ ∧
    (kerHom Tr.τsch ⁻¹' {gp}).Finite

/-- **D2.** If `τsch` has finite kernel on the generic fibre then `{x ∈ B(Ω) | τ x = 1}` is finite
for every algebraically closed `Ω` and every rational point `a ∈ k` outside a finite set. -/
theorem finite_kernel_points (Tr : TraceData f J) (hf : f ≠ 0) (hgen : GenericKernelFinite Tr) :
    ∃ Z : Finset k, ∀ a : k, a ∉ Z → ∀ (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
      (θ : Tr.k₁ →+* Ω) (hθ : θ.comp (algebraMap k Tr.k₁) = algebraMap k Ω)
      (p : Ω) (hp : p = algebraMap k Ω a) (h : IsUnit (Polynomial.aeval p f)),
      Finite {x : PtsAt Tr.B θ //
        Tr.τ θ (evalAwayR f p h).toRingHom (Tr.compat_pt Ω θ hθ p h) x = 1} := by
  classical
  have hf1 : f.map (algebraMap k Tr.k₁) ≠ 0 := fun h0 =>
    hf ((Polynomial.map_eq_zero_iff (algebraMap k Tr.k₁).injective).mp h0)
  haveI : IsDomain (A1 f Tr.k₁) :=
    IsLocalization.isDomain_localization (M := Submonoid.powers (f.map (algebraMap k Tr.k₁)))
      (powers_le_nonZeroDivisors_of_noZeroDivisors hf1)
  obtain ⟨gp, hgp, hfin⟩ := hgen
  have hgpeq : gp = genericPoint (Spec (CommRingCat.of (A1 f Tr.k₁))) :=
    hgp.eq (genericPoint_spec _)
  subst hgpeq
  obtain ⟨W, hWne, hWfin⟩ := finite_kernel_open Tr.τsch hfin
  obtain ⟨g0, hg0, hnv⟩ := exists_nonvanishing_of_open W (by
    obtain ⟨w⟩ := hWne
    exact ⟨w.1, w.2⟩)
  obtain ⟨⟨q, ⟨_, n, rfl⟩⟩, hq⟩ :=
    IsLocalization.surj (Submonoid.powers (f.map (algebraMap k Tr.k₁))) g0
  have hunit : IsUnit (algebraMap (Polynomial Tr.k₁) (A1 f Tr.k₁) ((f.map (algebraMap k Tr.k₁)) ^ n)) :=
    by rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit (S := A1 f Tr.k₁) _).pow n
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp only [map_zero] at hq
    exact hg0 ((hunit.mul_left_eq_zero).mp hq)
  have hfin0 : {a : k | q.eval (algebraMap k Tr.k₁ a) = 0}.Finite := by
    have : {a : k | q.eval (algebraMap k Tr.k₁ a) = 0} ⊆
        (algebraMap k Tr.k₁) ⁻¹' (q.roots.toFinset : Set Tr.k₁) := by
      intro a ha
      simp [Polynomial.mem_roots hq0]
      exact ha
    exact (q.roots.toFinset.finite_toSet.preimage
      (algebraMap k Tr.k₁).injective.injOn).subset this
  refine ⟨hfin0.toFinset, fun a ha Ω _ _ _ θ hθ p hp h => ?_⟩
  rw [Set.Finite.mem_toFinset] at ha
  have ha' : q.eval (algebraMap k Tr.k₁ a) ≠ 0 := ha
  have hpθ : p = θ (algebraMap k Tr.k₁ a) := by
    rw [hp, ← hθ]; rfl
  have hcompat := Tr.compat_pt Ω θ hθ p h
  set ψ₁ := lift1 f Tr.k₁ θ (evalAwayR f p h).toRingHom hcompat with hψ₁
  have hnv1 : ψ₁ g0 ≠ 0 := by
    intro h0
    have := congrArg ψ₁ hq
    rw [map_mul, h0, zero_mul] at this
    have e : ψ₁ (algebraMap (Polynomial Tr.k₁) (A1 f Tr.k₁) q) = Polynomial.eval₂ θ p q := by
      simp [hψ₁, lift1, IsLocalization.Away.lift, evalAwayR_algebraMap]
    rw [e, hpθ, Polynomial.eval₂_at_apply] at this
    exact ha' (θ.injective (by rw [map_zero]; exact this.symm))
  have hrange := hnv Ω ψ₁ hnv1
  have hT := finite_points_of_isFinite (kerHom Tr.τsch) W hWfin Ω
    (Spec.map (CommRingCat.ofHom ψ₁)) hrange
  set eA := Tr.eA θ ψ₁ (lift1_comp_ιk f Tr.k₁ θ (evalAwayR f p h).toRingHom hcompat) with heA
  have hy : ∀ x : {x : PtsAt Tr.B θ // Tr.τ θ (evalAwayR f p h).toRingHom hcompat x = 1},
      eA.symm x.1 ≫ Tr.τsch = 1 := by
    intro x
    have hx := x.2
    simp only [TraceData.τ, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe,
      MonoidHom.coe_coe] at hx
    exact (MulEquiv.map_eq_one_iff _).mp hx
  have hleft : ∀ x : {x : PtsAt Tr.B θ // Tr.τ θ (evalAwayR f p h).toRingHom hcompat x = 1},
      (eA.symm x.1).left ≫ Tr.τsch.left =
        Spec.map (CommRingCat.ofHom ψ₁) ≫ η[Tr.𝒥].left := by
    intro x
    have := congrArg CategoryTheory.Over.Hom.left (hy x)
    simp only [Hom.one_def, Over.comp_left] at this
    have hw := Over.w (SemiCartesianMonoidalCategory.toUnit
      (Over.mk (Spec.map (CommRingCat.ofHom ψ₁)) : Over (Spec (CommRingCat.of (A1 f Tr.k₁)))))
    simp only [Over.mk_hom] at hw
    have hw' : (SemiCartesianMonoidalCategory.toUnit
      (Over.mk (Spec.map (CommRingCat.ofHom ψ₁)) :
        Over (Spec (CommRingCat.of (A1 f Tr.k₁))))).left = Spec.map (CommRingCat.ofHom ψ₁) := by
      simpa using hw
    rw [hw'] at this
    exact this
  haveI : Finite {z : Spec (CommRingCat.of Ω) ⟶ kerScheme Tr.τsch //
      z ≫ kerHom Tr.τsch = Spec.map (CommRingCat.ofHom ψ₁)} := hT
  refine Finite.of_injective
    (fun x : {x : PtsAt Tr.B θ // Tr.τ θ (evalAwayR f p h).toRingHom hcompat x = 1} =>
      (⟨pullback.lift (eA.symm x.1).left (Spec.map (CommRingCat.ofHom ψ₁)) (hleft x), by
        have hw := Over.w (eA.symm x.1)
        simp only [Over.mk_hom] at hw
        show _ ≫ pullback.fst _ _ ≫ Tr.𝒜.hom = _
        rw [pullback.lift_fst_assoc]
        exact hw⟩ :
        {z : Spec (CommRingCat.of Ω) ⟶ kerScheme Tr.τsch //
          z ≫ kerHom Tr.τsch = Spec.map (CommRingCat.ofHom ψ₁)})) ?_
  intro x x' hxx
  have h1 := congrArg (fun z => z.1 ≫ pullback.fst Tr.τsch.left η[Tr.𝒥].left) hxx
  simp only [pullback.lift_fst] at h1
  have h2 : eA.symm x.1 = eA.symm x'.1 := Over.OverMorphism.ext h1
  exact Subtype.ext (eA.symm.injective h2)

end KLOS.Descent

end
