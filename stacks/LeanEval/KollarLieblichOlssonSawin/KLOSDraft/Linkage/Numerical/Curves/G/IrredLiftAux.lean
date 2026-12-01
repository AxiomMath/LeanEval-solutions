module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.ZeroLocus
public import StacksFrontier.AlgebraicGeometry.Chow.TensorZeroScheme.ZeroSchemeVanishing
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemePullback.ContainedSubscheme
public import StacksFrontier.AlgebraicGeometry.Variety.Bertini.VanishingLinearSystem

set_option maxSynthPendingDepth 3

/-!
# Auxiliary lemmas for `exists_irreducible_lift` (GB)

* `isGeneral_linear_ne_zero`: a nonzero linear form is nonzero on a general vector.
* `Vvan`: the sections of `N` vanishing on a closed subscheme `W` (kernel of the restriction map).
* `vanishAt`: the `k`-subspace of sections vanishing at a point `x`, and the resulting general
  condition `x ∉ Z(s)`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample Stacks.Chow KLOS.Bertini

universe u

namespace KLOS.GProofs.IrredLift

section Linear

open MvPolynomial in
/-- A nonzero linear form on a finite-dimensional space is nonzero at a general vector. -/
theorem isGeneral_linear_ne_zero {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (φ : V →ₗ[k] k) (hφ : φ ≠ 0) :
    IsGeneral (k := k) (V := V) (fun s => φ s ≠ 0) := by
  classical
  let b := Module.finBasis k V
  refine ⟨∑ i, C (φ (b i)) * X i, ?_, fun s hs => ?_⟩
  · intro h
    apply hφ
    apply b.ext
    intro i
    have := congrArg ((fun p : MvPolynomial _ _ => p.coeff (Finsupp.single i 1))) h
    simpa [coeff_sum, coeff_C_mul, coeff_X', Finsupp.single_left_inj] using this
  · have hs' : φ s = MvPolynomial.eval (coords s) (∑ i, C (φ (b i)) * X i) := by
      have h2 := congrArg φ (b.sum_repr s)
      rw [map_sum] at h2
      simp only [map_smul, smul_eq_mul] at h2
      rw [← h2]
      simp [map_sum, coords, b, mul_comm]
    rwa [← hs'] at hs

end Linear

section Sections

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

/-- The sections of `N` vanishing on the closed subscheme `W` (the kernel of restriction). -/
abbrev Vvan (f : X ⟶ Spec (.of k)) (W : X.IdealSheafData) (N : X.Modules) : LinSys f N :=
  LinearMap.ker (Stacks.SectionsVanishingOnSubscheme.restrictionMap k f W N)

theorem mem_Vvan_iff (W : X.IdealSheafData) (N : X.Modules) (s : Stacks.Bertini.globalSections k f N) :
    s ∈ Vvan f W N ↔ pullbackGlobalSections W.subschemeι N s = 0 := Iff.rfl

variable (N : X.Modules) [IsInvertibleModule X N]

theorem mem_Vvan_iff_le (W : X.IdealSheafData) (s : Stacks.Bertini.globalSections k f N) :
    s ∈ Vvan f W N ↔ zeroSchemeOfSection X N s ≤ W := by
  haveI : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property N :=
    (inferInstance : IsInvertibleModule X N)
  rw [mem_Vvan_iff]
  have := Stacks.Divisors.pullbackGlobalSections_eq_zero_iff_le_ker N s W.subschemeι
  rw [Scheme.IdealSheafData.ker_subschemeι] at this
  exact this

theorem support_subset_zeroLocus_of_mem_Vvan (W : X.IdealSheafData)
    (s : Stacks.Bertini.globalSections k f N) (hs : s ∈ Vvan f W N) :
    (W.support : Set X) ⊆ KLOS.Bertini.zeroLocus N s :=
  fun _ hx => Scheme.IdealSheafData.support_antitone ((mem_Vvan_iff_le N W s).1 hs) hx

theorem mem_zeroLocus_iff_germ (x : X) (s : Γ(N, ⊤)) :
    x ∈ KLOS.Bertini.zeroLocus N s ↔
      (N.presheaf.Γgerm x).hom s ∈ Stacks.ModuleStalk.maximalSmul N x := by
  rw [← KLOS.Link.Lift.compl_nonvanishingLocus_eq N s]
  simp [Stacks.Ample.nonvanishingLocus]

theorem zero_mem_zeroLocus (x : X) : x ∈ KLOS.Bertini.zeroLocus N (0 : Γ(N, ⊤)) := by
  rw [mem_zeroLocus_iff_germ, map_zero]
  exact Submodule.zero_mem _

/-- The `k`-subspace of sections vanishing at the point `x`. -/
def vanishAt (x : X) : Submodule k (Stacks.Bertini.globalSections k f N) where
  carrier := {s | x ∈ KLOS.Bertini.zeroLocus N (KLOS.Link.Lift.secA (f := f) s)}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, mem_zeroLocus_iff_germ] at ha hb ⊢
    have : KLOS.Link.Lift.secA (f := f) (a + b) = KLOS.Link.Lift.secA (f := f) a +
      KLOS.Link.Lift.secA (f := f) b := rfl
    rw [this, map_add]
    exact Submodule.add_mem _ ha hb
  zero_mem' := zero_mem_zeroLocus N x
  smul_mem' := by
    intro c a ha
    by_cases hc : c = 0
    · subst hc
      rw [zero_smul]
      exact zero_mem_zeroLocus N x
    · have := KLOS.Link.Lift.zeroLocus_smul (f := f) N c hc a
      simp only [Set.mem_setOf_eq]
      exact this ▸ ha

/-- If a member `t` of `V` does not vanish at `x`, a general member of `V` does not vanish at `x`. -/
theorem isGeneral_notMem_zeroLocus (V : LinSys f N) [FiniteDimensional k V] (t : V) (x : X)
    (ht : x ∉ KLOS.Bertini.zeroLocus N (sec t)) :
    IsGeneral (k := k) (V := V) (fun s => x ∉ KLOS.Bertini.zeroLocus N (sec s)) := by
  let K : Submodule k V := (vanishAt (f := f) N x).comap V.subtype
  have htK : t ∉ K := fun h => ht h
  obtain ⟨φ, hφt, hφK⟩ := Submodule.exists_le_ker_of_notMem htK
  refine (isGeneral_linear_ne_zero φ (fun h => hφt (by simp [h]))).mono fun s hs hsK => hs (hφK hsK)

end Sections

end KLOS.GProofs.IrredLift

end
