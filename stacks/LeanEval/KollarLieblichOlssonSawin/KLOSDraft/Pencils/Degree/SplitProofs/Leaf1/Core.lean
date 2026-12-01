module

public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.SplitProofs.Leaf1.NonUnit
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.SplitProofs.Leaf1.Primitive
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.SplitProofs.Leaf1.Residue
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.SplitProofs.Leaf1.FinrankFrac
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.SplitProofs.Leaf1.CompMax
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.SplitProofs.Leaf1.MaxIdeal
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.SplitProofs.Leaf1.Final
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.SplitProofs.Leaf1.FiniteHoms

set_option maxSynthPendingDepth 3

/-!
# Core of leaf 1: many `A`-algebra maps `B → A/m`
-/

@[expose] public noncomputable section

universe u

namespace KLOS.Split.L1

theorem exists_maximal_homs_aux {k A B K L : Type u} [Field k] [CharZero k] [CommRing A]
    [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] [CommRing B] [IsDomain B] [Algebra A B]
    [Module.Finite A B] [FaithfulSMul A B] [Field K] [Field L]
    [Algebra A K] [IsFractionRing A K] [Algebra B L] [IsFractionRing B L] [Algebra K L]
    [Algebra A L] [IsScalarTower A K L] [IsScalarTower A B L]
    (hA : ¬ Algebra.IsAlgebraic k A) (f : A) (hf : f ≠ 0) :
    ∃ m : Ideal A, m.IsMaximal ∧ f ∉ m ∧ Module.finrank K L ≤ Nat.card (B →ₐ[A] (A ⧸ m)) := by
  classical
  obtain ⟨e, he⟩ : ∃ e : A, Transcendental k e := by
    by_contra h
    push Not at h
    exact hA ⟨fun a => by simpa [Transcendental] using h a⟩
  haveI : CharZero A := charZero_of_injective_algebraMap (algebraMap k A).injective
  haveI : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective A K)
  haveI : Module.Finite K L := by
    have hloc : IsLocalization (Algebra.algebraMapSubmonoid B (nonZeroDivisors A)) L :=
      Algebra.IsAlgebraic.instIsLocalizationAlgebraMapSubmonoidNonZeroDivisors A B L
    exact Module.Finite.of_isLocalization A B (nonZeroDivisors A)
  haveI : Algebra.IsSeparable K L := inferInstance
  obtain ⟨θ, hθ⟩ := exists_primitive_in_B (A := A) (B := B) (K := K) (L := L)
  -- the algebraic closure and the embeddings
  let Ω := AlgebraicClosure L
  let M : IntermediateField K Ω := ⨆ σ : L →ₐ[K] Ω, σ.fieldRange
  haveI : ∀ σ : L →ₐ[K] Ω, FiniteDimensional K σ.fieldRange := fun σ =>
    LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField σ).toLinearEquiv
  haveI : Finite (L →ₐ[K] Ω) := inferInstance
  haveI : FiniteDimensional K M := IntermediateField.finiteDimensional_iSup_of_finite
  haveI : Algebra.IsSeparable K M := inferInstance
  letI : Algebra A M := Algebra.compHom M (algebraMap A K)
  haveI : IsScalarTower A K M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower A A M := IsScalarTower.of_algebraMap_eq fun x => by simp
  letI : Algebra k M := Algebra.compHom M (algebraMap k A)
  haveI : IsScalarTower k A M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨ϑ, hϑint, hϑgen, hϑtr⟩ := exists_good_primitive (k := k) (A := A) (K := K) (M := M) e he
  -- the embeddings `L → M` and the maps `B → M`
  let σM : (L →ₐ[K] Ω) → (L →ₐ[K] M) := fun σ =>
    (IntermediateField.inclusion (le_iSup (fun τ : L →ₐ[K] Ω => τ.fieldRange) σ)).comp
      (AlgEquiv.ofInjectiveField σ).toAlgHom
  let ιB : (L →ₐ[K] Ω) → (B →ₐ[A] M) := fun σ =>
    ((σM σ).restrictScalars A).comp (IsScalarTower.toAlgHom A B L)
  obtain ⟨r, bgen, hbgen⟩ := Module.Finite.exists_fin (R := A) (M := B)
  let S : Set M := {ϑ} ∪ Set.range (fun p : (L →ₐ[K] Ω) × Fin r => ιB p.1 (bgen p.2))
  have hSfin : S.Finite := (Set.finite_singleton ϑ).union (Set.finite_range _)
  have hSint : ∀ x ∈ S, IsIntegral A x := by
    rintro x (rfl | ⟨⟨σ, j⟩, rfl⟩)
    · exact hϑint
    · exact IsIntegral.map (ιB σ) (Algebra.IsIntegral.isIntegral (R := A) (bgen j))
  let C : Subalgebra A M := Algebra.adjoin A S
  haveI : Module.Finite A C := Algebra.finite_adjoin_of_finite_of_isIntegral hSfin hSint
  have hϑC : ϑ ∈ C := Algebra.subset_adjoin (Or.inl rfl)
  have hιC : ∀ σ x, ιB σ x ∈ C := by
    intro σ x
    have hx : x ∈ Submodule.span A (Set.range bgen) := by rw [hbgen]; trivial
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      exact Algebra.subset_adjoin (Or.inr ⟨(σ, j), rfl⟩)
    | zero => simp
    | add y z _ _ hy hz => rw [map_add]; exact C.add_mem hy hz
    | smul a y _ hy => rw [map_smul, Algebra.smul_def]; exact C.mul_mem (C.algebraMap_mem a) hy
  -- `C` is a finitely generated `k`-domain
  letI : Algebra k C := Algebra.compHom C (algebraMap k A)
  haveI : IsScalarTower k A C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.FiniteType k C := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  -- conductor
  obtain ⟨d, hd0, hd⟩ := exists_conductor (A := A) (M := M) (K := K) C ϑ hϑC hϑgen
  -- the elements `ιθ σ ∈ C` and the differences
  let ιθ : (L →ₐ[K] Ω) → C := fun σ => ⟨ιB σ θ, hιC σ θ⟩
  have hιθ_inj : Function.Injective ιθ := by
    intro σ τ h
    have h' : ιB σ θ = ιB τ θ := congrArg Subtype.val h
    have key : ∀ (ρ : L →ₐ[K] Ω) (x : B), ((ιB ρ x : M) : Ω) = ρ (algebraMap B L x) := fun ρ x => rfl
    have h'' : σ (algebraMap B L θ) = τ (algebraMap B L θ) := by
      rw [← key σ θ, ← key τ θ, h']
    have hφ : σ.comp IntermediateField.topEquiv.toAlgHom = τ.comp IntermediateField.topEquiv.toAlgHom :=
      IntermediateField.algHom_ext_of_eq_adjoin K (s := {algebraMap B L θ}) hθ.symm (by
        intro x hx
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact h'')
    exact AlgHom.ext fun y => by simpa using AlgHom.congr_fun hφ (IntermediateField.topEquiv.symm y)
  -- nonzero multiples in `A` of the differences
  haveI : Algebra.IsIntegral A C := inferInstance
  have hθ' : ∀ σ τ : L →ₐ[K] Ω, σ ≠ τ → ∃ a : A, a ≠ 0 ∧
      algebraMap A C a ∈ Ideal.span {ιθ σ - ιθ τ} := by
    intro σ τ hp
    have hx0 : ιθ σ - ιθ τ ≠ 0 := sub_ne_zero.2 fun h => hp (hιθ_inj h)
    have hne := Ideal.comap_ne_bot_of_integral_mem (R := A) hx0
      (Ideal.mem_span_singleton_self (ιθ σ - ιθ τ)) (Algebra.IsIntegral.isIntegral _)
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨a, ha0, ha⟩
  -- the maps `B → C`
  let ι : (L →ₐ[K] Ω) → (B →ₐ[A] C) := fun σ => (ιB σ).codRestrict C (hιC σ)
  have hιθ : ∀ σ, ι σ θ = ιθ σ := fun σ => rfl
  -- the transcendental generator and the conductor, inside `C`
  let ϑC : C := ⟨ϑ, hϑC⟩
  have hϑCtr : Transcendental k ϑC :=
    (transcendental_algebraMap_iff (S := C) (A := M) Subtype.val_injective).1 hϑtr
  have hdC : ∀ x : C, ∃ y ∈ Algebra.adjoin A {ϑC}, algebraMap A C d * x = y := by
    intro x
    obtain ⟨y, hy, hxy⟩ := hd x.1 x.2
    have hmap : (Algebra.adjoin A {ϑC}).map C.val = Algebra.adjoin A {ϑ} := by
      rw [AlgHom.map_adjoin]; simp [ϑC]
    rw [← hmap] at hy
    obtain ⟨y', hy', rfl⟩ := hy
    exact ⟨y', hy', Subtype.ext hxy⟩
  haveI : FaithfulSMul A C := by
    rw [faithfulSMul_iff_algebraMap_injective]
    have hAM : Function.Injective (algebraMap A M) := by
      rw [IsScalarTower.algebraMap_eq A K M]
      exact (algebraMap K M).injective.comp (IsFractionRing.injective A K)
    exact Function.Injective.of_comp (f := ((↑) : C → M)) hAM
  haveI : Infinite k := inferInstance
  obtain ⟨m, hm, hfm, hcard⟩ := exists_maximal_homs_of_data (k := k) (A := A) (B := B) (C := C)
    (Ξ := L →ₐ[K] Ω) ι θ (fun σ τ hστ => by simpa [hιθ] using hθ' σ τ hστ) ϑC hϑCtr d hd0 hdC
    (fun m _ => finite_algHom_quotient m) f hf
  refine ⟨m, hm, hfm, ?_⟩
  refine le_trans ?_ hcard
  rw [Nat.card_eq_fintype_card, AlgHom.card K L Ω]

end KLOS.Split.L1

end
