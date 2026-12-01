module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.RestrictionLeaves
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.IrredProofs.Model
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.IrredProofs.Affine
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.IrredProofs.Finite

set_option maxSynthPendingDepth 3

/-!
# G2, task P: models at a point, and the dictionary stalk ↔ affine model

Setting: `z ∈ X` lies on no vertical prime divisor.  Then `F ⊆ 𝒪_{X,z}`, and there is an affine
open `U ∋ z` with `B = secSub f U ⊆ K(X)` and a finitely generated `k`-subalgebra `A ⊆ B ∩ F` with
`Frac A = F`.  The prime `secQ z` of `B` meets `A` in `0`.  The stalk ideal of the reduced closed
subscheme `closure {z}` at `w ∈ U` is read off from `secQ z`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Lift6410.G2

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)}

/-- (P1) `F ⊆ 𝒪_{X,z}` when `z` lies on no vertical prime divisor (algebraic Hartogs:
`Scheme.mem_range_algebraMap_stalk_of_forall_zero_le_ord`; a prime divisor `y ∋ z` is not vertical,
so `F ⊆ 𝒪_{X,y}`). -/
theorem F_le_stalk [IsNormal X] (F : PencilField f) (z : X)
    (hzv : ∀ y : CodimOne X, pVertical f F y → z ∉ closure ({y.1} : Set X)) :
    letI := functionFieldAlgebra f
    ∀ a ∈ F, a ∈ (algebraMap (X.presheaf.stalk z) X.functionField).range := by
  letI := functionFieldAlgebra f
  intro a ha
  by_cases ha0 : a = 0
  · subst ha0; exact zero_mem _
  refine Scheme.mem_range_algebraMap_stalk_of_forall_zero_le_ord z ha0 ?_
  intro y hy hyz
  have hnv : ¬ pVertical f F ⟨y, hy⟩ := fun hv =>
    hzv ⟨y, hy⟩ hv (specializes_iff_mem_closure.mp hyz)
  have hring : pRing f F y = F.toSubalgebra.toSubring := by
    by_contra h; exact hnv h
  exact (KLOS.Pdeg.mem_pencilRing_iff_ord F ⟨y, hy⟩ ha ha0).1 (by
    change a ∈ pRing f F y
    rw [hring]; exact ha)

/-- A finite set of elements of the image of `𝒪_{X,z}` in `K(X)` are simultaneously sections on an
affine neighbourhood of `z` inside a given open neighbourhood. -/
theorem exists_affine_germ_finite_at (z : X) (S : Finset X.functionField)
    (hS : ∀ s ∈ S, s ∈ (algebraMap (X.presheaf.stalk z) X.functionField).range) :
    ∀ V : X.Opens, z ∈ V → ∃ W ≤ V, IsAffineOpen W ∧ ∃ hzW : z ∈ W,
      haveI : Nonempty W := ⟨⟨z, hzW⟩⟩
      ∀ s ∈ S, s ∈ (X.germToFunctionField W).hom.range := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro V hV
    obtain ⟨_, ⟨W, hW, rfl⟩, hzW, hWV⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hV V.isOpen
    exact ⟨W, hWV, hW, hzW, by simp⟩
  | insert a S haS ih =>
    intro V hV
    have ha := hS a (Finset.mem_insert_self _ _)
    obtain ⟨t, rfl⟩ := ha
    obtain ⟨U, hzU, g, rfl⟩ := TopCat.Presheaf.germ_exist X.presheaf t
    obtain ⟨W1, hW1V, hW1, hzW1, hSW⟩ := ih (fun s hs => hS s (Finset.mem_insert_of_mem hs))
      (V ⊓ U) ⟨hV, hzU⟩
    refine ⟨W1, hW1V.trans inf_le_left, hW1, hzW1, ?_⟩
    haveI : Nonempty W1 := ⟨⟨z, hzW1⟩⟩
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · refine ⟨X.presheaf.map (homOfLE (hW1V.trans inf_le_right)).op g, ?_⟩
      rw [← Scheme.algebraMap_germ_eq_germToFunctionField X hzW1,
        X.presheaf.germ_res_apply (homOfLE (hW1V.trans inf_le_right)) z hzW1 g]
    · exact hSW s hs

/-- (P2) An affine model containing `z`: an affine open `U ∋ z` and a finitely generated
`k`-subalgebra `A` of `Γ(X,U) ⊆ K(X)` and of `F` with fraction field `F`
(generators of `F` lie in `𝒪_{X,z}` by (P1), hence are sections on an affine neighbourhood of `z`;
compare `KLOS.Irred.exists_affine_model_aux` for the same construction at the generic point). -/
theorem exists_model_at [IsNormal X] [CharZero k] [LocallyOfFiniteType f] (F : PencilField f) (hF : F.IsPencil f) (z : X)
    (hzv : ∀ y : CodimOne X, pVertical f F y → z ∉ closure ({y.1} : Set X)) :
    letI := functionFieldAlgebra f
    ∃ (U : X.Opens) (hzU : z ∈ U) (_ : IsAffineOpen U) (A : Subalgebra k X.functionField),
      A.FG ∧ (haveI : Nonempty U := ⟨⟨z, hzU⟩⟩; A ≤ KLOS.Irred.secSub f U) ∧
      A.toSubring ≤ F.toSubalgebra.toSubring ∧
      (∀ x ∈ F, ∃ a ∈ A, ∃ c ∈ A, c ≠ 0 ∧ x = a / c) := by
  letI := functionFieldAlgebra f
  have hlft : LocallyOfFiniteType f := inferInstance
  obtain ⟨W0, -, hW0, hηW0, -⟩ := KLOS.Irred.exists_affine_germ_finite (X := X) ∅ ⊤ trivial
  haveI : Nonempty W0 := ⟨⟨genericPoint X, hηW0⟩⟩
  haveI : Algebra.EssFiniteType k X.functionField :=
    KLOS.Irred.essFiniteType_functionField f hlft W0 hW0
  have hfg : F.FG := KLOS.Irred.fg_of_trdeg_lt F (by
    have h1 : Algebra.trdeg k F = 1 := hF
    rw [h1]
    exact Cardinal.one_lt_aleph0)
  obtain ⟨S, hS⟩ := hfg
  have hSF : ∀ s ∈ S, s ∈ F := fun s hs => by
    rw [← hS]; exact IntermediateField.subset_adjoin k _ hs
  obtain ⟨U, -, hU, hzU, hSU⟩ := exists_affine_germ_finite_at z S
    (fun s hs => F_le_stalk F z hzv s (hSF s hs)) ⊤ trivial
  haveI : Nonempty U := ⟨⟨z, hzU⟩⟩
  refine ⟨U, hzU, hU, Algebra.adjoin k (S : Set X.functionField), ⟨S, rfl⟩,
    Algebra.adjoin_le (fun s hs => hSU s hs), ?_, ?_⟩
  · intro x hx
    have : Algebra.adjoin k (S : Set X.functionField) ≤ F.toSubalgebra :=
      Algebra.adjoin_le (by
        intro s hs
        rw [← hS]
        exact IntermediateField.subset_adjoin k _ hs)
    exact this hx
  · intro x hx
    rw [← hS, IntermediateField.mem_adjoin_iff_div] at hx
    obtain ⟨r, hr, t, ht, rfl⟩ := hx
    by_cases ht0 : t = 0
    · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by simp [ht0]⟩
    · exact ⟨r, hr, t, ht, ht0, rfl⟩

/-- (P3) The prime `secQ z` of the model meets `A` in `0`: a nonzero `a ∈ A ⊆ F` is a unit of
`𝒪_{X,z}` (`a, a⁻¹ ∈ F ⊆ 𝒪_{X,z}` by (P1)), hence not in the prime `secQ z`. -/
theorem comap_secQ_bot [IsNormal X] (F : PencilField f) (z : X)
    (hzv : ∀ y : CodimOne X, pVertical f F y → z ∉ closure ({y.1} : Set X))
    (U : X.Opens) (hzU : z ∈ U) (hU : IsAffineOpen U) :
    letI := functionFieldAlgebra f
    haveI : Nonempty U := ⟨⟨z, hzU⟩⟩
    ∀ (A : Subalgebra k X.functionField) (_ : A.toSubring ≤ F.toSubalgebra.toSubring)
      (hAB : A ≤ KLOS.Irred.secSub f U),
      (KLOS.Irred.secQ f U hU z hzU).comap (Subalgebra.inclusion hAB) = ⊥ := by
  letI := functionFieldAlgebra f
  haveI : Nonempty U := ⟨⟨z, hzU⟩⟩
  intro A hAF hAB
  ext x
  simp only [Ideal.mem_comap, Ideal.mem_bot]
  constructor
  · intro hx
    by_contra hx0
    have hxa : (x : X.functionField) ≠ 0 := fun h => hx0 (Subtype.ext h)
    have hxF : (x : X.functionField) ∈ F := hAF x.2
    obtain ⟨b, c, hc, hbc⟩ := (KLOS.Irred.secQ_stalk f U hU z hzU
      (x : X.functionField)⁻¹).1 (F_le_stalk F z hzv _ (F.inv_mem hxF))
    have : c = (⟨x, hAB x.2⟩ : KLOS.Irred.secSub f U) * b := by
      apply Subtype.ext
      simp only [Subalgebra.coe_mul]
      rw [← hbc]
      field_simp
    apply hc
    rw [this]
    exact Ideal.mul_mem_right _ _ hx
  · intro h; rw [h]; exact Ideal.zero_mem _

/-- The ideal of the vanishing-ideal sheaf of `closure {z}` on an affine open `U ∋ z` is the prime
of `z`. -/
theorem ideal_integralComponentAt (U : X.Opens) (hU : IsAffineOpen U) (z : X) (hzU : z ∈ U) :
    (Stacks.Chow.integralComponentAt z).ideal ⟨U, hU⟩ = (hU.primeIdealOf ⟨z, hzU⟩).asIdeal := by
  rw [Stacks.Chow.integralComponentAt, Scheme.IdealSheafData.vanishingIdeal_ideal]
  have hemb := hU.fromSpec.isOpenEmbedding
  set P := hU.primeIdealOf ⟨z, hzU⟩ with hP
  have hz : hU.fromSpec P = z := hU.fromSpec_primeIdealOf ⟨z, hzU⟩
  ext s
  rw [PrimeSpectrum.mem_vanishingIdeal]
  constructor
  · intro h
    exact h P (by
      show hU.fromSpec P ∈ closure {z}
      rw [hz]; exact subset_closure rfl)
  · intro h p hp
    have hp' : hU.fromSpec p ∈ closure {z} := hp
    have : z ⤳ hU.fromSpec p := specializes_iff_mem_closure.mpr hp'
    rw [← hz] at this
    have h3 : P ⤳ p := hemb.isInducing.specializes_iff.mp this
    exact (PrimeSpectrum.le_iff_specializes _ _ |>.mpr h3) h

/-- (P4) The stalk at `w ∈ U` of the ideal sheaf of `closure {z}` (`z ∈ U`) in terms of the prime
`secQ z` of the model `B = secSub f U`: `r ∈ J_w ↔ ∃ b ∈ secQ z, ∃ c ∉ secQ w, r · c = b` in `K(X)`.
(The ideal of the vanishing-ideal sheaf on the affine `U` is the prime of `z`;
`Stacks.AlgebraicGeometry.stalkIdeal_eq_map_germ`, `IdealSheafData.vanishingIdeal`,
`hU.isLocalization_stalk`; compare `KLOS.Irred.secQ_stalk`.) -/
theorem mem_stalk_integralComponentAt_iff (U : X.Opens) (z w : X) (hzU : z ∈ U) (hwU : w ∈ U)
    (hU : IsAffineOpen U) (r : X.presheaf.stalk w) :
    letI := functionFieldAlgebra f
    haveI : Nonempty U := ⟨⟨z, hzU⟩⟩
    r ∈ IdealSheafData.stalk (Stacks.Chow.integralComponentAt z) w ↔
      ∃ b ∈ KLOS.Irred.secQ f U hU z hzU, ∃ c : KLOS.Irred.secSub f U,
        c ∉ KLOS.Irred.secQ f U hU w hwU ∧
          algebraMap (X.presheaf.stalk w) X.functionField r * (c : X.functionField) = (b : X.functionField) := by
  letI := functionFieldAlgebra f
  haveI : Nonempty U := ⟨⟨z, hzU⟩⟩
  letI := KLOS.Irred.secAlgebra f U
  letI := X.presheaf.algebra_section_stalk (⟨w, hwU⟩ : U)
  haveI := (hU.primeIdealOf ⟨w, hwU⟩).isPrime
  haveI hloc := hU.isLocalization_stalk ⟨w, hwU⟩
  have hφ : ∀ g : Γ(X, U), algebraMap (X.presheaf.stalk w) X.functionField
      (algebraMap Γ(X, U) (X.presheaf.stalk w) g) =
        ((KLOS.Irred.secEquiv f U g : KLOS.Irred.secSub f U) : X.functionField) :=
    fun g => Scheme.algebraMap_germ_eq_germToFunctionField X hwU g
  have hmemz : ∀ c : Γ(X, U), KLOS.Irred.secEquiv f U c ∈ KLOS.Irred.secQ f U hU z hzU ↔
      c ∈ (hU.primeIdealOf ⟨z, hzU⟩).asIdeal := by
    intro c
    simp [KLOS.Irred.secQ, Ideal.mem_comap]
  have hmemw : ∀ c : Γ(X, U), KLOS.Irred.secEquiv f U c ∈ KLOS.Irred.secQ f U hU w hwU ↔
      c ∈ (hU.primeIdealOf ⟨w, hwU⟩).asIdeal := by
    intro c
    simp [KLOS.Irred.secQ, Ideal.mem_comap]
  rw [IdealSheafData.stalk_eq_map_germ _ w ⟨U, hU⟩ hwU]
  have hid := ideal_integralComponentAt U hU z hzU
  change r ∈ Ideal.map (algebraMap Γ(X, U) (X.presheaf.stalk w))
    ((Stacks.Chow.integralComponentAt z).ideal ⟨U, hU⟩) ↔ _
  rw [hid, IsLocalization.mem_map_algebraMap_iff (hU.primeIdealOf ⟨w, hwU⟩).asIdeal.primeCompl]
  constructor
  · rintro ⟨⟨⟨b, hb⟩, c⟩, h⟩
    refine ⟨KLOS.Irred.secEquiv f U b, (hmemz b).2 hb, KLOS.Irred.secEquiv f U c,
      (hmemw c).not.2 c.2, ?_⟩
    simp only at h
    rw [← hφ, ← hφ, ← map_mul, h]
  · rintro ⟨b, hb, c, hc, h⟩
    obtain ⟨b', rfl⟩ := (KLOS.Irred.secEquiv f U).surjective b
    obtain ⟨c', rfl⟩ := (KLOS.Irred.secEquiv f U).surjective c
    refine ⟨(⟨b', (hmemz b').1 hb⟩, ⟨c', (hmemw c').not.1 hc⟩), ?_⟩
    apply FaithfulSMul.algebraMap_injective (X.presheaf.stalk w) X.functionField
    simp only
    rw [map_mul, hφ, hφ]
    exact h

/-- (P5) In a model `A` (finitely generated `k`-subalgebra, `Frac A = F`, `trdeg_k F = 1`) every
nonzero prime is maximal (`dim A = 1`, see `KLOS.Irred.finite_primes_containing_aux`). -/
theorem isMaximal_of_ne_bot {K : Type u} [Field K] [Algebra k K] (A : Subalgebra k K) (hA : A.FG)
    (F : IntermediateField k K) (hAF : A.toSubring ≤ F.toSubalgebra.toSubring)
    (hFrac : ∀ x ∈ F, ∃ a ∈ A, ∃ c ∈ A, c ≠ 0 ∧ x = a / c) (htr : Algebra.trdeg k F = 1)
    (p : Ideal A) [hpp : p.IsPrime] (hp : p ≠ ⊥) : p.IsMaximal := by
  letI := KLOS.Irred.algAF A F hAF
  haveI : IsScalarTower A F K := KLOS.Irred.algAF_scalarTower A F hAF
  haveI : IsFractionRing A F := KLOS.Irred.algAF_isFractionRing A F hAF hFrac
  haveI : IsScalarTower k A F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.FiniteType k A := ⟨(Subalgebra.fg_top A).mpr hA⟩
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have hdim : ringKrullDim A = 1 := by
    have := (Stacks.KrullDimension.TranscendenceDegree.solution.{u, u, u, 0} k A F).1
    rw [this, htr]
    simp
  by_contra hnm
  obtain ⟨m, hm, hpm⟩ := Ideal.exists_le_maximal p hpp.ne_top
  have hlt : p < m := lt_of_le_of_ne hpm (fun h => hnm (h ▸ hm))
  have hbot : (⊥ : Ideal A) < p := bot_lt_iff_ne_bot.mpr hp
  have h2 := Ideal.height_add_one_le_of_lt_of_isPrime hbot
  have h3 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  have h4 : Ideal.height m ≤ 1 := by
    have := Ideal.height_le_ringKrullDim_of_ne_top (I := m) hm.ne_top
    rw [hdim] at this
    exact_mod_cast this
  have a1 : (1 : ℕ∞) ≤ Ideal.height p := le_trans (by simp) h2
  have := (add_le_add_left a1 1).trans h3
  have := this.trans h4
  exact absurd this (by norm_num)

end KLOS.Lift6410.G2

end
