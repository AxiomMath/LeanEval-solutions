module

public import LeanEval.NikolovSegal.Inputs.APRMS.Forms.AbsIrr.TensorSplitAux
public import LeanEval.NikolovSegal.Inputs.APRMS.Forms.Scheme2cAlg

/-! # `tensor_split_binary`: the centraliser of `B` is a matrix algebra

`A, B` commuting with `A ⊔ B` spanning `M_ι(F)`: the centraliser `C` of `B` in `M_ι(F)` is a
central simple algebra over the finite field `F` (`V` is a semisimple `B`-module: it is a sum of
the simple submodules `aW`, `a ∈ A`; `Z(C)` commutes with `A ⊔ B`, hence is scalar), so
`C ≅ M_a(F)` and `A ⊆ C`.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms.AbsIrr

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : Type} [Field F]

section Aux

variable (A B : Subgroup (GL ι F))

/-- A matrix commuting with `A` and `B` commutes with `A ⊔ B`. -/
lemma commute_of_sup {X : Matrix ι ι F} (hA : ∀ a ∈ A, X * (a : Matrix ι ι F) = a * X)
    (hB : ∀ b ∈ B, X * (b : Matrix ι ι F) = b * X) :
    ∀ g ∈ A ⊔ B, X * (g : Matrix ι ι F) = g * X := by
  let P : Subgroup (GL ι F) :=
    { carrier := {g | X * (g : Matrix ι ι F) = g * X}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq, Units.val_mul] at *
        rw [← mul_assoc, ha, mul_assoc, hb, mul_assoc]
      one_mem' := by simp
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_setOf_eq] at *
        have := congrArg (fun M => ((a⁻¹ : GL ι F) : Matrix ι ι F) * M * ((a⁻¹ : GL ι F) : Matrix ι ι F)) ha
        simpa [mul_assoc] using this.symm }
  exact fun g hg => (sup_le (show A ≤ P from hA) (show B ≤ P from hB) : A ⊔ B ≤ P) hg

/-- A matrix commuting with `A ⊔ B` (spanning) is scalar. -/
lemma scalar_of_commute_sup (hspan : SpanTop (A ⊔ B)) {X : Matrix ι ι F}
    (hA : ∀ a ∈ A, X * (a : Matrix ι ι F) = a * X)
    (hB : ∀ b ∈ B, X * (b : Matrix ι ι F) = b * X) : ∃ c : F, X = c • 1 := by
  have hg := commute_of_sup A B hA hB
  have hall : ∀ M : Matrix ι ι F, X * M = M * X := by
    intro M
    have hM : M ∈ Submodule.span F (Set.range fun h : ↥(A ⊔ B) => ((h : GL ι F) : Matrix ι ι F)) := by
      rw [hspan]; trivial
    induction hM using Submodule.span_induction with
    | mem x hx => obtain ⟨g, rfl⟩ := hx; exact hg g g.2
    | zero => simp
    | add x y _ _ hx hy => simp [mul_add, add_mul, hx, hy]
    | smul a x _ hx => simp [hx]
  obtain ⟨c, hc⟩ := Matrix.mem_range_scalar_of_commute_single
    (fun i j _ => (hall (Matrix.single i j 1)).symm)
  exact ⟨c, by rw [← hc]; simp [Matrix.scalar_apply, Matrix.smul_eq_diagonal_mul]⟩

/-- A nonzero subspace stable under `A` and `B` (spanning) is everything. -/
lemma eq_top_of_stable (hspan : SpanTop (A ⊔ B)) (U : Submodule F (ι → F))
    (hA : ∀ a ∈ A, ∀ u ∈ U, (a : Matrix ι ι F).mulVec u ∈ U)
    (hB : ∀ b ∈ B, ∀ u ∈ U, (b : Matrix ι ι F).mulVec u ∈ U) (hU : U ≠ ⊥) : U = ⊤ := by
  let P : Subgroup (GL ι F) :=
    { carrier := {g | (∀ u ∈ U, (g : Matrix ι ι F).mulVec u ∈ U) ∧
        ∀ u ∈ U, ((g⁻¹ : GL ι F) : Matrix ι ι F).mulVec u ∈ U}
      mul_mem' := fun {a b} ha hb => by
        refine ⟨fun u hu => ?_, fun u hu => ?_⟩
        · rw [Units.val_mul, ← Matrix.mulVec_mulVec]; exact ha.1 _ (hb.1 u hu)
        · rw [_root_.mul_inv_rev, Units.val_mul, ← Matrix.mulVec_mulVec]; exact hb.2 _ (ha.2 u hu)
      one_mem' := by simp
      inv_mem' := fun {a} ha => ⟨ha.2, by simpa using ha.1⟩ }
  have hAP : A ≤ P := fun a ha => ⟨hA a ha, hA _ (A.inv_mem ha)⟩
  have hBP : B ≤ P := fun a ha => ⟨hB a ha, hB _ (B.inv_mem ha)⟩
  have hM : ∀ M : Matrix ι ι F, ∀ u ∈ U, M.mulVec u ∈ U := by
    intro M
    have hM : M ∈ Submodule.span F (Set.range fun h : ↥(A ⊔ B) => ((h : GL ι F) : Matrix ι ι F)) := by
      rw [hspan]; trivial
    induction hM using Submodule.span_induction with
    | mem x hx => obtain ⟨g, rfl⟩ := hx; exact (sup_le hAP hBP : A ⊔ B ≤ P) g.2 |>.1
    | zero => intro u hu; simp
    | add x y _ _ hx hy => intro u hu; rw [Matrix.add_mulVec]; exact U.add_mem (hx u hu) (hy u hu)
    | smul a x _ hx => intro u hu; rw [Matrix.smul_mulVec]; exact U.smul_mem a (hx u hu)
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
  obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
    by_contra h; push Not at h; exact hw0 (funext h)
  rw [eq_top_iff]
  intro v _
  have hv : v = ∑ i, v i • (Pi.single i (1 : F) : ι → F) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  rw [hv]
  refine U.sum_mem fun i _ => ?_
  have := hM ((w j)⁻¹ • Matrix.single i j (v i)) w hw
  convert this using 1
  ext k
  simp only [Matrix.smul_mulVec, Matrix.single_mulVec, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  by_cases hk : k = i
  · subst hk; simp [hj] <;> field_simp
  · simp [hk]

lemma comm_genAlg {x : Matrix ι ι F} (hx : ∀ b ∈ B, x * (b : Matrix ι ι F) = b * x) :
    ∀ t ∈ genAlg B, (Matrix.toLinAlgEquiv' x : Module.End F (ι → F)) * t =
      t * Matrix.toLinAlgEquiv' x := by
  have hle : genAlg B ≤ Subalgebra.centralizer F
      ({(Matrix.toLinAlgEquiv' : Matrix ι ι F ≃ₐ[F] _) x} : Set (Module.End F (ι → F))) := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨h, rfl⟩
    rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
    rintro _ rfl
    have := hx h h.2
    have h2 := congrArg (Matrix.toLinAlgEquiv' : Matrix ι ι F ≃ₐ[F] _) this
    simpa [map_mul] using h2
  intro t ht
  exact ((Subalgebra.mem_centralizer_iff F).1 (hle ht) _ rfl)

/-- Multiplication by an element of `GL` commuting with `B`, as a `genAlg B`-linear equivalence. -/
noncomputable def commEquiv (x : GL ι F) (hx : ∀ b ∈ B, (x : Matrix ι ι F) * b = b * x) :
    (ι → F) ≃ₗ[genAlg B] (ι → F) where
  toFun v := Matrix.toLinAlgEquiv' (x : Matrix ι ι F) v
  invFun v := Matrix.toLinAlgEquiv' ((x⁻¹ : GL ι F) : Matrix ι ι F) v
  map_add' := map_add _
  map_smul' t v := by
    have h := LinearMap.congr_fun (comm_genAlg B hx t t.2) v
    simpa [Subalgebra.smul_def] using h
  left_inv v := by
    have : (Matrix.toLinAlgEquiv' ((x⁻¹ : GL ι F) : Matrix ι ι F) : Module.End F (ι → F)) *
        Matrix.toLinAlgEquiv' (x : Matrix ι ι F) = 1 := by
      rw [← map_mul]; simp
    simpa using LinearMap.congr_fun this v
  right_inv v := by
    have : (Matrix.toLinAlgEquiv' (x : Matrix ι ι F) : Module.End F (ι → F)) *
        Matrix.toLinAlgEquiv' ((x⁻¹ : GL ι F) : Matrix ι ι F) = 1 := by
      rw [← map_mul]; simp
    simpa using LinearMap.congr_fun this v

/-- A module generated by its atoms is semisimple. -/
theorem isSemisimpleModule_of_sSup_atoms {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (h : sSup {m : Submodule R M | IsAtom m} = ⊤) : IsSemisimpleModule R M := by
  refine sSup_simples_eq_top_iff_isSemisimpleModule.1 ?_
  rw [← h]
  congr 1
  ext m
  exact isSimpleModule_iff_isAtom

/-- `F^ι` is a semisimple module over the algebra generated by `B`. -/
theorem isSemisimpleModule_genAlg_of_sup [Finite F] [Nonempty ι]
    (hc : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) (hspan : SpanTop (A ⊔ B)) :
    IsSemisimpleModule (genAlg B) (ι → F) := by
  classical
  haveI : Module.Finite (genAlg B) (ι → F) := Module.Finite.of_restrictScalars_finite F _ _
  haveI : IsArtinian F (ι → F) := inferInstance
  haveI : IsArtinian (genAlg B) (ι → F) := isArtinian_of_tower F inferInstance
  have hcm : ∀ a ∈ A, ∀ b ∈ B, (a : Matrix ι ι F) * b = b * a := fun a ha b hb => by
    simpa using congrArg (fun g : GL ι F => (g : Matrix ι ι F)) (hc a ha b hb)
  have hne : (⊤ : Submodule (genAlg B) (ι → F)) ≠ ⊥ := by
    intro h
    have := (Submodule.eq_bot_iff _).1 h (Pi.single (Classical.arbitrary ι) 1) trivial
    have h2 := congrFun this (Classical.arbitrary ι)
    simp at h2
  obtain ⟨W0, hW0, -⟩ := (eq_bot_or_exists_atom_le (⊤ : Submodule (genAlg B) (ι → F))).resolve_left hne
  set S : Set (Submodule (genAlg B) (ι → F)) := {m | IsAtom m} with hS
  set U := sSup S with hUdef
  have hW0S : W0 ∈ S := hW0
  have hW0U : W0 ≤ U := le_sSup hW0S
  have hUne : U ≠ ⊥ := fun h => hW0.1 (le_bot_iff.1 (h ▸ hW0U))
  have hAst : ∀ a ∈ A, ∀ u ∈ U, (a : Matrix ι ι F).mulVec u ∈ U := by
    intro a ha u hu
    let e := commEquiv B (a : GL ι F) (hcm a ha)
    have hle : Submodule.map (e : (ι → F) →ₗ[genAlg B] (ι → F)) U ≤ U := by
      have : (Submodule.orderIsoMapComap e) U = Submodule.map (e : (ι → F) →ₗ[genAlg B] (ι → F)) U := rfl
      rw [← this, hUdef, OrderIso.map_sSup]
      refine iSup₂_le fun m hm => le_sSup ?_
      have h1 : IsAtom m := hm
      exact (Submodule.orderIsoMapComap e).isAtom_iff m |>.2 h1
    have := hle ⟨u, hu, rfl⟩
    simpa [e, commEquiv] using this
  have hBst : ∀ b ∈ B, ∀ u ∈ U, (b : Matrix ι ι F).mulVec u ∈ U := by
    intro b hb u hu
    have hmem : Matrix.toLinAlgEquiv' (b : Matrix ι ι F) ∈ genAlg B :=
      Algebra.subset_adjoin ⟨⟨b, hb⟩, rfl⟩
    have := U.smul_mem (⟨_, hmem⟩ : genAlg B) hu
    simpa [Subalgebra.smul_def] using this
  have htop : (U.restrictScalars F) = ⊤ :=
    eq_top_of_stable A B hspan _ hAst hBst (fun h => hUne (by
      rw [Submodule.eq_bot_iff] at h ⊢; exact h))
  have : U = ⊤ := by
    rw [eq_top_iff]; intro v _
    have : v ∈ U.restrictScalars F := by rw [htop]; trivial
    exact this
  exact isSemisimpleModule_of_sSup_atoms this

end Aux

/-- The centraliser of `B` is `ρ(M_a(F))` for an algebra homomorphism `ρ`; it contains `A` and
`B` commutes with it. -/
theorem exists_commutant_matrix [Finite F] [Nonempty ι] (A B : Subgroup (GL ι F))
    (hc : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) (hspan : SpanTop (A ⊔ B)) :
    ∃ (a : ℕ) (ρ : Matrix (Fin a) (Fin a) F →ₐ[F] Matrix ι ι F),
      (∀ x ∈ A, ((x : GL ι F) : Matrix ι ι F) ∈ ρ.range) ∧
      (∀ m, ∀ y ∈ B, ρ m * ((y : GL ι F) : Matrix ι ι F) = ((y : GL ι F) : Matrix ι ι F) * ρ m) := by
  classical
  haveI := Fintype.ofFinite F
  have hcm : ∀ a ∈ A, ∀ b ∈ B, (a : Matrix ι ι F) * b = b * a := fun a ha b hb => by
    simpa using congrArg (fun g : GL ι F => (g : Matrix ι ι F)) (hc a ha b hb)
  have hAC : ∀ a ∈ A, ((a : GL ι F) : Matrix ι ι F) ∈ commutant B := fun a ha b hb =>
    hcm a ha b hb
  haveI : IsSemisimpleRing (commutant B) := by
    haveI := isSemisimpleModule_genAlg_of_sup A B hc hspan
    haveI : Module.Finite (genAlg B) (ι → F) := Module.Finite.of_restrictScalars_finite F _ _
    haveI := IsSemisimpleRing.moduleEnd (genAlg B) (ι → F)
    exact (commutantEndEquiv B).toRingEquiv.symm.isSemisimpleRing
  have hZ : ∀ z ∈ commutant B, (∀ Y ∈ commutant B, Y * z = z * Y) → ∃ c : F, z = c • 1 :=
    fun z hz hzc => scalar_of_commute_sup A B hspan
      (fun a ha => (hzc _ (hAC a ha)).symm) (fun b hb => hz b hb)
  haveI : Nonempty (commutant B) := ⟨0⟩
  haveI : Nontrivial (commutant B) := ⟨⟨0, 1, fun h => by
    have := congrArg (fun m : commutant B => m.1 (Classical.arbitrary ι) (Classical.arbitrary ι)) h
    simp at this⟩⟩
  haveI : Algebra.IsCentral F (commutant B) := ⟨fun z hz => by
    rw [Subalgebra.mem_center_iff] at hz
    obtain ⟨c, hc⟩ := hZ z.1 z.2 fun Y hY => congrArg Subtype.val (hz ⟨Y, hY⟩)
    refine Algebra.mem_bot.2 ⟨c, Subtype.ext ?_⟩
    simp [hc, Algebra.algebraMap_eq_smul_one]⟩
  haveI : IsSimpleRing (commutant B) :=
    isSimpleRing_of_semisimple_central_idem _ fun e he hee => by
      obtain ⟨c, hc⟩ := hZ e.1 e.2 fun Y hY => (congrArg Subtype.val (he ⟨Y, hY⟩)).symm
      have h2 : (c * c) • (1 : Matrix ι ι F) = c • 1 := by
        have := congrArg Subtype.val hee
        change e.1 * e.1 = e.1 at this
        rw [hc] at this
        simpa [Matrix.smul_mul, Matrix.mul_smul, smul_smul] using this
      have h3 : c * c = c := by
        have := congrFun (congrFun h2 (Classical.arbitrary ι)) (Classical.arbitrary ι)
        simpa using this
      have h4 : c * (c - 1) = 0 := by rw [mul_sub, mul_one, h3, sub_self]
      rcases mul_eq_zero.1 h4 with h0 | h1
      · left; exact Subtype.ext (by simp [hc, h0])
      · right; exact Subtype.ext (by simp [hc, sub_eq_zero.1 h1])
  obtain ⟨k, k', -, ⟨e⟩, -⟩ := matrix_structure_of_central_simple (commutant B)
  refine ⟨k, (commutant B).val.comp e.symm.toAlgHom, ?_, ?_⟩
  · intro x hx
    exact ⟨e ⟨_, hAC x hx⟩, by simp⟩
  · intro m y hy
    exact (e.symm m).2 y hy

end NikolovSegal.MS.Forms.AbsIrr
