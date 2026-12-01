module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.AbsIrr.TensorSplitAux
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.ClassS.ClassSDefs
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification

/-! # `tensor_class_count`: helpers (Kronecker products of matrices, similarity calculus)

Helpers for `tensor_class_count` (node 10, B4, of `BLUEPRINT-AbsIrr.md`) and for the glue lemmas of
`tensor_split` (`TensorSplitGlue.lean`).

* The indexed Kronecker product `tccKron g = ⊗ⱼ gⱼ` of a family of square matrices on
  `∀ j, Fin (n j)`, its multiplicativity (`tccKron_mul`, `tccKron_one`) and the identification of
  the factor embedding `tensorEmbed n i M` with `tccKron (update 1 i M)` (`tcc_tensorEmbed_eq`).
* Conjugation by `⊗ gⱼ` (`tccConj`) and its effect on the tensor subgroup (`tcc_sim_tensorSub`).
* Permutation matrices `tccPermP`, `tccPermQ` of a bijection `ι ≃ κ` and the reindexing formula
  `tcc_reindex`.
* Similarity calculus: `tcc_sim_conj`, `tcc_sim_of_isTensorOf`, `tcc_glClass_conj`.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms.AbsIrr

open Matrix

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {F : Type} [Field F]

/-- Two subgroups similar to the same subgroup are `GL ι F`-conjugate. -/
theorem tcc_sim_conj {D r : Subgroup (GL ι F)} {T : Subgroup (GL κ F)}
    (hD : Sim D T) (hr : Sim r T) :
    ∃ g : GL ι F, r.map (MulAut.conj g).toMonoidHom = D := by
  obtain ⟨P1, Q1, h1, h2, rfl⟩ := hD
  obtain ⟨P2, Q2, h1', h2', rfl⟩ := hr
  refine ⟨⟨Q1 * P2, Q2 * P1, ?_, ?_⟩, ?_⟩
  · calc Q1 * P2 * (Q2 * P1) = Q1 * (P2 * Q2) * P1 := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h1', Matrix.mul_one, h2]
  · calc Q2 * P1 * (Q1 * P2) = Q2 * (P1 * Q1) * P2 := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h1, Matrix.mul_one, h2']
  · rw [Subgroup.map_map]
    congr 1
    ext y : 1
    apply Units.ext
    simp only [MonoidHom.comp_apply, simHom_apply_val, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      Units.val_mul, Matrix.mul_assoc]
    change Q1 * (P2 * (Q2 * (_ * (P2 * (Q2 * P1))))) = Q1 * (_ * P1)
    rw [← Matrix.mul_assoc P2 Q2, h1', Matrix.one_mul, ← Matrix.mul_assoc P2 Q2 P1, h1',
      Matrix.one_mul]


section Kron

variable {k : ℕ} {n : Fin k → ℕ}

/-- The Kronecker product `⊗ⱼ gⱼ` of a family of square matrices. -/
def tccKron (g : ∀ j, Matrix (Fin (n j)) (Fin (n j)) F) :
    Matrix (∀ j, Fin (n j)) (∀ j, Fin (n j)) F :=
  Matrix.of fun x y => ∏ j, g j (x j) (y j)

/-- The Kronecker product of families is multiplicative: `(⊗ gⱼ) * (⊗ hⱼ) = ⊗ (gⱼ * hⱼ)`. -/
theorem tccKron_mul (g h : ∀ j, Matrix (Fin (n j)) (Fin (n j)) F) :
    tccKron g * tccKron h = tccKron (fun j => g j * h j) := by
  ext x z
  simp only [tccKron, Matrix.mul_apply, Matrix.of_apply]
  simp_rw [← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum]

/-- The Kronecker product of identity matrices is the identity. -/
theorem tccKron_one : tccKron (fun j => (1 : Matrix (Fin (n j)) (Fin (n j)) F)) = 1 := by
  ext x y
  simp only [tccKron, Matrix.of_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 h
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-- The embedding of the `i`-th tensor factor `tensorEmbed n i M` is the Kronecker product of the family that is `M` at `i` and `1` elsewhere. -/
theorem tcc_tensorEmbed_eq (i : Fin k) (M : Matrix (Fin (n i)) (Fin (n i)) F) :
    tensorEmbed n i M = tccKron (Function.update (fun j => (1 : Matrix (Fin (n j)) (Fin (n j)) F)) i M) := by
  classical
  ext x y
  simp only [tensorEmbed, tccKron, Matrix.of_apply]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  · simp
  · refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), Matrix.one_apply]

/-- `⊗ gⱼ` times `⊗ gⱼ⁻¹` is the identity (for `gⱼ` invertible). -/
theorem tccKron_mul_inv (g : ∀ j, GL (Fin (n j)) F) :
    (tccKron fun j => (g j).val) * tccKron (fun j => ((g j)⁻¹ : GL (Fin (n j)) F).val) = 1 := by
  rw [tccKron_mul]; simp [tccKron_one]

/-- `⊗ gⱼ⁻¹` times `⊗ gⱼ` is the identity (for `gⱼ` invertible). -/
theorem tccKron_inv_mul (g : ∀ j, GL (Fin (n j)) F) :
    (tccKron fun j => ((g j)⁻¹ : GL (Fin (n j)) F).val) * tccKron (fun j => (g j).val) = 1 := by
  rw [tccKron_mul]; simp [tccKron_one]

/-- Conjugation by the Kronecker product of `g`. -/
noncomputable def tccConj (g : ∀ j, GL (Fin (n j)) F) :
    GL (∀ j, Fin (n j)) F →* GL (∀ j, Fin (n j)) F :=
  simHom (tccKron fun j => ((g j)⁻¹ : GL (Fin (n j)) F).val) (tccKron fun j => (g j).val)
    (tccKron_inv_mul g) (tccKron_mul_inv g)


/-- Conjugating the embedded factor `tensorEmbed n i M` by `⊗ gⱼ` gives `tensorEmbed n i (gᵢ M gᵢ⁻¹)`. -/
theorem tccConj_embed (g : ∀ j, GL (Fin (n j)) F) (i : Fin k) (M : Matrix (Fin (n i)) (Fin (n i)) F) :
    (tccKron fun j => (g j).val) * tensorEmbed n i M * (tccKron fun j => ((g j)⁻¹ : GL (Fin (n j)) F).val)
      = tensorEmbed n i ((g i).val * M * ((g i)⁻¹ : GL (Fin (n i)) F).val) := by
  classical
  rw [tcc_tensorEmbed_eq, tcc_tensorEmbed_eq, tccKron_mul, tccKron_mul]
  congr 1
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [Function.update_of_ne h]

/-- One inclusion of the conjugation of tensor subgroups. -/
theorem tcc_map_le (g : ∀ j, GL (Fin (n j)) F)
    {Q Q' : ∀ i, Subgroup (Matrix.SpecialLinearGroup (Fin (n i)) F)}
    (h : ∀ i, ∀ s ∈ Q i, ∃ s' ∈ Q' i,
      (s' : Matrix (Fin (n i)) (Fin (n i)) F) = (g i).val * s * ((g i)⁻¹ : GL (Fin (n i)) F).val) :
    (tensorSub n Q).map (tccConj g) ≤ tensorSub n Q' := by
  rw [tensorSub, MonoidHom.map_closure, Subgroup.closure_le]
  rintro _ ⟨y, ⟨i, s, hs, hy⟩, rfl⟩
  obtain ⟨s', hs', he⟩ := h i s hs
  refine Subgroup.subset_closure ⟨i, s', hs', ?_⟩
  rw [he, ← tccConj_embed g i, ← hy]
  exact simHom_apply_val _ _ _ _ y

/-- Conjugating a family of subgroups of `SL` factorwise conjugates the tensor product by the
Kronecker product. -/
theorem tcc_sim_tensorSub (g : ∀ j, GL (Fin (n j)) F)
    {Q Q' : ∀ i, Subgroup (Matrix.SpecialLinearGroup (Fin (n i)) F)}
    (hA : ∀ i, ∀ s ∈ Q i, ∃ s' ∈ Q' i,
      (s' : Matrix (Fin (n i)) (Fin (n i)) F) = (g i).val * s * ((g i)⁻¹ : GL (Fin (n i)) F).val)
    (hB : ∀ i, ∀ s' ∈ Q' i, ∃ s ∈ Q i,
      (s' : Matrix (Fin (n i)) (Fin (n i)) F) = (g i).val * s * ((g i)⁻¹ : GL (Fin (n i)) F).val) :
    Sim (tensorSub n Q') (tensorSub n Q) := by
  have hB' : ∀ i, ∀ s' ∈ Q' i, ∃ s ∈ Q i,
      (s : Matrix (Fin (n i)) (Fin (n i)) F) =
        ((g i)⁻¹ : GL (Fin (n i)) F).val * s' * (((g i)⁻¹)⁻¹ : GL (Fin (n i)) F).val := by
    intro i s' hs'
    obtain ⟨s, hs, he⟩ := hB i s' hs'
    refine ⟨s, hs, ?_⟩
    rw [he]
    simp [Matrix.mul_assoc]
  have h1 := tcc_map_le g hA
  have h2 := tcc_map_le (fun j => (g j)⁻¹) hB'
  refine ⟨tccKron fun j => ((g j)⁻¹ : GL (Fin (n j)) F).val, tccKron fun j => (g j).val,
    tccKron_inv_mul g, tccKron_mul_inv g, le_antisymm ?_ ?_⟩
  · intro x hx
    have hx' : (tccConj fun j => (g j)⁻¹) x ∈ tensorSub n Q := h2 ⟨x, hx, rfl⟩
    refine ⟨_, hx', ?_⟩
    apply Units.ext
    simp only [tccConj, simHom_apply_val, inv_inv, Matrix.mul_assoc]
    rw [tccKron_mul_inv, Matrix.mul_one, ← Matrix.mul_assoc, tccKron_mul_inv, Matrix.one_mul]
  · rintro _ ⟨y, hy, rfl⟩
    exact h1 ⟨y, hy, rfl⟩

end Kron


section Perm

/-- The permutation matrix of `e : ι ≃ κ`, as a `κ × ι` matrix. -/
def tccPermP (F : Type) [Field F] (e : ι ≃ κ) : Matrix κ ι F := Matrix.of fun c i => if i = e.symm c then 1 else 0

/-- The transpose permutation matrix, as an `ι × κ` matrix. -/
def tccPermQ (F : Type) [Field F] (e : ι ≃ κ) : Matrix ι κ F := Matrix.of fun i c => if i = e.symm c then 1 else 0

/-- The permutation matrices of a bijection satisfy `tccPermP * tccPermQ = 1`. -/
theorem tccPermP_mul (F : Type) [Field F] (e : ι ≃ κ) : tccPermP F e * tccPermQ F e = 1 := by
  ext c d
  simp only [Matrix.mul_apply, tccPermP, tccPermQ, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (e.symm c)]
  · simp [Equiv.symm_apply_eq]
  · intro b _ hb; simp [hb]
  · simp

/-- The permutation matrices of a bijection satisfy `tccPermQ * tccPermP = 1`. -/
theorem tccPermQ_mul (F : Type) [Field F] (e : ι ≃ κ) : tccPermQ F e * tccPermP F e = 1 := by
  ext i j
  simp only [Matrix.mul_apply, tccPermP, tccPermQ, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (e i)]
  · by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h]
  · intro b _ hb
    by_cases h : i = e.symm b
    · exact absurd (by rw [h]; simp) hb
    · simp [h]
  · simp

/-- Left multiplication by `tccPermP e` reindexes the rows: `(tccPermP e * M) c j = M (e.symm c) j`. -/
theorem tccPermP_mul_apply (e : ι ≃ κ) {α : Type} (M : Matrix ι α F) (c : κ) (j : α) :
    (tccPermP F e * M) c j = M (e.symm c) j := by
  simp [Matrix.mul_apply, tccPermP]

/-- Right multiplication by `tccPermQ e` reindexes the columns: `(M * tccPermQ e) i d = M i (e.symm d)`. -/
theorem mul_tccPermQ_apply (e : ι ≃ κ) {α : Type} (M : Matrix α ι F) (i : α) (d : κ) :
    (M * tccPermQ F e) i d = M i (e.symm d) := by
  simp [Matrix.mul_apply, tccPermQ]

/-- Reindexing a square matrix along a bijection `e` is conjugation by the permutation matrices: `reindex e e M = tccPermP e * M * tccPermQ e`. -/
theorem tcc_reindex (e : ι ≃ κ) (M : Matrix ι ι F) :
    Matrix.reindex e e M = tccPermP F e * M * tccPermQ F e := by
  ext c d
  rw [mul_tccPermQ_apply, tccPermP_mul_apply]
  rfl

/-- `IsTensorOf` gives a similarity to the tensor subgroup. -/
theorem tcc_sim_of_isTensorOf {k : ℕ} {n : Fin k → ℕ}
    {Q : ∀ i, Subgroup (Matrix.SpecialLinearGroup (Fin (n i)) F)} {D : Subgroup (GL ι F)}
    (h : IsTensorOf D n Q) : Sim D (tensorSub n Q) := by
  obtain ⟨e, g, hD⟩ := h
  have hgg : (g : Matrix ι ι F) * ((g⁻¹ : GL ι F) : Matrix ι ι F) = 1 := Units.mul_inv g
  have hgg' : ((g⁻¹ : GL ι F) : Matrix ι ι F) * g = 1 := Units.inv_mul g
  have hPQ := tccPermP_mul F e
  have hQP := tccPermQ_mul F e
  have a1 : ∀ {α : Type} (Z : Matrix ι α F), (g : Matrix ι ι F) * (((g⁻¹ : GL ι F) : Matrix ι ι F) * Z) = Z := by
    intro α Z; rw [← Matrix.mul_assoc, hgg, Matrix.one_mul]
  have a2 : ∀ {α : Type} (Z : Matrix ι α F), ((g⁻¹ : GL ι F) : Matrix ι ι F) * ((g : Matrix ι ι F) * Z) = Z := by
    intro α Z; rw [← Matrix.mul_assoc, hgg', Matrix.one_mul]
  have a3 : ∀ Z : Matrix (∀ j, Fin (n j)) ι F, tccPermP F e * (tccPermQ F e * Z) = Z := by
    intro Z; rw [← Matrix.mul_assoc, hPQ, Matrix.one_mul]
  have a4 : ∀ Z : Matrix ι ι F, tccPermQ F e * (tccPermP F e * Z) = Z := by
    intro Z; rw [← Matrix.mul_assoc, hQP, Matrix.one_mul]
  refine ⟨tccPermP F e * g.val, (g⁻¹ : GL ι F).val * tccPermQ F e, ?_, ?_, ?_⟩
  · simp only [Matrix.mul_assoc, a1, hPQ]
  · simp only [Matrix.mul_assoc, a4, hgg']
  · ext x : 1
    rw [hD x, Subgroup.mem_map]
    constructor
    · rintro ⟨y, hy, hxy⟩
      refine ⟨y, hy, Units.ext ?_⟩
      rw [simHom_apply_val, ← hxy, tcc_reindex]
      simp only [Units.val_mul, Matrix.mul_assoc, a1, a2, a3, a4, hgg, hgg', hPQ, hQP, Matrix.mul_one,
        Matrix.one_mul]
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y, hy, ?_⟩
      rw [tcc_reindex]
      simp only [Units.val_mul, simHom_apply_val]
      simp only [Matrix.mul_assoc, a1, a2, a3, a4, hgg, hgg', hPQ, hQP, Matrix.mul_one,
        Matrix.one_mul]

end Perm


section Class

open RandomGeneration RandomGeneration.ClassS RandomGeneration.AschLinS
open scoped Pointwise

/-- Equal `GL`-classes: the two subgroups of `SL` are conjugate by one element of `GL`. -/
theorem tcc_glClass_conj {m : ℕ} {T T' : Subgroup (Matrix.SpecialLinearGroup (Fin m) F)}
    (h : glClass T = glClass T') :
    ∃ g : GL (Fin m) F,
      (∀ s ∈ T, ∃ s' ∈ T', (s' : Matrix (Fin m) (Fin m) F) = g.val * s * (g⁻¹ : GL (Fin m) F).val) ∧
      (∀ s' ∈ T', ∃ s ∈ T, (s' : Matrix (Fin m) (Fin m) F) = g.val * s * (g⁻¹ : GL (Fin m) F).val) := by
  have h1 : MulAction.orbitRel (ConjAct (GL (Fin m) F)) (Subgroup (GL (Fin m) F))
      (T.map Matrix.SpecialLinearGroup.toGL) (T'.map Matrix.SpecialLinearGroup.toGL) :=
    Quotient.exact h
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at h1
  obtain ⟨c, hc⟩ := h1
  obtain ⟨u, hu⟩ : ∃ u : GL (Fin m) F, u = ConjAct.ofConjAct c := ⟨_, rfl⟩
  have key : ∀ x : GL (Fin m) F, ∀ y : GL (Fin m) F, c • y = x → y = u⁻¹ * x * u := by
    intro x y hxy
    rw [ConjAct.smul_def, ← hu] at hxy
    rw [← hxy]; group
  refine ⟨u⁻¹, ?_, ?_⟩
  · intro s hs
    have hs1 : (Matrix.SpecialLinearGroup.toGL s : GL (Fin m) F) ∈ c • T'.map Matrix.SpecialLinearGroup.toGL := by
      rw [hc]; exact ⟨s, hs, rfl⟩
    obtain ⟨b, ⟨s', hs', rfl⟩, hb⟩ := Subgroup.mem_smul_pointwise_iff_exists _ _ _ |>.1 hs1
    refine ⟨s', hs', ?_⟩
    have := congrArg Units.val (key _ _ hb)
    simpa [Units.val_mul] using this
  · intro s' hs'
    have hs1 : c • (Matrix.SpecialLinearGroup.toGL s' : GL (Fin m) F) ∈
        c • T'.map Matrix.SpecialLinearGroup.toGL := Subgroup.smul_mem_pointwise_smul _ _ _ ⟨s', hs', rfl⟩
    rw [hc] at hs1
    obtain ⟨s, hs, hse⟩ := hs1
    refine ⟨s, hs, ?_⟩
    have := congrArg Units.val (key _ _ hse.symm)
    simpa [Units.val_mul] using this

end Class

end NikolovSegal.MS.Forms.AbsIrr
