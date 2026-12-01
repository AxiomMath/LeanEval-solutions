module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.AbsIrr.TensorSplitAux
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.AbsIrr.TensorClassCountAux

/-! # `tensor_split`: glue lemmas for the induction (B3/B4)

Node 9 of `BLUEPRINT-AbsIrr.md`.  Lemmas needed to run the induction on the number `k` of tensor
factors in `tensor_split_aux` (`TensorSplit.lean`), peeling off the first factor:

* `kronLeft_val`, `kronRight_val`, `sim_kron_sup` : transport of similarity through `⊗ 1`, `1 ⊗ `;
* `permP`, `permQ`, `reidx` : reindexing `GL τ F →* GL ι F` along a bijection `τ ≃ ι`;
* `tensorEmbed_mul`, `tensorEmbed_one`, `exists_unit_tensorEmbed` : the factor embeddings of
  `∏ Fin (n i)`;
* `consE` : the bijection `∏ Fin (cons a n' j) ≃ Fin a × ∏ Fin (n' j)` splitting off the first factor,
  with `reidx_embed_zero`, `reidx_embed_succ` describing the embeddings under it;
* `sim_isTensorOf`, `sim_cons_aux`, `sim_cons` : assembly of the tensor subgroup of `(a, n')`.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms.AbsIrr

open Matrix Kronecker RandomGeneration RandomGeneration.ClassS RandomGeneration.AschLinS

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {F : Type} [Field F]


/-- The matrix of `kronLeft α β F y` is `y ⊗ₖ 1` (by definition). -/
theorem kronLeft_val {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (y : GL α F) : ((kronLeft α β F y : GL (α × β) F) : Matrix (α × β) (α × β) F) =
      (y : Matrix α α F) ⊗ₖ (1 : Matrix β β F) := rfl

/-- The matrix of `kronRight α β F y` is `1 ⊗ₖ y` (by definition). -/
theorem kronRight_val {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (y : GL β F) : ((kronRight α β F y : GL (α × β) F) : Matrix (α × β) (α × β) F) =
      (1 : Matrix α α F) ⊗ₖ (y : Matrix β β F) := rfl

/-- Similarity of the second factor transports to `1 ⊗ -`. -/
theorem sim_kron_sup {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] (Q0 : Subgroup (GL α F)) (S : Subgroup (GL γ F))
    (B₀ : Subgroup (GL β F)) (h : Sim B₀ S) :
    Sim (Q0.map (kronLeft α β F) ⊔ B₀.map (kronRight α β F))
      (Q0.map (kronLeft α γ F) ⊔ S.map (kronRight α γ F)) := by
  obtain ⟨P, Q, h1, h2, rfl⟩ := h
  have h1' : ((1 : Matrix α α F) ⊗ₖ P) * ((1 : Matrix α α F) ⊗ₖ Q) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, h1, Matrix.one_kronecker_one]
  have h2' : ((1 : Matrix α α F) ⊗ₖ Q) * ((1 : Matrix α α F) ⊗ₖ P) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, h2, Matrix.one_kronecker_one]
  refine ⟨_, _, h1', h2', ?_⟩
  rw [Subgroup.map_sup, Subgroup.map_map, Subgroup.map_map, Subgroup.map_map]
  congr 1
  · congr 1
    ext x : 1
    apply Units.ext
    simp only [MonoidHom.comp_apply, simHom_apply_val, kronLeft_val]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp [h2]
  · congr 1
    ext x : 1
    apply Units.ext
    simp only [MonoidHom.comp_apply, simHom_apply_val, kronRight_val]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp


section Perm

variable {τ : Type} [Fintype τ] [DecidableEq τ]

/-- The permutation matrix of a bijection `E : τ ≃ ι`, as a `τ × ι` matrix. -/
def permP (E : τ ≃ ι) : Matrix τ ι F := Matrix.of fun x y => if E x = y then 1 else 0

/-- The inverse permutation matrix, `ι × τ`. -/
def permQ (E : τ ≃ ι) : Matrix ι τ F := Matrix.of fun y x => if E x = y then 1 else 0

/-- The permutation matrices of a bijection `E` satisfy `permP E * permQ E = 1`. -/
theorem permP_mul_permQ (E : τ ≃ ι) : permP (F := F) E * permQ (F := F) E = 1 := by
  ext x x'
  simp only [permP, permQ, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  simp [E.apply_eq_iff_eq]

/-- The permutation matrices of a bijection `E` satisfy `permQ E * permP E = 1`. -/
theorem permQ_mul_permP (E : τ ≃ ι) : permQ (F := F) E * permP (F := F) E = 1 := by
  ext y y'
  simp only [permP, permQ, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (E.symm y)]
  · simp
  · intro b _ hb
    have : E b ≠ y := fun h => hb (by rw [← h]; simp)
    simp [this]
  · simp

/-- Reindexing by a bijection as a map `GL τ F →* GL ι F`. -/
noncomputable def reidx (E : τ ≃ ι) : GL τ F →* GL ι F :=
  simHom (permP E) (permQ E) (permP_mul_permQ E) (permQ_mul_permP E)

/-- The entries of the reindexed matrix are `(reidx E M) y y' = M (E⁻¹ y) (E⁻¹ y')`. -/
theorem reidx_val (E : τ ≃ ι) (M : GL τ F) (y y' : ι) :
    ((reidx E M : GL ι F) : Matrix ι ι F) y y' = (M : Matrix τ τ F) (E.symm y) (E.symm y') := by
  simp only [reidx, simHom_apply_val, permP, permQ, Matrix.mul_apply, Matrix.of_apply]
  simp [Equiv.apply_eq_iff_eq_symm_apply, Finset.sum_ite_eq, mul_ite, ite_mul]

end Perm


section Cons

variable {k : ℕ} {n : Fin k → ℕ}

/-- `tensorEmbed n i` is multiplicative: `tensorEmbed M * tensorEmbed N = tensorEmbed (M * N)`. -/
theorem tensorEmbed_mul (i : Fin k) (M N : Matrix (Fin (n i)) (Fin (n i)) F) :
    tensorEmbed n i M * tensorEmbed n i N = tensorEmbed n i (M * N) := by
  classical
  rw [tcc_tensorEmbed_eq, tcc_tensorEmbed_eq, tcc_tensorEmbed_eq, tccKron_mul]
  congr 1
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [Function.update_of_ne h]

/-- `tensorEmbed n i` sends the identity matrix to the identity. -/
theorem tensorEmbed_one (i : Fin k) : tensorEmbed n i (1 : Matrix (Fin (n i)) (Fin (n i)) F) = 1 := by
  classical
  rw [tcc_tensorEmbed_eq, ← tccKron_one]
  congr 1
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [Function.update_of_ne h]

/-- Every generator `tensorEmbed n i s` (`s ∈ SL`) is the matrix of a unit. -/
theorem exists_unit_tensorEmbed (i : Fin k) (s : Matrix.SpecialLinearGroup (Fin (n i)) F) :
    ∃ g : GL (∀ j, Fin (n j)) F, (g : Matrix _ _ F) = tensorEmbed n i (s : Matrix _ _ F) := by
  refine ⟨⟨tensorEmbed n i (s : Matrix _ _ F), tensorEmbed n i ((s⁻¹ : Matrix.SpecialLinearGroup _ F) : Matrix _ _ F),
    ?_, ?_⟩, rfl⟩
  · rw [tensorEmbed_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, tensorEmbed_one]
  · rw [tensorEmbed_mul, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, tensorEmbed_one]

end Cons

section ConsE

variable {a k : ℕ} (n' : Fin k → ℕ)

/-- Splitting off the first tensor factor. -/
def consE : (∀ j : Fin (k + 1), Fin ((Fin.cons a n' : Fin (k + 1) → ℕ) j)) ≃
    Fin a × (∀ j : Fin k, Fin (n' j)) :=
  { toFun := fun x => (x 0, fun j => x j.succ)
    invFun := fun p => Fin.cons (α := fun j : Fin (k + 1) => Fin ((Fin.cons a n' : Fin (k + 1) → ℕ) j)) p.1 p.2
    left_inv := fun x => Fin.cons_self_tail x
    right_inv := fun p => Prod.ext (Fin.cons_zero (α := fun j : Fin (k + 1) => Fin ((Fin.cons a n' : Fin (k + 1) → ℕ) j)) p.1 p.2)
      (funext fun j => Fin.cons_succ (α := fun j : Fin (k + 1) => Fin ((Fin.cons a n' : Fin (k + 1) → ℕ) j)) p.1 p.2 j) }

/-- The inverse of `consE n'` sends `(u, v)` to a tuple whose `0`-th coordinate is `u`. -/
theorem consE_symm_zero (u : Fin a) (v : ∀ j : Fin k, Fin (n' j)) : (consE n').symm (u, v) 0 = u := by
  simp only [consE, Equiv.coe_fn_symm_mk]
  exact Fin.cons_zero (α := fun j : Fin (k + 1) => Fin ((Fin.cons a n' : Fin (k + 1) → ℕ) j)) u v

/-- The inverse of `consE n'` sends `(u, v)` to a tuple whose `(j+1)`-st coordinate is `v j`. -/
theorem consE_symm_succ (u : Fin a) (v : ∀ j : Fin k, Fin (n' j)) (j : Fin k) :
    (consE n').symm (u, v) j.succ = v j := by
  simp only [consE, Equiv.coe_fn_symm_mk]
  exact Fin.cons_succ (α := fun j : Fin (k + 1) => Fin ((Fin.cons a n' : Fin (k + 1) → ℕ) j)) u v j

end ConsE


section ConsEmbed

variable {a k : ℕ} (n' : Fin k → ℕ)

/-- Under `consE`, the embedding of `M` in the `0`-th tensor factor becomes `M ⊗ₖ 1`. -/
theorem reidx_embed_zero (M : Matrix (Fin a) (Fin a) F)
    (g : GL (∀ j : Fin (k + 1), Fin ((Fin.cons a n' : Fin (k + 1) → ℕ) j)) F)
    (hg : (g : Matrix _ _ F) = tensorEmbed (Fin.cons a n' : Fin (k + 1) → ℕ) 0 M) :
    ((reidx (consE n') g : GL (Fin a × ∀ j : Fin k, Fin (n' j)) F) : Matrix _ _ F) =
      M ⊗ₖ (1 : Matrix (∀ j : Fin k, Fin (n' j)) (∀ j : Fin k, Fin (n' j)) F) := by
  classical
  ext ⟨u, v⟩ ⟨u', v'⟩
  have hg' := hg.trans (tcc_tensorEmbed_eq (n := (Fin.cons a n' : Fin (k + 1) → ℕ)) 0 M)
  rw [reidx_val, hg']
  simp only [tccKron, Matrix.of_apply, Matrix.kroneckerMap_apply]
  rw [Fin.prod_univ_succ]
  have h1 := congrFun (congrFun (tccKron_one (n := n') (F := F)) v) v'
  simp only [tccKron, Matrix.of_apply] at h1
  show _ = M u u' * (1 : Matrix _ _ F) v v'
  rw [← h1]
  congr 1

/-- Under `consE`, the embedding of `M` in the `(i+1)`-st tensor factor becomes `1 ⊗ₖ tensorEmbed n' i M`. -/
theorem reidx_embed_succ (i : Fin k) (M : Matrix (Fin (n' i)) (Fin (n' i)) F)
    (g : GL (∀ j : Fin (k + 1), Fin ((Fin.cons a n' : Fin (k + 1) → ℕ) j)) F)
    (hg : (g : Matrix _ _ F) = tensorEmbed (Fin.cons a n' : Fin (k + 1) → ℕ) i.succ M) :
    ((reidx (consE n') g : GL (Fin a × ∀ j : Fin k, Fin (n' j)) F) : Matrix _ _ F) =
      (1 : Matrix (Fin a) (Fin a) F) ⊗ₖ tensorEmbed n' i M := by
  classical
  ext ⟨u, v⟩ ⟨u', v'⟩
  have hg' := hg.trans (tcc_tensorEmbed_eq (n := (Fin.cons a n' : Fin (k + 1) → ℕ)) i.succ M)
  rw [reidx_val, hg', tcc_tensorEmbed_eq]
  simp only [tccKron, Matrix.of_apply, Matrix.kroneckerMap_apply]
  rw [Fin.prod_univ_succ]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h : j = i
  · subst h
    simp only [consE_symm_succ, Function.update_self]
    exact congrFun (congrFun (Function.update_self (β := fun x : Fin (k + 1) => Matrix (Fin ((Fin.cons a n' : Fin (k + 1) → ℕ) x)) (Fin ((Fin.cons a n' : Fin (k + 1) → ℕ) x)) F) j.succ M (fun j => 1)) (v j)) (v' j)
  · simp only [consE_symm_succ, Function.update_of_ne h]
    exact congrFun (congrFun (Function.update_of_ne (β := fun x : Fin (k + 1) => Matrix (Fin ((Fin.cons a n' : Fin (k + 1) → ℕ) x)) (Fin ((Fin.cons a n' : Fin (k + 1) → ℕ) x)) F) ((Fin.succ_inj).not.2 h) M (fun j => 1)) (v j)) (v' j)

end ConsEmbed

/-- Similarity to a tensor subgroup gives `IsTensorOf` (choose a bijection `ι ≃ ∏ Fin (n i)`). -/
theorem sim_isTensorOf {k : ℕ} (D : Subgroup (GL ι F)) (n : Fin k → ℕ)
    (Q : ∀ i, Subgroup (Matrix.SpecialLinearGroup (Fin (n i)) F))
    (h : Sim D (tensorSub n Q)) : IsTensorOf D n Q := by
  obtain ⟨P, Q', h1, h2, hD⟩ := h
  have hcard : Fintype.card ι = Fintype.card (∀ j, Fin (n j)) := by
    let L : (ι → F) ≃ₗ[F] ((∀ j, Fin (n j)) → F) :=
      LinearEquiv.ofLinear P.mulVecLin Q'.mulVecLin
        (LinearMap.ext fun v => by
          simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h1,
            Matrix.one_mulVec, LinearMap.id_apply])
        (LinearMap.ext fun v => by
          simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h2,
            Matrix.one_mulVec, LinearMap.id_apply])
    have := L.finrank_eq
    rwa [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at this
  let e : ι ≃ ∀ j, Fin (n j) := Fintype.equivOfCardEq hcard
  let Pm : Matrix (∀ j, Fin (n j)) ι F := (1 : Matrix ι ι F).submatrix e.symm id
  let Pt : Matrix ι (∀ j, Fin (n j)) F := (1 : Matrix ι ι F).submatrix id e.symm
  have hp1 : Pm * Pt = 1 := by
    ext a b
    simp only [Pm, Pt, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply, id]
    simp [Equiv.symm_apply_eq]
  have hp2 : Pt * Pm = 1 := by
    ext a b
    simp only [Pm, Pt, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply, id]
    simp [Equiv.symm_apply_eq]
  have hre : ∀ z : Matrix ι ι F, Matrix.reindex e e z = Pm * z * Pt := by
    intro z
    ext a b
    simp only [Pm, Pt, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply, id,
      Matrix.reindex_apply]
    have key : ∀ x, (a = e x) = (x = e.symm a) := fun x => by
      rw [eq_iff_iff]
      constructor
      · rintro rfl; simp
      · rintro rfl; simp
    simp [Equiv.symm_apply_eq, ite_mul, mul_ite, key]
  let g : GL ι F := ⟨Pt * P, Q' * Pm, by rw [Matrix.mul_assoc, ← Matrix.mul_assoc P, h1, Matrix.one_mul, hp2],
    by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Pm, hp1, Matrix.one_mul, h2]⟩
  have hkey : ∀ x : GL ι F, Matrix.reindex e e ((g * x * g⁻¹ : GL ι F) : Matrix ι ι F) =
      P * (x : Matrix ι ι F) * Q' := by
    intro x
    rw [hre]
    have : Pm * ((Pt * P) * (x : Matrix ι ι F) * (Q' * Pm)) * Pt =
        (Pm * Pt) * P * (x : Matrix ι ι F) * Q' * (Pm * Pt) := by simp only [Matrix.mul_assoc]
    simpa [g, hp1] using this
  refine ⟨e, g, fun x => ?_⟩
  rw [hD, Subgroup.mem_map]
  simp only [hkey]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y, hy, ?_⟩
    rw [simHom_apply_val]
    have : ∀ M : Matrix (∀ j, Fin (n j)) (∀ j, Fin (n j)) F, P * (Q' * M * P) * Q' = M :=
      fun M => by
        calc P * (Q' * M * P) * Q' = (P * Q') * M * (P * Q') := by simp only [Matrix.mul_assoc]
          _ = M := by rw [h1]; simp
    exact this _
  · rintro ⟨y, hy, hxy⟩
    refine ⟨y, hy, Units.ext ?_⟩
    rw [simHom_apply_val, ← hxy]
    calc Q' * (P * (x : Matrix ι ι F) * Q') * P = (Q' * P) * (x : Matrix ι ι F) * (Q' * P) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [h2]; simp

/-- Assembly of the tensor subgroup of `n = (a, n')`: `A₀ ⊗ 1` together with `1 ⊗ (tensor n')`
is (after reindexing `Fin a × ∏ Fin n'_j ≃ ∏ Fin (cons a n')_j`) `tensorSub (cons a n') ..`. -/
theorem sim_cons_aux {a k : ℕ} (n' : Fin k → ℕ)
    (Q0 : Subgroup (Matrix.SpecialLinearGroup (Fin a) F))
    (Q'' : ∀ i, Subgroup (Matrix.SpecialLinearGroup (Fin (n' i)) F)) :
    Sim ((Q0.map Matrix.SpecialLinearGroup.toGL).map (kronLeft (Fin a) (∀ j : Fin k, Fin (n' j)) F) ⊔
        (tensorSub n' Q'').map (kronRight (Fin a) (∀ j : Fin k, Fin (n' j)) F))
      (tensorSub (Fin.cons a n' : Fin (k + 1) → ℕ)
        (Fin.cons (α := fun i => Subgroup (Matrix.SpecialLinearGroup
          (Fin ((Fin.cons a n' : Fin (k + 1) → ℕ) i)) F)) Q0 Q'')) := by
  refine ⟨permP (consE n'), permQ (consE n'), permP_mul_permQ _, permQ_mul_permP _, ?_⟩
  apply le_antisymm
  · refine sup_le ?_ ?_
    · rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      obtain ⟨g, hg⟩ := exists_unit_tensorEmbed (n := (Fin.cons a n' : Fin (k + 1) → ℕ)) 0
        (s : Matrix.SpecialLinearGroup (Fin a) F)
      refine ⟨g, Subgroup.subset_closure ⟨0, s, hs, hg⟩, ?_⟩
      apply Units.ext
      exact reidx_embed_zero n' _ g hg
    · rw [tensorSub, MonoidHom.map_closure, Subgroup.closure_le]
      rintro _ ⟨g', ⟨i, s, hs, hg'⟩, rfl⟩
      obtain ⟨g, hg⟩ := exists_unit_tensorEmbed (n := (Fin.cons a n' : Fin (k + 1) → ℕ)) i.succ
        (s : Matrix.SpecialLinearGroup (Fin (n' i)) F)
      refine ⟨g, Subgroup.subset_closure ⟨i.succ, s, hs, hg⟩, ?_⟩
      apply Units.ext
      rw [kronRight_val, hg']
      exact reidx_embed_succ n' i _ g hg
  · rw [tensorSub, MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨g, ⟨i, s, hs, hg⟩, rfl⟩
    induction i using Fin.cases with
    | zero =>
      have hs' : s ∈ Q0 := hs
      refine Subgroup.mem_sup_left ⟨Matrix.SpecialLinearGroup.toGL s,
        Subgroup.mem_map_of_mem _ hs', ?_⟩
      apply Units.ext
      rw [kronLeft_val]
      exact (reidx_embed_zero n' _ g hg).symm
    | succ i =>
      have hs' : s ∈ Q'' i := hs
      obtain ⟨g', hg'⟩ := exists_unit_tensorEmbed (n := n') i (s : Matrix.SpecialLinearGroup (Fin (n' i)) F)
      refine Subgroup.mem_sup_right ⟨g', Subgroup.subset_closure ⟨i, s, hs', hg'⟩, ?_⟩
      apply Units.ext
      rw [kronRight_val, hg']
      exact (reidx_embed_succ n' i _ g hg).symm

/-- If `B₀ ≤ GL_b(F)` is similar to the tensor subgroup of `(n', Q'')`, then `Q₀ ⊗ 1` together with `1 ⊗ B₀` is similar to the tensor subgroup of `(a, n')` with factors `(Q₀, Q'')`. -/
theorem sim_cons {a b k : ℕ} (n' : Fin k → ℕ) (Q0 : Subgroup (Matrix.SpecialLinearGroup (Fin a) F))
    (Q'' : ∀ i, Subgroup (Matrix.SpecialLinearGroup (Fin (n' i)) F))
    (B₀ : Subgroup (GL (Fin b) F)) (hB : Sim B₀ (tensorSub n' Q'')) :
    Sim ((Q0.map Matrix.SpecialLinearGroup.toGL).map (kronLeft (Fin a) (Fin b) F) ⊔
        B₀.map (kronRight (Fin a) (Fin b) F))
      (tensorSub (Fin.cons a n' : Fin (k + 1) → ℕ)
        (Fin.cons (α := fun i => Subgroup (Matrix.SpecialLinearGroup
          (Fin ((Fin.cons a n' : Fin (k + 1) → ℕ) i)) F)) Q0 Q'')) := by
  have hY := sim_kron_sup (Q0.map Matrix.SpecialLinearGroup.toGL) (tensorSub n' Q'') B₀ hB
  obtain ⟨P, Q, h1, h2, hD⟩ := hY
  exact sim_trans P Q h1 h2 hD (sim_cons_aux n' Q0 Q'')

end NikolovSegal.MS.Forms.AbsIrr
