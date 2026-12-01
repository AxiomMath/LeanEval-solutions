module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.AbsIrr.Defs

/-!
# Absolutely irreducible subgroups: counting non-conjugate absolutely irreducible representations

Auxiliary file for node 2 (`orbits_iso_le_card`, A4) of `BLUEPRINT-AbsIrr.md` (§1), used by
`OrbitsIsoLeCard.lean`.  Adapted from `ClassSN3.lean` of the random generation development
(Schur, Jacobson density, trace
characters): pairwise non-`GL_n(k)`-conjugate homomorphisms `Γ → GL_n(k)` whose images span
`M_n(k)` number at most `k(Γ)`, the number of conjugacy classes of `Γ`.  Works over any field.

Contents:
* `HomConj`, `AbsIrrHom`, `homConjSetoid`: conjugacy of spanning representations;
* section `Schur`: Schur's lemma for matrix representations (`schur_intertwiner`,
  `scalar_of_commute`);
* section `Density`: for pairwise non-conjugate spanning `ρ i`, the map `k[Γ] → ∏ M_n(k)` is
  surjective (`exists_coeff_eq`), via the semisimple module `sumRep ρ` and `end_block`
  (Jacobson density);
* section `Count`: pairwise non-conjugate representations number at most `k(Γ)`, via characters
  and linear independence of the trace functions on conjugacy classes
  (`card_le_classNumber_of_pairwise`, `finite_and_card_le`).

Literature: Schur's lemma; Jacobson density theorem; Isaacs, *Character Theory of Finite Groups*,
Ch. 2 (characters of non-equivalent absolutely irreducible representations are linearly
independent) and Frobenius-Schur counting.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms.AbsIrr.OrbitsIso

/-- Two homomorphisms are `GL_n(k)`-conjugate. -/
def HomConj {Γ : Type*} [Group Γ] {n : ℕ} {k : Type*} [Field k] (ρ ρ' : Γ →* GL (Fin n) k) :
    Prop :=
  ∃ g : GL (Fin n) k, ∀ x, g * ρ x * g⁻¹ = ρ' x

/-- Homomorphisms `Γ → GL_n(k)` whose images span `M_n(k)`. -/
def AbsIrrHom (Γ : Type*) [Group Γ] (n : ℕ) (k : Type*) [Field k] : Set (Γ →* GL (Fin n) k) :=
  {ρ | Submodule.span k (Set.range fun g => ((ρ g : GL (Fin n) k) : Matrix (Fin n) (Fin n) k)) = ⊤}

/-- Conjugacy of such homomorphisms is an equivalence relation. -/
def homConjSetoid (Γ : Type*) [Group Γ] (n : ℕ) (k : Type*) [Field k] :
    Setoid (AbsIrrHom Γ n k) where
  r a b := HomConj a.1 b.1
  iseqv :=
    ⟨fun a => ⟨1, fun x => by simp⟩,
     fun {a b} ⟨g, hg⟩ => ⟨g⁻¹, fun x => by rw [← hg x]; group⟩,
     fun {a b c} ⟨g, hg⟩ ⟨h, hh⟩ => ⟨h * g, fun x => by rw [← hh x, ← hg x]; group⟩⟩

section Schur

variable {Γ : Type*} [Group Γ] {n : ℕ} {k : Type*} [Field k]

/-- Any vector is the image of a nonzero vector under some matrix. -/
theorem exists_mulVec_eq {v : Fin n → k} (hv : v ≠ 0) (w : Fin n → k) :
    ∃ M : Matrix (Fin n) (Fin n) k, M.mulVec v = w := by
  obtain ⟨a, ha⟩ : ∃ a, v a ≠ 0 := by
    by_contra h
    exact hv (funext fun i => by_contra fun hi => h ⟨i, hi⟩)
  refine ⟨Matrix.of fun i j => if j = a then w i * (v a)⁻¹ else 0, ?_⟩
  ext i
  simp [Matrix.mulVec, dotProduct, ha]

/-- If `ρ`-invariant elements are closed under the matrices `ρ g`, they are closed under every
matrix, when the images span. -/
theorem mulVec_mem_of_span {ρ : Γ →* GL (Fin n) k}
    (hρ : Submodule.span k (Set.range fun g => ((ρ g : GL (Fin n) k) : Matrix (Fin n) (Fin n) k))
      = ⊤) (W : Submodule k (Fin n → k)) (hW : ∀ g, ∀ w ∈ W, (ρ g : Matrix (Fin n) (Fin n) k).mulVec w ∈ W)
    (M : Matrix (Fin n) (Fin n) k) {w : Fin n → k} (hw : w ∈ W) : M.mulVec w ∈ W := by
  have hM : M ∈ Submodule.span k (Set.range fun g => ((ρ g : GL (Fin n) k) : Matrix (Fin n) (Fin n) k)) := by
    rw [hρ]; trivial
  induction hM using Submodule.span_induction with
  | mem x hx => obtain ⟨g, rfl⟩ := hx; exact hW g w hw
  | zero => simp
  | add x y _ _ hx hy => simpa [Matrix.add_mulVec] using W.add_mem hx hy
  | smul a x _ hx => simpa [Matrix.smul_mulVec] using W.smul_mem a hx

/-- Invariant subspaces of an absolutely irreducible representation are trivial. -/
theorem invariant_subspace_trivial {ρ : Γ →* GL (Fin n) k}
    (hρ : Submodule.span k (Set.range fun g => ((ρ g : GL (Fin n) k) : Matrix (Fin n) (Fin n) k))
      = ⊤) (W : Submodule k (Fin n → k))
    (hW : ∀ g, ∀ w ∈ W, (ρ g : Matrix (Fin n) (Fin n) k).mulVec w ∈ W) : W = ⊥ ∨ W = ⊤ := by
  by_cases h : W = ⊥
  · exact Or.inl h
  right
  obtain ⟨v, hvW, hv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  rw [eq_top_iff]
  intro w _
  obtain ⟨M, hM⟩ := exists_mulVec_eq hv w
  exact hM ▸ mulVec_mem_of_span hρ W hW M hvW

/-- **Schur's lemma** for absolutely irreducible matrix representations: an intertwiner is zero
or an invertible matrix. -/
theorem schur_intertwiner {ρ ρ' : Γ →* GL (Fin n) k}
    (hρ : Submodule.span k (Set.range fun g => ((ρ g : GL (Fin n) k) : Matrix (Fin n) (Fin n) k))
      = ⊤) (T : Matrix (Fin n) (Fin n) k)
    (hT : ∀ g, T * (ρ g : Matrix (Fin n) (Fin n) k) = (ρ' g : Matrix (Fin n) (Fin n) k) * T) :
    T = 0 ∨ IsUnit T := by
  let W : Submodule k (Fin n → k) := LinearMap.ker (Matrix.mulVecLin T)
  have hW : ∀ g, ∀ w ∈ W, (ρ g : Matrix (Fin n) (Fin n) k).mulVec w ∈ W := by
    intro g w hw
    simp only [W, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw ⊢
    rw [Matrix.mulVec_mulVec, hT, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_zero]
  rcases invariant_subspace_trivial hρ W hW with h | h
  · right
    rw [← Matrix.mulVec_injective_iff_isUnit]
    exact (LinearMap.ker_eq_bot.mp h)
  · left
    ext i j
    have := (LinearMap.mem_ker.mp (h ▸ Submodule.mem_top : Pi.single j (1 : k) ∈ W))
    have := congrFun this i
    simpa [Matrix.mulVec_single_one] using this

/-- A matrix commuting with an absolutely irreducible representation is scalar. -/
theorem scalar_of_commute {ρ : Γ →* GL (Fin n) k}
    (hρ : Submodule.span k (Set.range fun g => ((ρ g : GL (Fin n) k) : Matrix (Fin n) (Fin n) k))
      = ⊤) (T : Matrix (Fin n) (Fin n) k)
    (hT : ∀ g, T * (ρ g : Matrix (Fin n) (Fin n) k) = (ρ g : Matrix (Fin n) (Fin n) k) * T) :
    ∃ c : k, T = c • 1 := by
  have hall : ∀ M : Matrix (Fin n) (Fin n) k, T * M = M * T := by
    intro M
    have hM : M ∈ Submodule.span k (Set.range fun g => ((ρ g : GL (Fin n) k) : Matrix (Fin n) (Fin n) k)) := by
      rw [hρ]; trivial
    induction hM using Submodule.span_induction with
    | mem x hx => obtain ⟨g, rfl⟩ := hx; exact hT g
    | zero => simp
    | add x y _ _ hx hy => simp [mul_add, add_mul, hx, hy]
    | smul a x _ hx => simp [hx]
  obtain ⟨c, hc⟩ := Matrix.mem_range_scalar_of_commute_single
    (fun i j _ => (hall (Matrix.single i j 1)).symm)
  exact ⟨c, by rw [← hc]; simp [Matrix.scalar_apply, Matrix.smul_eq_diagonal_mul]⟩

end Schur

section Density

open Module

variable {Γ : Type*} [Group Γ] [Fintype Γ] {n m : ℕ} {k : Type*} [Field k]

/-- The direct sum of the matrix representations `ρ i`, as a `k`-linear representation on
`Fin m → Fin n → k`. -/
noncomputable def sumRep (ρ : Fin m → (Γ →* GL (Fin n) k)) :
    Representation k Γ (Fin m → Fin n → k) where
  toFun g := LinearMap.pi fun i =>
    (Matrix.mulVecLin (ρ i g : Matrix (Fin n) (Fin n) k)).comp (LinearMap.proj i)
  map_one' := LinearMap.ext fun v => funext fun i => by simp
  map_mul' g h := LinearMap.ext fun v => funext fun i => by simp [Matrix.mulVec_mulVec]

/-- The `i`-th component of an element of the module of `sumRep ρ`. -/
noncomputable def comp (ρ : Fin m → (Γ →* GL (Fin n) k)) (v : (sumRep ρ).asModule) (i : Fin m) : Fin n → k :=
  (sumRep ρ).asModuleEquiv v i

/-- Two elements of the module of `sumRep ρ` with equal components are equal. -/
theorem comp_ext {ρ : Fin m → (Γ →* GL (Fin n) k)} {v w : (sumRep ρ).asModule}
    (h : ∀ i, comp ρ v i = comp ρ w i) : v = w :=
  (sumRep ρ).asModuleEquiv.injective (funext h)

/-- The `i`-th component of `r • v` is `(∑ g, r g • ρ i g)` applied to the `i`-th component of `v`. -/
theorem sumRep_smul_apply (ρ : Fin m → (Γ →* GL (Fin n) k)) (r : MonoidAlgebra k Γ)
    (v : (sumRep ρ).asModule) (i : Fin m) :
    comp ρ (r • v) i = (∑ g, r.coeff g • (ρ i g : Matrix (Fin n) (Fin n) k)).mulVec (comp ρ v i) := by
  show (Representation.asAlgebraHom (sumRep ρ) r) v i = _
  rw [Representation.asAlgebraHom_def, MonoidAlgebra.lift_apply, Finsupp.sum_fintype _ _ (by simp)]
  have h : ∀ w : Fin m → Fin n → k, (∑ g, r.coeff g • sumRep ρ g) w i =
      (∑ g, r.coeff g • (ρ i g : Matrix (Fin n) (Fin n) k)).mulVec (w i) := by
    intro w
    simp [LinearMap.sum_apply, Finset.sum_apply, sumRep, Matrix.sum_mulVec, Matrix.smul_mulVec]
  exact h v

/-- The group element `g` acts on the `i`-th component through the matrix `ρ i g`. -/
theorem sumRep_single_smul_apply (ρ : Fin m → (Γ →* GL (Fin n) k)) (g : Γ)
    (v : (sumRep ρ).asModule) (i : Fin m) :
    comp ρ (MonoidAlgebra.single g (1 : k) • v) i =
      (ρ i g : Matrix (Fin n) (Fin n) k).mulVec (comp ρ v i) := by
  classical
  rw [sumRep_smul_apply]
  simp [MonoidAlgebra.coeff_single, Finsupp.single_apply, ite_smul]

/-- The `i`-th block submodule. -/
noncomputable def blockSub (ρ : Fin m → (Γ →* GL (Fin n) k)) (i : Fin m) :
    Submodule (MonoidAlgebra k Γ) (sumRep ρ).asModule where
  carrier := {v | ∀ j, j ≠ i → comp ρ v j = 0}
  add_mem' := fun {a b} ha hb j hj => by
    have : comp ρ (a + b) j = comp ρ a j + comp ρ b j := rfl
    rw [this, ha j hj, hb j hj, add_zero]
  zero_mem' := fun j _ => rfl
  smul_mem' := fun r v hv j hj => by
    rw [sumRep_smul_apply, hv j hj, Matrix.mulVec_zero]

/-- Membership in `blockSub ρ i`: all components other than the `i`-th vanish. -/
theorem mem_blockSub {ρ : Fin m → (Γ →* GL (Fin n) k)} {i : Fin m} {v : (sumRep ρ).asModule} :
    v ∈ blockSub ρ i ↔ ∀ j, j ≠ i → comp ρ v j = 0 := Iff.rfl

/-- The element of the module with only component `i` nonzero. -/
noncomputable def inj (ρ : Fin m → (Γ →* GL (Fin n) k)) (i : Fin m) (x : Fin n → k) :
    (sumRep ρ).asModule :=
  (sumRep ρ).asModuleEquiv.symm (Pi.single i x)

/-- The `j`-th component of `inj ρ i x` is `x` if `j = i` and `0` otherwise. -/
theorem comp_inj (ρ : Fin m → (Γ →* GL (Fin n) k)) (i j : Fin m) (x : Fin n → k) :
    comp ρ (inj ρ i x) j = if j = i then x else 0 := by
  by_cases h : j = i
  · subst h; simp [comp, inj]
  · simp [comp, inj, Pi.single_apply, h]

/-- Every element of the module is the sum of its block components `inj ρ i (comp ρ v i)`. -/
theorem eq_sum_inj (ρ : Fin m → (Γ →* GL (Fin n) k)) (v : (sumRep ρ).asModule) :
    v = ∑ i, inj ρ i (comp ρ v i) := by
  refine comp_ext fun j => ?_
  have : comp ρ (∑ i, inj ρ i (comp ρ v i)) j = ∑ i, comp ρ (inj ρ i (comp ρ v i)) j := by
    show (sumRep ρ).asModuleEquiv (∑ i, inj ρ i (comp ρ v i)) j = _
    rw [map_sum, Finset.sum_apply]
    rfl
  rw [this, Finset.sum_eq_single j (fun i _ hij => by simp [comp_inj, Ne.symm hij]) (by simp)]
  simp [comp_inj]

/-- If every `ρ i` has spanning image and `n > 0`, each block `blockSub ρ i` is a simple
`k[Γ]`-module. -/
theorem isSimpleModule_blockSub (ρ : Fin m → (Γ →* GL (Fin n) k))
    (habs : ∀ i, Submodule.span k (Set.range fun g => ((ρ i g : GL (Fin n) k) :
      Matrix (Fin n) (Fin n) k)) = ⊤) (hn : 0 < n) (i : Fin m) :
    IsSimpleModule (MonoidAlgebra k Γ) (blockSub ρ i) := by
  rw [isSimpleModule_iff_isAtom]
  refine ⟨?_, fun N hN => ?_⟩
  · intro hbot
    have : inj ρ i (Pi.single ⟨0, hn⟩ (1 : k)) ∈ blockSub ρ i := by
      intro j hj
      simp [comp_inj, hj]
    rw [hbot] at this
    have h2 := congrFun (congrArg (comp ρ · i) ((Submodule.mem_bot _).mp this)) ⟨0, hn⟩
    simp [comp_inj] at h2
    have h3 : comp ρ 0 i ⟨0, hn⟩ = 0 := rfl
    rw [h3] at h2
    exact one_ne_zero h2
  · by_contra hN0
    obtain ⟨v, hvN, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN0
    have hvB : v ∈ blockSub ρ i := hN.le hvN
    have hvi : comp ρ v i ≠ 0 := by
      intro h
      apply hv0
      refine comp_ext fun j => ?_
      by_cases hj : j = i
      · subst hj; exact h
      · exact hvB j hj
    refine (hN.2 : ¬ blockSub ρ i ≤ N) fun w hw => ?_
    obtain ⟨M, hM⟩ := exists_mulVec_eq hvi (comp ρ w i)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp
      ((habs i).symm ▸ Submodule.mem_top : M ∈ Submodule.span k _)
    have : (MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm c)) • v = w := by
      refine comp_ext fun j => ?_
      rw [sumRep_smul_apply]
      by_cases hj : j = i
      · subst hj
        simp only [MonoidAlgebra.coeff_ofCoeff, Finsupp.equivFunOnFinite_symm_apply_apply, hc]
        exact hM
      · rw [hvB j hj, Matrix.mulVec_zero, hw j hj]
    rw [← this]
    exact N.smul_mem _ hvN

/-- The module of `sumRep ρ` is semisimple (a direct sum of the simple blocks) when every `ρ i`
has spanning image and `n > 0`. -/
theorem isSemisimpleModule_sumRep (ρ : Fin m → (Γ →* GL (Fin n) k))
    (habs : ∀ i, Submodule.span k (Set.range fun g => ((ρ i g : GL (Fin n) k) :
      Matrix (Fin n) (Fin n) k)) = ⊤) (hn : 0 < n) :
    IsSemisimpleModule (MonoidAlgebra k Γ) (sumRep ρ).asModule := by
  haveI := isSimpleModule_blockSub ρ habs hn
  refine isSemisimpleModule_of_isSemisimpleModule_submodule' (p := blockSub ρ)
    (fun i => inferInstance) ?_
  rw [eq_top_iff]
  intro v _
  have hv := eq_sum_inj ρ v
  rw [hv]
  refine Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i ?_
  intro j hj
  simp [comp_inj, hj]


/-- `inj ρ j` is additive. -/
theorem inj_add (ρ : Fin m → (Γ →* GL (Fin n) k)) (j : Fin m) (x y : Fin n → k) :
    inj ρ j (x + y) = inj ρ j x + inj ρ j y := by
  refine comp_ext fun l => ?_
  simp only [comp_inj]
  show _ = comp ρ (inj ρ j x) l + comp ρ (inj ρ j y) l
  simp only [comp_inj]
  split_ifs <;> simp

/-- `inj ρ j` commutes with scalar multiplication. -/
theorem inj_smul (ρ : Fin m → (Γ →* GL (Fin n) k)) (j : Fin m) (a : k) (x : Fin n → k) :
    inj ρ j (a • x) = a • inj ρ j x := by
  refine comp_ext fun l => ?_
  simp only [comp_inj]
  show _ = a • comp ρ (inj ρ j x) l
  simp only [comp_inj]
  split_ifs <;> simp

/-- `inj ρ j` is `Γ`-equivariant: `inj (ρ j g x) = g • inj x`. -/
theorem inj_equivariant (ρ : Fin m → (Γ →* GL (Fin n) k)) (j : Fin m) (g : Γ) (x : Fin n → k) :
    inj ρ j ((ρ j g : Matrix (Fin n) (Fin n) k).mulVec x) =
      MonoidAlgebra.single g (1 : k) • inj ρ j x := by
  refine comp_ext fun l => ?_
  rw [sumRep_single_smul_apply]
  simp only [comp_inj]
  split_ifs with h
  · subst h; rfl
  · simp

/-- An endomorphism of the module of `sumRep ρ` is block scalar, if the `ρ i` are pairwise
non-conjugate absolutely irreducible. -/
theorem end_block (ρ : Fin m → (Γ →* GL (Fin n) k))
    (habs : ∀ i, Submodule.span k (Set.range fun g => ((ρ i g : GL (Fin n) k) :
      Matrix (Fin n) (Fin n) k)) = ⊤)
    (hne : ∀ i j, i ≠ j → ¬ HomConj (ρ i) (ρ j))
    (h : Module.End (MonoidAlgebra k Γ) (sumRep ρ).asModule) :
    ∃ c : Fin m → k, ∀ v i, comp ρ (h v) i = c i • comp ρ v i := by
  let e := (sumRep ρ).asModuleEquiv
  let L : Fin m → Fin m → (Fin n → k) →ₗ[k] (Fin n → k) := fun i j =>
    (LinearMap.proj i ∘ₗ e.toLinearMap) ∘ₗ (h.restrictScalars k) ∘ₗ e.symm.toLinearMap ∘ₗ
      LinearMap.single k (fun _ => Fin n → k) j
  have hL : ∀ i j x, L i j x = comp ρ (h (inj ρ j x)) i := fun i j x => rfl
  let T : Fin m → Fin m → Matrix (Fin n) (Fin n) k := fun i j => LinearMap.toMatrix' (L i j)
  have hT : ∀ i j x, (T i j).mulVec x = L i j x := fun i j x => by
    simp [T, LinearMap.toMatrix'_mulVec]
  have hTeq : ∀ i j g, T i j * (ρ j g : Matrix (Fin n) (Fin n) k) =
      (ρ i g : Matrix (Fin n) (Fin n) k) * T i j := by
    intro i j g
    apply Matrix.toLin'.injective
    refine LinearMap.ext fun x => ?_
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hT, hT, hL, hL, inj_equivariant, map_smul, sumRep_single_smul_apply]
  have hzero : ∀ i j, i ≠ j → T i j = 0 := by
    intro i j hij
    rcases schur_intertwiner (habs j) (T i j) (hTeq i j) with h0 | hu
    · exact h0
    · exfalso
      refine hne j i (Ne.symm hij) ⟨hu.unit, fun x => ?_⟩
      rw [mul_inv_eq_iff_eq_mul]
      apply Units.ext
      simpa using hTeq i j x
  have hsc : ∀ i, ∃ c : k, T i i = c • 1 := fun i =>
    scalar_of_commute (habs i) (T i i) (hTeq i i)
  choose c hc using hsc
  refine ⟨c, fun v i => ?_⟩
  conv_lhs => rw [eq_sum_inj ρ v]
  have : comp ρ (h (∑ j, inj ρ j (comp ρ v j))) i = ∑ j, L i j (comp ρ v j) := by
    rw [map_sum]
    show (sumRep ρ).asModuleEquiv (∑ j, h (inj ρ j (comp ρ v j))) i = _
    rw [map_sum, Finset.sum_apply]
    rfl
  rw [this, Finset.sum_eq_single i (fun j _ hij => by
      rw [← hT, hzero i j (Ne.symm hij)]; simp) (by simp), ← hT, hc]
  rw [Matrix.smul_mulVec, Matrix.one_mulVec]

/-- **Density.** For pairwise non-conjugate absolutely irreducible `ρ i`, the algebra map
`k[Γ] → ∏ M_n(k)` is surjective. -/
theorem exists_coeff_eq (ρ : Fin m → (Γ →* GL (Fin n) k))
    (habs : ∀ i, Submodule.span k (Set.range fun g => ((ρ i g : GL (Fin n) k) :
      Matrix (Fin n) (Fin n) k)) = ⊤)
    (hne : ∀ i j, i ≠ j → ¬ HomConj (ρ i) (ρ j)) (hn : 0 < n)
    (Ms : Fin m → Matrix (Fin n) (Fin n) k) :
    ∃ c : Γ → k, ∀ i, ∑ g, c g • (ρ i g : Matrix (Fin n) (Fin n) k) = Ms i := by
  classical
  haveI := isSemisimpleModule_sumRep ρ habs hn
  let F : (sumRep ρ).asModule → (sumRep ρ).asModule := fun v =>
    (sumRep ρ).asModuleEquiv.symm (fun i => (Ms i).mulVec (comp ρ v i))
  have hF : ∀ v i, comp ρ (F v) i = (Ms i).mulVec (comp ρ v i) := fun v i => rfl
  let f : Module.End (Module.End (MonoidAlgebra k Γ) (sumRep ρ).asModule) (sumRep ρ).asModule :=
    { toFun := F
      map_add' := fun v w => comp_ext fun i => by
        rw [hF]
        show _ = comp ρ (F v) i + comp ρ (F w) i
        rw [hF, hF]
        exact Matrix.mulVec_add _ _ _
      map_smul' := fun h v => by
        obtain ⟨c, hc⟩ := end_block ρ habs hne h
        refine comp_ext fun i => ?_
        simp only [RingHom.id_apply]
        show comp ρ (F (h v)) i = comp ρ (h (F v)) i
        rw [hF, hc, hc, hF, Matrix.mulVec_smul] }
  let s : Finset (sumRep ρ).asModule :=
    Finset.univ.image (fun p : Fin m × Fin n => inj ρ p.1 (Pi.single p.2 1))
  obtain ⟨r, hr⟩ := jacobson_density f s
  refine ⟨fun g => r.coeff g, fun i => ?_⟩
  refine Matrix.ext fun a b => ?_
  have h1 := hr (inj ρ i (Pi.single b 1)) (Finset.mem_image.mpr ⟨(i, b), Finset.mem_univ _, rfl⟩)
  have h2 := congrArg (fun w => comp ρ w i) h1
  simp only [sumRep_smul_apply] at h2
  have h3 : comp ρ (f (inj ρ i (Pi.single b 1))) i = (Ms i).mulVec (Pi.single b 1) := by
    show comp ρ (F (inj ρ i (Pi.single b 1))) i = _
    rw [hF, comp_inj, if_pos rfl]
  simp only [comp_inj, if_true] at h2
  rw [h3] at h2
  have := congrFun h2 a
  simpa [Matrix.mulVec_single_one] using this.symm

end Density

section Count

variable {Γ : Type*} [Group Γ] [Finite Γ] {n m : ℕ} {k : Type*} [Field k]

/-- The trace of a matrix representation is constant on conjugacy classes. -/
theorem trace_conj_eq (ρ : Γ →* GL (Fin n) k) {a b : Γ} (h : IsConj a b) :
    Matrix.trace (ρ a : Matrix (Fin n) (Fin n) k) = Matrix.trace (ρ b : Matrix (Fin n) (Fin n) k) := by
  obtain ⟨c, hc⟩ := isConj_iff.mp h
  rw [← hc]
  simp only [map_mul, map_inv, Units.val_mul]
  rw [Matrix.trace_mul_comm, ← mul_assoc]
  simp [Matrix.trace_mul_comm]

/-- Pairwise non-conjugate absolutely irreducible representations: at most `k(Γ)`. -/
theorem card_le_classNumber_of_pairwise (ρ : Fin m → (Γ →* GL (Fin n) k))
    (habs : ∀ i, Submodule.span k (Set.range fun g => ((ρ i g : GL (Fin n) k) :
      Matrix (Fin n) (Fin n) k)) = ⊤)
    (hne : ∀ i j, i ≠ j → ¬ HomConj (ρ i) (ρ j)) : m ≤ Nat.card (ConjClasses Γ) := by
  classical
  haveI : Fintype Γ := Fintype.ofFinite Γ
  haveI : Fintype (ConjClasses Γ) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · by_contra hm
    have h2 : 1 < m := by
      have := Fintype.card_pos (α := ConjClasses Γ)
      omega
    refine hne ⟨0, by omega⟩ ⟨1, h2⟩ (by simp [Fin.ext_iff]) ⟨1, fun x => ?_⟩
    exact Subsingleton.elim _ _
  let χ : Fin m → (Γ → k) := fun i g => Matrix.trace (ρ i g : Matrix (Fin n) (Fin n) k)
  have hχ : LinearIndependent k χ := by
    rw [Fintype.linearIndependent_iff]
    intro a ha j
    let E : Matrix (Fin n) (Fin n) k := Matrix.single ⟨0, hn⟩ ⟨0, hn⟩ 1
    have hE : Matrix.trace E = 1 := by simp [E]
    obtain ⟨c, hc⟩ := exists_coeff_eq ρ habs hne hn (fun i => if i = j then E else 0)
    have hsum : ∀ g, ∑ i, a i * Matrix.trace (ρ i g : Matrix (Fin n) (Fin n) k) = 0 := by
      intro g
      have := congrFun ha g
      simpa [χ, Finset.sum_apply] using this
    calc a j = ∑ i, a i * Matrix.trace
          (if i = j then E else 0) := by
          simp [apply_ite Matrix.trace, hE]
      _ = ∑ i, a i * Matrix.trace (∑ g, c g • (ρ i g : Matrix (Fin n) (Fin n) k)) := by
          simp only [hc]
      _ = ∑ g, c g * ∑ i, a i * Matrix.trace (ρ i g : Matrix (Fin n) (Fin n) k) := by
          simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by simp [hsum]
  let χ' : Fin m → (ConjClasses Γ → k) := fun i C =>
    Matrix.trace (ρ i C.out : Matrix (Fin n) (Fin n) k)
  have hcomp : ∀ i, LinearMap.funLeft k k ConjClasses.mk (χ' i) = χ i := by
    intro i
    funext g
    simp only [LinearMap.funLeft_apply, χ', χ]
    exact trace_conj_eq (ρ i) (ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mk g).out_eq)
  have hχ' : LinearIndependent k χ' := by
    refine LinearIndependent.of_comp (LinearMap.funLeft k k ConjClasses.mk) ?_
    convert hχ using 1
    funext i
    exact hcomp i
  simpa using hχ'.fintype_card_le_finrank

/-- An injective family `Fin m → (spanning representations modulo conjugacy)` forces
`m ≤ k(Γ)`. -/
theorem fin_le_classNumber (Γ : Type*) [Group Γ] [Finite Γ] (n : ℕ) (k : Type*) [Field k]
    (e : Fin m → Quotient (homConjSetoid Γ n k)) (he : Function.Injective e) :
    m ≤ Nat.card (ConjClasses Γ) := by
  refine card_le_classNumber_of_pairwise (fun i => (e i).out.1) (fun i => (e i).out.2) ?_
  intro i j hij hconj
  apply hij
  apply he
  rw [← Quotient.out_eq (e i), ← Quotient.out_eq (e j)]
  exact Quotient.sound hconj

end Count

/-- The set of conjugacy classes of spanning representations `Γ → GL_n(k)` is finite, of
cardinality at most the number of conjugacy classes of `Γ`. -/
theorem finite_and_card_le (Γ : Type*) [Group Γ] [Finite Γ] (n : ℕ)
    (k : Type*) [Field k] :
    Finite (Quotient (homConjSetoid Γ n k)) ∧
      Nat.card (Quotient (homConjSetoid Γ n k)) ≤ Nat.card (ConjClasses Γ) := by
  have hfin : Finite (Quotient (homConjSetoid Γ n k)) := by
    by_contra hinf
    haveI : Infinite (Quotient (homConjSetoid Γ n k)) := not_finite_iff_infinite.mp hinf
    have := fin_le_classNumber Γ n k (m := Nat.card (ConjClasses Γ) + 1)
      (fun i => Infinite.natEmbedding _ i.1)
      (fun i j h => Fin.ext ((Infinite.natEmbedding _).injective h))
    omega
  refine ⟨hfin, ?_⟩
  exact fin_le_classNumber Γ n k (m := Nat.card (Quotient (homConjSetoid Γ n k)))
    (fun i => (Finite.equivFin _).symm i) (Equiv.injective _)

end NikolovSegal.MS.Forms.AbsIrr.OrbitsIso
