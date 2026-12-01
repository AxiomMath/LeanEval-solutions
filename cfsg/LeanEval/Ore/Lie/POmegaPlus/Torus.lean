module

public import LeanEval.Ore.Lie.POmegaPlus.Normalizes

/-!
# The split torus of `Ω⁺_{2n}(K)`

`torus t = diag(t₁,…,tₙ,t₁⁻¹,…,tₙ⁻¹)`, and the criterion `torus t ∈ Ω` when `∏ tᵢ` is a square.
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix

section Diag

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]

/-- The diagonal matrix with unit entries `d`, as an element of `GL`. -/
@[expose] def diagGL (d : ι → Kˣ) : GL ι K where
  val := Matrix.diagonal (fun i => (d i : K))
  inv := Matrix.diagonal (fun i => (((d i)⁻¹ : Kˣ) : K))
  val_inv := by rw [diagonal_mul_diagonal]; simp
  inv_val := by rw [diagonal_mul_diagonal]; simp

theorem coe_diagGL (d : ι → Kˣ) :
    ((diagGL d : GL ι K) : Matrix ι ι K) = Matrix.diagonal (fun i => (d i : K)) := rfl

/-- `diagGL` as a homomorphism. -/
@[expose] def diagHom : (ι → Kˣ) →* GL ι K where
  toFun := diagGL
  map_one' := Units.ext (by simp [coe_diagGL])
  map_mul' d e := Units.ext (by
    simp only [coe_diagGL, Units.val_mul, diagonal_mul_diagonal]
    congr 1)

theorem diagHom_apply (d : ι → Kˣ) : diagHom d = (diagGL d : GL ι K) := rfl

/-- Entries of a conjugate by a diagonal element. -/
theorem diag_conj_apply (d : ι → Kˣ) (A : GL ι K) (a b : ι) :
    ((diagGL d * A * (diagGL d)⁻¹ : GL ι K) : Matrix ι ι K) a b = d a * (A : Matrix ι ι K) a b * ((d b)⁻¹ : Kˣ) := by
  have : (diagGL d : GL ι K)⁻¹ = diagGL d⁻¹ := by
    have := map_inv (diagHom (ι := ι) (K := K)) d
    simpa [diagHom_apply] using this.symm
  rw [this]
  simp [coe_diagGL, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_assoc]

theorem diag_mul_apply (d : ι → Kˣ) (A : GL ι K) (a b : ι) :
    ((diagGL d * A : GL ι K) : Matrix ι ι K) a b = d a * (A : Matrix ι ι K) a b := by
  simp [coe_diagGL, Matrix.diagonal_mul]

theorem mul_diag_apply (d : ι → Kˣ) (A : GL ι K) (a b : ι) :
    ((A * diagGL d : GL ι K) : Matrix ι ι K) a b = (A : Matrix ι ι K) a b * d b := by
  simp [coe_diagGL, Matrix.mul_diagonal]

/-- The permutation matrix `e_b ↦ e_{π⁻¹ b}`, i.e. `(P v) a = v (π a)`. -/
@[expose] def permGL (π : Equiv.Perm ι) : GL ι K where
  val := Matrix.of fun a b => if π a = b then 1 else 0
  inv := Matrix.of fun a b => if π.symm a = b then 1 else 0
  val_inv := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (π a)]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  inv_val := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (π.symm a)]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · simp

theorem permGL_mulVec (π : Equiv.Perm ι) (v : ι → K) :
    Matrix.mulVec ((permGL π : GL ι K) : Matrix ι ι K) v = fun a => v (π a) := by
  ext a
  simp [permGL, Matrix.mulVec, dotProduct, ite_mul]

theorem permGL_mul_diagGL (π : Equiv.Perm ι) (d : ι → Kˣ) :
    (permGL π : GL ι K) * diagGL d = diagGL (d ∘ π) * permGL π := by
  refine Units.ext ?_
  ext a b
  simp only [Units.val_mul, coe_diagGL, Matrix.mul_diagonal, Matrix.diagonal_mul, Function.comp]
  by_cases h : π a = b
  · subst h; simp [permGL]
  · simp [permGL, h]

theorem permGL_conj_diagGL (π : Equiv.Perm ι) (d : ι → Kˣ) :
    (permGL π : GL ι K) * diagGL d * (permGL π)⁻¹ = diagGL (d ∘ π) := by
  rw [permGL_mul_diagGL]; group

end Diag

section Isom

variable {n : ℕ} {K : Type} [Field K]

theorem quadPlus_apply (v : Fin n ⊕ Fin n → K) :
    StatedQuadPlus n K v = ∑ i, v (.inl i) * v (.inr i) := rfl

/-- The group of all isometries of `Q`. -/
@[expose] def isomSub {ι : Type} [Fintype ι] [DecidableEq ι] (Q : (ι → K) → K) :
    Subgroup (GL ι K) where
  carrier := {A | ∀ v : ι → K, Q (Matrix.mulVec (A : Matrix ι ι K) v) = Q v}
  mul_mem' := fun {a b} ha hb v => by
    simp only [Units.val_mul, ← Matrix.mulVec_mulVec]
    rw [ha, hb]
  one_mem' := fun v => by simp
  inv_mem' := fun {a} ha v => by
    have := ha (Matrix.mulVec ((a⁻¹ : GL _ K) : Matrix _ _ K) v)
    rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec] at this
    exact this.symm

theorem mem_isomSub {ι : Type} [Fintype ι] [DecidableEq ι] (Q : (ι → K) → K) (A : GL ι K) :
    A ∈ isomSub Q ↔ ∀ v : ι → K, Q (Matrix.mulVec (A : Matrix ι ι K) v) = Q v := Iff.rfl

theorem isoGrp_eq_isomSub {ι : Type} [Fintype ι] [DecidableEq ι] (Q : (ι → K) → K) :
    isoGrp Q = isomSub Q := Subgroup.closure_eq (isomSub Q)

theorem statedOmega_le_isomSub {ι : Type} [Fintype ι] [DecidableEq ι] (Q : (ι → K) → K) :
    StatedOmega Q ≤ isomSub Q := by
  rw [statedOmega_eq, Subgroup.commutator_le]
  intro g hg h hh
  rw [isoGrp_eq_isomSub] at hg hh
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hg hh) (Subgroup.inv_mem _ hg))
    (Subgroup.inv_mem _ hh)

theorem mem_isoGrp_of_isom {ι : Type} [Fintype ι] [DecidableEq ι] (Q : (ι → K) → K) {A : GL ι K}
    (h : ∀ v : ι → K, Q (Matrix.mulVec (A : Matrix ι ι K) v) = Q v) : A ∈ isoGrp Q := by
  rw [isoGrp_eq_isomSub]; exact h

/-- `diag(t, t⁻¹)` as a function on the index set. -/
@[expose] def torusFn (t : Fin n → Kˣ) : Fin n ⊕ Fin n → Kˣ := Sum.elim t (fun i => (t i)⁻¹)

/-- The split torus `t ↦ diag(t, t⁻¹)`. -/
@[expose] def torusFnHom : (Fin n → Kˣ) →* (Fin n ⊕ Fin n → Kˣ) where
  toFun := torusFn
  map_one' := by funext x; cases x <;> simp [torusFn]
  map_mul' s t := by funext x; cases x <;> simp [torusFn, mul_inv, mul_comm]

@[expose] def torus : (Fin n → Kˣ) →* GL (Fin n ⊕ Fin n) K :=
  (diagHom : (Fin n ⊕ Fin n → Kˣ) →* GL (Fin n ⊕ Fin n) K).comp torusFnHom

theorem torus_apply (t : Fin n → Kˣ) : torus t = (diagGL (torusFn t) : GL (Fin n ⊕ Fin n) K) := rfl

theorem torus_isom (t : Fin n → Kˣ) : (torus t : GL (Fin n ⊕ Fin n) K) ∈ isoGrp (StatedQuadPlus n K) := by
  refine mem_isoGrp_of_isom _ fun v => ?_
  simp only [torus_apply, coe_diagGL, quadPlus_apply, Matrix.mulVec_diagonal, torusFn,
    Sum.elim_inl, Sum.elim_inr]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := Units.mul_inv (t i)
  calc (t i : K) * v (.inl i) * (((t i)⁻¹ : Kˣ) * v (.inr i))
      = ((t i : K) * ((t i)⁻¹ : Kˣ)) * (v (.inl i) * v (.inr i)) := by ring
    _ = _ := by rw [this, one_mul]

theorem permGL_isom (π : Equiv.Perm (Fin n ⊕ Fin n))
    (hπ : ∀ v : Fin n ⊕ Fin n → K, StatedQuadPlus n K (fun a => v (π a)) = StatedQuadPlus n K v) :
    (permGL π : GL (Fin n ⊕ Fin n) K) ∈ isoGrp (StatedQuadPlus n K) :=
  mem_isoGrp_of_isom _ fun v => by rw [permGL_mulVec]; exact hπ v

/-- If a Q-preserving permutation carries `torusFn t` to `torusFn t'`, then `torus t / torus t'`
lies in `Ω`. -/
theorem torus_div_mem_omega (π : Equiv.Perm (Fin n ⊕ Fin n))
    (hπ : ∀ v : Fin n ⊕ Fin n → K, StatedQuadPlus n K (fun a => v (π a)) = StatedQuadPlus n K v)
    (t t' : Fin n → Kˣ) (h : torusFn t ∘ π = torusFn t') :
    (torus t : GL (Fin n ⊕ Fin n) K) * (torus t')⁻¹ ∈ StatedOmega (StatedQuadPlus n K) := by
  have hc := permGL_conj_diagGL (K := K) π (torusFn t)
  rw [h] at hc
  have hmem := Subgroup.commutator_mem_commutator (torus_isom (K := K) t) (permGL_isom (K := K) π hπ)
  rw [← statedOmega_eq, commutatorElement_def] at hmem
  have e : (torus t : GL (Fin n ⊕ Fin n) K) * permGL π * (torus t)⁻¹ * (permGL π)⁻¹ =
      torus t * (torus t')⁻¹ := by
    rw [torus_apply t', ← hc, torus_apply]
    group
  rwa [e] at hmem

theorem quad_sumCongr (τ : Equiv.Perm (Fin n)) (v : Fin n ⊕ Fin n → K) :
    StatedQuadPlus n K (fun a => v ((Equiv.sumCongr τ τ) a)) = StatedQuadPlus n K v := by
  simp only [quadPlus_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr]
  exact Equiv.sum_comp τ (fun i => v (.inl i) * v (.inr i))

theorem quad_sumComm (v : Fin n ⊕ Fin n → K) :
    StatedQuadPlus n K (fun a => v ((Equiv.sumComm (Fin n) (Fin n)) a)) = StatedQuadPlus n K v := by
  simp only [quadPlus_apply, Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- `torus (e_i(s) · e_j(s⁻¹)) ∈ Ω`. -/
theorem torus_swap_mem (i j : Fin n) (s : Kˣ) :
    (torus (Pi.mulSingle i s * Pi.mulSingle j s⁻¹) : GL (Fin n ⊕ Fin n) K) ∈
      StatedOmega (StatedQuadPlus n K) := by
  have hc : (Pi.mulSingle i s : Fin n → Kˣ) ∘ Equiv.swap i j = Pi.mulSingle j s := by
    rw [Pi.mulSingle_comp_equiv]; simp
  have h := torus_div_mem_omega (K := K) (Equiv.sumCongr (Equiv.swap i j) (Equiv.swap i j))
    (quad_sumCongr _) (Pi.mulSingle i s) (Pi.mulSingle j s) (by
      funext x
      cases x with
      | inl a =>
        simp only [torusFn, Function.comp, Equiv.sumCongr_apply, Sum.map_inl, Sum.elim_inl]
        exact congrFun hc a
      | inr a =>
        simp only [torusFn, Function.comp, Equiv.sumCongr_apply, Sum.map_inr, Sum.elim_inr]
        congr 1
        exact congrFun hc a)
  simpa only [map_mul, Pi.mulSingle_inv, map_inv] using h

/-- `torus (e_i(r²)) ∈ Ω`. -/
theorem torus_sq_mem (i : Fin n) (r : Kˣ) :
    (torus (Pi.mulSingle i (r * r)) : GL (Fin n ⊕ Fin n) K) ∈ StatedOmega (StatedQuadPlus n K) := by
  have h := torus_div_mem_omega (K := K) (Equiv.sumComm (Fin n) (Fin n)) quad_sumComm
    (Pi.mulSingle i r) (Pi.mulSingle i r)⁻¹ (by
      funext x
      cases x with
      | inl a => simp [torusFn, Pi.inv_apply]
      | inr a => simp [torusFn, Pi.inv_apply])
  rw [map_inv, inv_inv, ← map_mul, ← Pi.mulSingle_mul] at h
  exact h

/-- **Torus elements with square determinant-product lie in `Ω`.** -/
theorem torus_mem_omega (hn : 2 ≤ n) (t : Fin n → Kˣ) (ht : IsSquare (∏ i, t i)) :
    (torus t : GL (Fin n ⊕ Fin n) K) ∈ StatedOmega (StatedQuadPlus n K) := by
  let T : Subgroup (Fin n → Kˣ) := (StatedOmega (StatedQuadPlus n K)).comap torus
  have hT : ∀ s, s ∈ T ↔ (torus s : GL (Fin n ⊕ Fin n) K) ∈ StatedOmega (StatedQuadPlus n K) :=
    fun s => Iff.rfl
  let i0 : Fin n := ⟨0, by omega⟩
  obtain ⟨r, hr⟩ := ht
  have hdecomp : t = (∏ i, (Pi.mulSingle i (t i) * Pi.mulSingle i0 (t i)⁻¹ : Fin n → Kˣ)) *
      Pi.mulSingle i0 (r * r) := by
    rw [← hr, Finset.prod_mul_distrib, Finset.univ_prod_mulSingle]
    have : ∏ i, (Pi.mulSingle i0 (t i)⁻¹ : Fin n → Kˣ) = Pi.mulSingle i0 (∏ i, t i)⁻¹ := by
      have := map_prod (MonoidHom.mulSingle (fun _ : Fin n => Kˣ) i0) (fun i => (t i)⁻¹) Finset.univ
      simpa [Finset.prod_inv_distrib] using this.symm
    rw [this, mul_assoc, ← Pi.mulSingle_mul, inv_mul_cancel, Pi.mulSingle_one, mul_one]
  rw [hdecomp, ← hT]
  refine T.mul_mem (T.prod_mem fun i _ => ?_) ((hT _).2 (torus_sq_mem i0 r))
  by_cases hi : i = i0
  · subst hi
    rw [← Pi.mulSingle_mul, mul_inv_cancel, Pi.mulSingle_one]
    exact T.one_mem
  · exact (hT _).2 (torus_swap_mem i i0 (t i))

end Isom

end CFSG.LeanEval.Ore
