module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import LeanEval.Ore.Lie.POmegaMinus.Defs
public import Mathlib.FieldTheory.Finite.Basic

public section
open Polynomial

namespace CFSG.LeanEval.Ore.OmegaMinus.Base

variable {K : Type} [Field K] (b c : K)

/-- The defining quadratic. -/
@[expose] noncomputable def fp : K[X] := X ^ 2 + C b * X + C c

theorem fp_monic : (fp b c).Monic := by unfold fp; monicity!

/-- `F = K[t]/(t²+bt+c)`. -/
abbrev F := AdjoinRoot (fp b c)

@[expose] noncomputable def rt : F b c := AdjoinRoot.root (fp b c)

theorem rt_aeval : rt b c ^ 2 + algebraMap K (F b c) b * rt b c + algebraMap K (F b c) c = 0 := by
  have h : aeval (rt b c) (fp b c) = 0 := by
    unfold rt; rw [AdjoinRoot.aeval_eq]; exact AdjoinRoot.mk_self
  simpa [fp] using h

theorem rt_sq : rt b c ^ 2 = -(algebraMap K (F b c) b) * rt b c - algebraMap K (F b c) c := by
  linear_combination rt_aeval b c

/-- The Galois conjugation. -/
noncomputable def sg : F b c →ₐ[K] F b c :=
  AdjoinRoot.liftAlgHom (fp b c) (Algebra.ofId K (F b c)) (-(algebraMap K (F b c) b) - rt b c) (by
    show aeval _ (fp b c) = 0
    simp only [fp, map_add, map_mul, map_pow, aeval_X, aeval_C]
    linear_combination rt_aeval b c)

theorem sg_rt : sg b c (rt b c) = -(algebraMap K (F b c) b) - rt b c := by
  unfold sg rt; simp

theorem exists_coord (p : F b c) : ∃ a d : K, p = algebraMap K _ a + algebraMap K _ d * rt b c := by
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective p
  have hf : fp b c ≠ 0 := (fp_monic b c).ne_zero
  have hdeg : (g %ₘ fp b c).natDegree ≤ 1 := by
    have : (g %ₘ fp b c).degree < 2 := by
      have := degree_modByMonic_lt g (fp_monic b c)
      have h2 : (fp b c).degree = 2 := by unfold fp; compute_degree!
      rwa [h2] at this
    exact natDegree_le_iff_degree_le.2 (Order.le_of_lt_succ (by exact_mod_cast this))
  refine ⟨(g %ₘ fp b c).coeff 0, (g %ₘ fp b c).coeff 1, ?_⟩
  have e1 : AdjoinRoot.mk (fp b c) g = AdjoinRoot.mk (fp b c) (g %ₘ fp b c) := by
    rw [AdjoinRoot.mk_eq_mk]
    exact ⟨g /ₘ fp b c, by
      have := modByMonic_add_div g (fp b c)
      linear_combination (-1 : K[X]) * this⟩
  rw [e1, eq_X_add_C_of_natDegree_le_one hdeg]
  simp [rt, AdjoinRoot.algebraMap_eq]
  ring

@[simp] theorem sg_alg (s : K) : sg b c (algebraMap K (F b c) s) = algebraMap K (F b c) s :=
  (sg b c).commutes s

@[simp] theorem sg_of (s : K) : sg b c (AdjoinRoot.of (fp b c) s) = AdjoinRoot.of (fp b c) s :=
  (sg b c).commutes s

theorem sg_sg (p : F b c) : sg b c (sg b c p) = p := by
  obtain ⟨a, d, rfl⟩ := exists_coord b c p
  simp only [map_add, map_mul, AlgHom.commutes, sg_rt, map_sub, map_neg]
  ring

theorem fp_natDegree : (fp b c).natDegree = 2 := by unfold fp; compute_degree!

theorem fp_irr (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0) : Irreducible (fp b c) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [fp_natDegree]; simp
  · intro x hx
    apply hbc x
    simpa [fp, IsRoot] using hx

theorem no_root [Fact (Irreducible (fp b c))] (s : K) : s ^ 2 + b * s + c ≠ 0 := by
  intro h
  apply (Fact.out : Irreducible (fp b c)).not_isRoot_of_natDegree_ne_one (by rw [fp_natDegree]; norm_num) (x := s)
  simpa [fp, IsRoot] using h

variable [Fact (Irreducible (fp b c))]

theorem alg_inj : Function.Injective (algebraMap K (F b c)) := (algebraMap K (F b c)).injective

theorem two_rt_ne [Finite K] : algebraMap K (F b c) b + 2 * rt b c ≠ 0 := by
  intro h
  have hr := rt_aeval b c
  by_cases h2 : (2 : K) = 0
  · have h2' : (2 : F b c) = 0 := by
      have := congrArg (algebraMap K (F b c)) h2; simpa only [map_ofNat, map_zero] using this
    have hb : algebraMap K (F b c) b = 0 := by rw [h2'] at h; simpa using h
    have hb' : b = 0 := alg_inj b c (by simpa using hb)
    have : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
    obtain ⟨s, hs⟩ := isSquare_of_charTwo' (R := K) c
    apply no_root b c s
    rw [hb', hs]
    have : (2 : K) * (s * s) = 0 := by rw [h2]; ring
    linear_combination this
  · have h2i : (2 : F b c) ≠ 0 := by
      intro h0; apply h2; apply alg_inj b c; simpa only [map_ofNat, map_zero] using h0
    have : rt b c = algebraMap K (F b c) (-b / 2) := by
      have : (2 : F b c) * rt b c = -algebraMap K (F b c) b := by linear_combination h
      simp only [map_div₀, map_neg, map_ofNat]
      field_simp
      linear_combination this
    apply no_root b c (-b / 2)
    apply alg_inj b c
    rw [this] at hr
    simpa only [map_add, map_mul, map_pow, map_zero] using hr

theorem rt_ne (s : K) : rt b c ≠ algebraMap K (F b c) s := by
  intro h
  apply no_root b c s
  apply alg_inj b c
  have := rt_aeval b c
  rw [h] at this
  simpa only [map_add, map_mul, map_pow, map_zero] using this

theorem coord_unique (a d : K) (h : algebraMap K (F b c) a + algebraMap K (F b c) d * rt b c = 0) :
    a = 0 ∧ d = 0 := by
  by_cases hd : d = 0
  · subst hd; simp at h; exact ⟨alg_inj b c (by simpa using h), rfl⟩
  · exfalso
    apply rt_ne b c (-a / d)
    have hd' : algebraMap K (F b c) d ≠ 0 := by simpa using hd
    simp only [map_div₀, map_neg]
    field_simp
    linear_combination h

theorem sg_fixed [Finite K] (p : F b c) (h : sg b c p = p) : ∃ s : K, p = algebraMap K _ s := by
  obtain ⟨a, d, rfl⟩ := exists_coord b c p
  simp only [map_add, map_mul, AlgHom.commutes, sg_rt, map_sub, map_neg] at h
  by_cases hd : d = 0
  · exact ⟨a, by simp [hd]⟩
  · exfalso
    apply two_rt_ne b c
    have hd' : algebraMap K (F b c) d ≠ 0 := by simpa using hd
    apply mul_left_cancel₀ hd'
    linear_combination (-1 : F b c) * h

open Matrix

/-- coordinates `(z0, z1) ↦ z0 - z1 t`. -/
@[expose] noncomputable def wv (z0 z1 : K) : F b c := algebraMap K _ z0 - algebraMap K _ z1 * rt b c

@[expose] noncomputable def Phi (v : Idx 1 → K) : Matrix (Fin 2) (Fin 2) (F b c) :=
  !![algebraMap K _ (v (.inl 0)), wv b c (v (.inr (.inr 0))) (v (.inr (.inr 1)));
    sg b c (wv b c (v (.inr (.inr 0))) (v (.inr (.inr 1)))), -algebraMap K _ (v (.inr (.inl 0)))]

/-- conjugate transpose -/
@[expose] noncomputable def ct (A : Matrix (Fin 2) (Fin 2) (F b c)) : Matrix (Fin 2) (Fin 2) (F b c) :=
  (A.map (sg b c))ᵀ

@[expose] def Herm (H : Matrix (Fin 2) (Fin 2) (F b c)) : Prop := ct b c H = H

theorem ct_mul (A B : Matrix (Fin 2) (Fin 2) (F b c)) : ct b c (A * B) = ct b c B * ct b c A := by
  unfold ct
  rw [Matrix.map_mul, Matrix.transpose_mul]

theorem ct_ct (A : Matrix (Fin 2) (Fin 2) (F b c)) : ct b c (ct b c A) = A := by
  ext i j; simp [ct, sg_sg]

theorem herm_conj {H : Matrix (Fin 2) (Fin 2) (F b c)} (hH : Herm b c H) (A : Matrix (Fin 2) (Fin 2) (F b c)) :
    Herm b c (A * H * ct b c A) := by
  unfold Herm
  rw [ct_mul, ct_mul, ct_ct, hH, Matrix.mul_assoc]

theorem Phi_herm (v : Idx 1 → K) : Herm b c (Phi b c v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Herm, ct, Phi, sg_sg]

theorem det_Phi (v : Idx 1 → K) : (Phi b c v).det = -algebraMap K (F b c) (Q 1 K b c v) := by
  have hs : sg b c (wv b c (v (.inr (.inr 0))) (v (.inr (.inr 1)))) =
      algebraMap K _ (v (.inr (.inr 0))) - algebraMap K _ (v (.inr (.inr 1))) * (-(algebraMap K (F b c) b) - rt b c) := by
    simp [wv, sg_rt]
  rw [Matrix.det_fin_two]
  simp only [Phi, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  rw [hs]
  simp only [wv]
  simp only [Q, CFSG.MatrixModel.minusQuadCore, Finset.univ_unique, Finset.sum_singleton,
    Fin.default_eq_zero, map_add, map_mul, map_pow]
  linear_combination (algebraMap K (F b c) (v (.inr (.inr 1))) ^ 2) * rt_aeval b c

theorem herm_exists [Finite K] {H : Matrix (Fin 2) (Fin 2) (F b c)} (hH : Herm b c H) :
    ∃ v, Phi b c v = H := by
  have h00 := congrFun (congrFun hH 0) 0
  have h11 := congrFun (congrFun hH 1) 1
  have h10 := congrFun (congrFun hH 1) 0
  simp [ct] at h00 h11 h10
  obtain ⟨x, hx⟩ := sg_fixed b c _ h00
  obtain ⟨y, hy⟩ := sg_fixed b c _ h11
  obtain ⟨a, d, hw⟩ := exists_coord b c (H 0 1)
  refine ⟨fun i => match i with
    | .inl _ => x | .inr (.inl _) => -y | .inr (.inr 0) => a | .inr (.inr 1) => -d, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Phi, wv, hx, hy, ← h10, hw]

theorem Phi_add (v w : Idx 1 → K) : Phi b c (v + w) = Phi b c v + Phi b c w := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Phi, wv] <;> ring

theorem Phi_smul (r : K) (v : Idx 1 → K) : Phi b c (r • v) = (algebraMap K (F b c) r) • Phi b c v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Phi, wv] <;> ring

theorem Phi_inj : Function.Injective (Phi b c) := by
  intro v w h
  have h00 := congrFun (congrFun h 0) 0
  have h11 := congrFun (congrFun h 1) 1
  have h01 := congrFun (congrFun h 0) 1
  simp only [Phi, wv, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, neg_inj] at h00 h11 h01
  have e0 := alg_inj b c h00
  have e1 := alg_inj b c h11
  obtain ⟨u0, u1⟩ := coord_unique b c (v (.inr (.inr 0)) - w (.inr (.inr 0)))
    (-(v (.inr (.inr 1)) - w (.inr (.inr 1)))) (by
      simp only [map_sub, map_neg]; linear_combination h01)
  ext i
  rcases i with ⟨i⟩ | ⟨i⟩ | ⟨i⟩
  · fin_cases i; exact e0
  · fin_cases i; exact e1
  · fin_cases i
    · exact sub_eq_zero.1 u0
    · exact sub_eq_zero.1 (neg_eq_zero.1 u1)

variable [Finite K]

/-- the action of `SL₂(F)` on `K⁴`. -/
@[expose] noncomputable def act (A : Matrix.SpecialLinearGroup (Fin 2) (F b c)) (v : Idx 1 → K) : Idx 1 → K :=
  Classical.choose (herm_exists b c (herm_conj b c (Phi_herm b c v) (A : Matrix (Fin 2) (Fin 2) (F b c))))

theorem act_spec (A : Matrix.SpecialLinearGroup (Fin 2) (F b c)) (v : Idx 1 → K) :
    Phi b c (act b c A v) = (A : Matrix (Fin 2) (Fin 2) (F b c)) * Phi b c v * ct b c (A : Matrix (Fin 2) (Fin 2) (F b c)) :=
  Classical.choose_spec (herm_exists b c (herm_conj b c (Phi_herm b c v) (A : Matrix (Fin 2) (Fin 2) (F b c))))

theorem act_add (A : Matrix.SpecialLinearGroup (Fin 2) (F b c)) (v w : Idx 1 → K) :
    act b c A (v + w) = act b c A v + act b c A w := by
  apply Phi_inj b c
  rw [Phi_add, act_spec, act_spec, act_spec, Phi_add]
  noncomm_ring

theorem act_smul (A : Matrix.SpecialLinearGroup (Fin 2) (F b c)) (r : K) (v : Idx 1 → K) :
    act b c A (r • v) = r • act b c A v := by
  apply Phi_inj b c
  rw [Phi_smul, act_spec, act_spec, Phi_smul]
  simp [Matrix.mul_smul, Matrix.smul_mul]

theorem act_mul (A B : Matrix.SpecialLinearGroup (Fin 2) (F b c)) (v : Idx 1 → K) :
    act b c (A * B) v = act b c A (act b c B v) := by
  apply Phi_inj b c
  rw [act_spec, act_spec, act_spec, Matrix.SpecialLinearGroup.coe_mul, ct_mul]
  simp only [Matrix.mul_assoc]

theorem act_one (v : Idx 1 → K) : act b c 1 v = v := by
  apply Phi_inj b c
  rw [act_spec]
  simp [ct]

theorem Q_act (A : Matrix.SpecialLinearGroup (Fin 2) (F b c)) (v : Idx 1 → K) :
    Q 1 K b c (act b c A v) = Q 1 K b c v := by
  apply alg_inj b c
  have h := congrArg Matrix.det (act_spec b c A v)
  rw [det_Phi, Matrix.det_mul, Matrix.det_mul, det_Phi] at h
  have hA : (A : Matrix (Fin 2) (Fin 2) (F b c)).det = 1 := A.2
  have hc : (ct b c (A : Matrix (Fin 2) (Fin 2) (F b c))).det = 1 := by
    unfold ct
    rw [Matrix.det_transpose]
    have e := RingHom.map_det (sg b c : F b c →+* F b c) (A : Matrix (Fin 2) (Fin 2) (F b c))
    rw [hA, map_one] at e
    exact e.symm
  rw [hA, hc] at h
  simpa using h

@[expose] noncomputable def actL (A : Matrix.SpecialLinearGroup (Fin 2) (F b c)) :
    Module.End K (Idx 1 → K) where
  toFun := act b c A
  map_add' := act_add b c A
  map_smul' := act_smul b c A

@[expose] noncomputable def rho0 : Matrix.SpecialLinearGroup (Fin 2) (F b c) →* Module.End K (Idx 1 → K) where
  toFun := actL b c
  map_one' := LinearMap.ext fun v => act_one b c v
  map_mul' A B := LinearMap.ext fun v => act_mul b c A B v

/-- The orthogonal representation of `SL₂(F)` on `K⁴`. -/
@[expose] noncomputable def rho : Matrix.SpecialLinearGroup (Fin 2) (F b c) →* Matrix.GeneralLinearGroup (Idx 1) K :=
  (Units.map (LinearMap.toMatrixAlgEquiv' (R := K) (n := Idx 1) : Module.End K (Idx 1 → K) →* Matrix (Idx 1) (Idx 1) K)).comp
    (rho0 b c).toHomUnits

theorem rho_mulVec (A : Matrix.SpecialLinearGroup (Fin 2) (F b c)) (v : Idx 1 → K) :
    Matrix.mulVec ((rho b c A : Matrix.GeneralLinearGroup (Idx 1) K) : Matrix (Idx 1) (Idx 1) K) v = act b c A v := by
  show Matrix.mulVec (LinearMap.toMatrix' (actL b c A)) v = _
  rw [LinearMap.toMatrix'_mulVec]
  rfl

theorem rho_mem_iso (A : Matrix.SpecialLinearGroup (Fin 2) (F b c)) :
    rho b c A ∈ CFSG.MatrixModel.isometryCore (Q 1 K b c) := by
  apply Subgroup.subset_closure
  intro v
  rw [rho_mulVec, Q_act]

end CFSG.LeanEval.Ore.OmegaMinus.Base
