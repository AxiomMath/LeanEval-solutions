module

public import LeanEval.Ore.Lie.POmegaOdd.Zgrp
public import CFSG.ClassicalInvolution.Orders.OrthogonalIndex
public import CFSG.LieType.Universal.SpinOmega.Range
public import TauCeti.LinearAlgebra.QuadraticForm.CartanDieudonne.SpecialOrthogonal
public import Mathlib.GroupTheory.Commutator.Basic

/-!
# Bridge: matrix isometry group of `StatedQuadOdd n K` and the corpus `orthogonalGroup (quadOdd n K)`;
the invariant `Φ = (det, spinor norm)` and `SpinKer n = ker Φ`.
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix CFSG.ClassicalGroups.Orthogonal CFSG.LieType.Universal.Spin

variable {K : Type} [Field K]

/-- The matrix isometry group is the corpus orthogonal group. -/
@[expose] noncomputable def ogEquiv (n : ℕ) :
    IsoGrp (StatedQuadOdd n K) ≃* TauCeti.QuadraticMap.orthogonalGroup (quadOdd n K) where
  toFun g := ⟨toLinEquiv (Ix n) K g.1, by
    rw [TauCeti.QuadraticMap.mem_orthogonalGroup_iff]
    intro v
    rw [toLinEquiv_apply, coe_quadOdd]
    exact g.2 v⟩
  invFun o := ⟨(toLinEquiv (Ix n) K).symm o.1, by
    intro v
    have h := toLinEquiv_apply ((toLinEquiv (Ix n) K).symm o.1) v
    rw [MulEquiv.apply_symm_apply] at h
    rw [← h, ← coe_quadOdd]
    exact TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mp o.2 v⟩
  left_inv g := by ext1; simp
  right_inv o := by ext1; simp
  map_mul' g h := by ext1; simp

theorem ogEquiv_coe (n : ℕ) (g : IsoGrp (StatedQuadOdd n K)) :
    ((ogEquiv n g : TauCeti.QuadraticMap.orthogonalGroup (quadOdd n K)) :
      (Ix n → K) ≃ₗ[K] (Ix n → K)) = toLinEquiv (Ix n) K g.1 := rfl

variable [Finite K]

section Inv
variable [Invertible (2 : K)]

theorem quadOdd_nondeg (n : ℕ) : (quadOdd n K).Nondegenerate :=
  QuadraticMap.nondegenerate_polar_iff.mp
    (nondegenerate_polarBilin_quadOdd n K (Invertible.ne_zero (2 : K)))

/-- `Φ = (det, spinor norm)` on the matrix isometry group. -/
@[expose] noncomputable def Phi (n : ℕ) :
    IsoGrp (StatedQuadOdd n K) →* Kˣ × Multiplicative (TauCeti.SquareClassGroup K) :=
  (CFSG.ClassicalInvolution.detSpinorNorm (quadOdd_nondeg (K := K) n)).comp
    (ogEquiv n).toMonoidHom

end Inv

/-- `spinKer h2 n = ker Φ_n` (kernel of `(det, spinor norm)` on the isometry group), as a subgroup of
`GL`. In rank `≥ 3` this is `Ω`; in every rank it contains `Ω`. -/
@[expose] noncomputable def spinKer (h2 : (2 : K) ≠ 0) (n : ℕ) : Subgroup (GL (Ix n) K) :=
  letI : Invertible (2 : K) := invertibleOfNonzero h2
  (Phi n).ker.map (IsoGrp (StatedQuadOdd n K)).subtype

theorem mem_spinKer {h2 : (2 : K) ≠ 0} {n : ℕ} {g : GL (Ix n) K} :
    g ∈ spinKer h2 n ↔ ∃ hg : g ∈ IsoGrp (StatedQuadOdd n K),
      (letI : Invertible (2 : K) := invertibleOfNonzero h2; Phi n ⟨g, hg⟩ = 1) := by
  unfold spinKer
  simp only [Subgroup.mem_map, MonoidHom.mem_ker, Subgroup.coe_subtype, Subtype.exists,
    exists_and_right, exists_eq_right]

theorem mem_spinKer' [Invertible (2 : K)] {h2 : (2 : K) ≠ 0} {n : ℕ} {g : GL (Ix n) K} :
    g ∈ spinKer h2 n ↔ ∃ hg : g ∈ IsoGrp (StatedQuadOdd n K), Phi n ⟨g, hg⟩ = 1 := by
  have : ‹Invertible (2 : K)› = invertibleOfNonzero h2 := Subsingleton.elim _ _
  rw [this]
  exact mem_spinKer

theorem spinKer_le_iso (h2 : (2 : K) ≠ 0) (n : ℕ) : spinKer h2 n ≤ IsoGrp (StatedQuadOdd n K) :=
  fun _ hg => (mem_spinKer.1 hg).1

theorem mem_spinKer_of_iso [Invertible (2 : K)] {h2 : (2 : K) ≠ 0} {n : ℕ} {g : GL (Ix n) K}
    (hg : g ∈ IsoGrp (StatedQuadOdd n K)) (h : Phi n ⟨g, hg⟩ = 1) : g ∈ spinKer h2 n :=
  mem_spinKer'.2 ⟨hg, h⟩

/-- `Φ` is valued in an abelian group, so `spinKer` is normalised by the isometry group. -/
theorem spinKer_conj (h2 : (2 : K) ≠ 0) (n : ℕ) {k g : GL (Ix n) K}
    (hk : k ∈ IsoGrp (StatedQuadOdd n K)) (hg : g ∈ spinKer h2 n) :
    k * g * k⁻¹ ∈ spinKer h2 n := by
  letI : Invertible (2 : K) := invertibleOfNonzero h2
  obtain ⟨hg, h⟩ := mem_spinKer'.1 hg
  have hkgk : k * g * k⁻¹ ∈ IsoGrp (StatedQuadOdd n K) :=
    (IsoGrp _).mul_mem ((IsoGrp _).mul_mem hk hg) ((IsoGrp _).inv_mem hk)
  refine mem_spinKer_of_iso hkgk ?_
  have : (⟨k * g * k⁻¹, hkgk⟩ : IsoGrp (StatedQuadOdd n K)) = ⟨k, hk⟩ * ⟨g, hg⟩ * ⟨k, hk⟩⁻¹ := rfl
  rw [this, map_mul, map_mul, map_inv, h, mul_one, mul_inv_cancel]

/-- `Ω ≤ SpinKer` in every rank. -/
theorem omega_le_spinKer (h2 : (2 : K) ≠ 0) (n : ℕ) :
    StatedOmega (StatedQuadOdd n K) ≤ spinKer h2 n := by
  letI : Invertible (2 : K) := invertibleOfNonzero h2
  rw [statedOmega_eq_IsoGrp, Subgroup.commutator_le]
  intro p hp q hq
  show p * q * p⁻¹ * q⁻¹ ∈ spinKer h2 n
  have hc : p * q * p⁻¹ * q⁻¹ ∈ IsoGrp (StatedQuadOdd n K) :=
    (IsoGrp _).mul_mem ((IsoGrp _).mul_mem ((IsoGrp _).mul_mem hp hq)
      ((IsoGrp _).inv_mem hp)) ((IsoGrp _).inv_mem hq)
  refine mem_spinKer_of_iso hc ?_
  have : (⟨p * q * p⁻¹ * q⁻¹, hc⟩ : IsoGrp (StatedQuadOdd n K)) =
      ⟨p, hp⟩ * ⟨q, hq⟩ * ⟨p, hp⟩⁻¹ * ⟨q, hq⟩⁻¹ := rfl
  rw [this, map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm (Phi n ⟨p, hp⟩)]
  group

/-- Condition (D): the determinant of an element of `SpinKer` is `1`. -/
theorem det_of_mem_spinKer (h2 : (2 : K) ≠ 0) {n : ℕ} {g : GL (Ix n) K}
    (hg : g ∈ spinKer h2 n) : (g : Matrix (Ix n) (Ix n) K).det = 1 := by
  letI : Invertible (2 : K) := invertibleOfNonzero h2
  obtain ⟨hg, h⟩ := mem_spinKer'.1 hg
  have h1 := congrArg Prod.fst h
  have h3 : (Phi n ⟨g, hg⟩).1 = LinearEquiv.det (toLinEquiv (Ix n) K g) := by
    show (CFSG.ClassicalInvolution.detSpinorNorm (quadOdd_nondeg (K := K) n)
      (ogEquiv n ⟨g, hg⟩)).1 = _
    rw [CFSG.ClassicalInvolution.detSpinorNorm_apply, QuadraticMap.orthogonalDet_apply]
    rfl
  rw [h3] at h1
  have h4 := congrArg Units.val h1
  rw [LinearEquiv.coe_det] at h4
  have h5 : ((toLinEquiv (Ix n) K g : (Ix n → K) ≃ₗ[K] (Ix n → K)) : (Ix n → K) →ₗ[K] (Ix n → K))
      = Matrix.toLin' (g : Matrix (Ix n) (Ix n) K) := by
    ext v; simp [Matrix.toLin'_apply]
  rw [h5, LinearMap.det_toLin'] at h4
  simpa using h4

/-- `SpinKer ≤ Ω` once there are three orthogonal hyperbolic pairs. -/
theorem spinKer_le_omega (h2 : (2 : K) ≠ 0) {n : ℕ} (hn : 3 ≤ n) :
    spinKer h2 n ≤ StatedOmega (StatedQuadOdd n K) := by
  letI : Invertible (2 : K) := invertibleOfNonzero h2
  intro g hg
  obtain ⟨hgI, h⟩ := mem_spinKer'.1 hg
  rw [statedOmega_quadOdd_eq_map h2 hn]
  refine ⟨toLinEquiv (Ix n) K g, ?_, by simp⟩
  exact ((CFSG.ClassicalInvolution.orthogonalGroup_index_four
    (nondegenerate_polarBilin_quadOdd n K h2)
    (oddPair_orth (K := K) (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (by simp [Fin.ext_iff]))
    (oddPair_orth (K := K) (i := ⟨0, by omega⟩) (j := ⟨2, by omega⟩) (by simp [Fin.ext_iff]))
    (oddPair_orth (K := K) (i := ⟨1, by omega⟩) (j := ⟨2, by omega⟩) (by simp [Fin.ext_iff]))).2
    (ogEquiv n ⟨g, hgI⟩)).2 h

/-- `SpinKer₀ = 1`. -/
theorem spinKer_zero (h2 : (2 : K) ≠ 0) {g : GL (Ix 0) K} (hg : g ∈ spinKer h2 0) : g = 1 := by
  have hdet := det_of_mem_spinKer h2 hg
  haveI : Unique (Ix 0) :=
    { default := Sum.inr (Sum.inr ())
      uniq := by
        rintro (i | i | ⟨⟩)
        · exact i.elim0
        · exact i.elim0
        · rfl }
  rw [Matrix.det_unique] at hdet
  ext i j
  rw [Subsingleton.elim i default, Subsingleton.elim j default]
  simp only [Units.val_one, Matrix.one_apply_eq]
  convert hdet <;> exact congrArg Inhabited.mk (Subsingleton.elim _ _)

section Levi


open CFSG.Open Matrix CFSG.ClassicalGroups.Orthogonal CFSG.LieType.Universal.Spin

variable {K : Type} [Field K]

/-- Inclusion of vectors `Ix n → K` into `Ix (n+1) → K` (zero on `e₁, f₁`). -/
@[expose] def iotaV (n : ℕ) (v : Ix n → K) : Ix (n + 1) → K :=
  fun a => Sum.elim v (fun _ => 0) (splitEquiv n a)

theorem iotaV_eps (n : ℕ) (v : Ix n → K) (b : Ix n) : iotaV n v (epsIx n b) = v b := by
  simp [iotaV, epsIx]

theorem iotaV_e (n : ℕ) (v : Ix n → K) : iotaV n v (.inl 0) = 0 := by
  simp [iotaV, splitEquiv]

theorem iotaV_f (n : ℕ) (v : Ix n → K) : iotaV n v (.inr (.inl 0)) = 0 := by
  simp [iotaV, splitEquiv]

theorem Q_iotaV (n : ℕ) (v : Ix n → K) :
    StatedQuadOdd (n + 1) K (iotaV n v) = StatedQuadOdd n K v := by
  rw [Q_split, iotaV_e, iotaV_f, zero_mul, zero_add]
  congr 1
  funext b
  exact iotaV_eps n v b

theorem Bf_iotaV (n : ℕ) (v : Ix n → K) (x : Ix (n + 1) → K) :
    Bf (iotaV n v) x = Bf v (fun b => x (epsIx n b)) := by
  have h1 := Q_add (iotaV n v) x
  have h2 := Q_add v (fun b => x (epsIx n b))
  rw [Q_split n (iotaV n v + x), Q_split n x, Q_iotaV] at h1
  have e : (fun b => (iotaV n v + x) (epsIx n b)) = v + fun b => x (epsIx n b) := by
    funext b; simp [iotaV_eps]
  rw [e] at h1
  simp only [Pi.add_apply, iotaV_e, iotaV_f, zero_add] at h1
  linear_combination -h1 + h2


theorem polar_quadOdd_eq_Bf (n : ℕ) (v w : Ix n → K) :
    QuadraticMap.polar (quadOdd n K) v w = Bf v w := by
  rw [polar_quadOdd]
  unfold Bf
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The block embedding restricted to isometry groups. -/
@[expose] noncomputable def embIso (n : ℕ) :
    IsoGrp (StatedQuadOdd n K) →* IsoGrp (StatedQuadOdd (n + 1) K) :=
  ((embGL n).comp (IsoGrp (StatedQuadOdd n K)).subtype).codRestrict _
    (fun g => embGL_mem_iso n g.2)

/-- The block embedding on corpus orthogonal groups. -/
@[expose] noncomputable def psi (n : ℕ) :
    TauCeti.QuadraticMap.orthogonalGroup (quadOdd n K) →*
      TauCeti.QuadraticMap.orthogonalGroup (quadOdd (n + 1) K) :=
  (ogEquiv (n + 1)).toMonoidHom.comp ((embIso n).comp (ogEquiv n).symm.toMonoidHom)

theorem psi_coe (n : ℕ) (o : TauCeti.QuadraticMap.orthogonalGroup (quadOdd n K)) :
    ((psi n o : TauCeti.QuadraticMap.orthogonalGroup (quadOdd (n + 1) K)) :
      (Ix (n + 1) → K) ≃ₗ[K] (Ix (n + 1) → K)) =
      toLinEquiv (Ix (n + 1)) K (embGL n ((ogEquiv n).symm o).1) := rfl

theorem act_symm_ogEquiv (n : ℕ) (o : TauCeti.QuadraticMap.orthogonalGroup (quadOdd n K))
    (y : Ix n → K) : act ((ogEquiv n).symm o).1 y = (o : (Ix n → K) ≃ₗ[K] (Ix n → K)) y := by
  have h := ogEquiv_coe n ((ogEquiv n).symm o)
  rw [MulEquiv.apply_symm_apply] at h
  rw [h]; rfl

theorem quadOdd_apply' (n : ℕ) (v : Ix n → K) : quadOdd n K v = StatedQuadOdd n K v :=
  congrFun (coe_quadOdd n K) v

theorem psi_reflection (n : ℕ) (v : Ix n → K)
    [Invertible (quadOdd n K v)] [Invertible (quadOdd (n + 1) K (iotaV n v))] :
    psi n (TauCeti.QuadraticMap.reflectionOrthogonal (quadOdd n K) v) =
      TauCeti.QuadraticMap.reflectionOrthogonal (quadOdd (n + 1) K) (iotaV n v) := by
  refine Subtype.ext (LinearEquiv.ext fun x => funext fun a => ?_)
  rw [psi_coe, TauCeti.QuadraticMap.coe_reflectionOrthogonal,
    TauCeti.QuadraticMap.reflection_apply_eq_sub_div, polar_quadOdd_eq_Bf, Bf_iotaV,
    quadOdd_apply', Q_iotaV, ← quadOdd_apply' n v]
  obtain ⟨s, rfl⟩ := (splitEquiv n).symm.surjective a
  set r := ((ogEquiv n).symm (TauCeti.QuadraticMap.reflectionOrthogonal (quadOdd n K) v)).1 with hr
  have hact : ∀ y, act r y = y - (Bf v y / quadOdd n K v) • v := by
    intro y
    rw [hr, act_symm_ogEquiv, TauCeti.QuadraticMap.coe_reflectionOrthogonal,
      TauCeti.QuadraticMap.reflection_apply_eq_sub_div, polar_quadOdd_eq_Bf]
  rw [toLinEquiv_apply]
  show act (embGL n r) x _ = _
  rcases s with b | c
  · have := act_embGL_eps n r x b
    simp only [epsIx] at this
    rw [this, hact]
    have h2 := iotaV_eps n v b
    simp only [epsIx] at h2
    simp [h2]
    left; rfl
  · cases c
    · rw [act_embGL_e]
      have := iotaV_e n v
      simp [iotaV, splitEquiv] 
    · rw [act_embGL_f]
      simp [iotaV, splitEquiv]


theorem detSpinorNorm_psi [Finite K] [Invertible (2 : K)] (n : ℕ)
    (o : TauCeti.QuadraticMap.orthogonalGroup (quadOdd n K)) :
    CFSG.ClassicalInvolution.detSpinorNorm (quadOdd_nondeg (K := K) (n + 1)) (psi n o) =
      CFSG.ClassicalInvolution.detSpinorNorm (quadOdd_nondeg (K := K) n) o := by
  haveI : NeZero (2 : K) := ⟨Invertible.ne_zero (2 : K)⟩
  have key : (CFSG.ClassicalInvolution.detSpinorNorm (quadOdd_nondeg (K := K) (n + 1))).comp
      (psi n) = CFSG.ClassicalInvolution.detSpinorNorm (quadOdd_nondeg (K := K) n) := by
    refine TauCeti.QuadraticMap.orthogonalGroup_hom_ext (quadOdd n K) (quadOdd_nondeg n)
      fun v _ => ?_
    haveI : Invertible (quadOdd (n + 1) K (iotaV n v)) := by
      rw [quadOdd_apply', Q_iotaV, ← quadOdd_apply']; infer_instance
    rw [MonoidHom.comp_apply, psi_reflection,
      CFSG.ClassicalInvolution.detSpinorNorm_reflectionOrthogonal,
      CFSG.ClassicalInvolution.detSpinorNorm_reflectionOrthogonal]
    have hu : unitOfInvertible (quadOdd (n + 1) K (iotaV n v)) = unitOfInvertible (quadOdd n K v) :=
      Units.ext (by
        rw [val_unitOfInvertible, val_unitOfInvertible, quadOdd_apply', Q_iotaV,
          ← quadOdd_apply'])
    rw [hu]
  exact DFunLike.congr_fun key o

theorem Phi_embIso [Finite K] [Invertible (2 : K)] (n : ℕ) (g : IsoGrp (StatedQuadOdd n K)) :
    Phi (n + 1) (embIso n g) = Phi n g := by
  unfold Phi
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  have : ogEquiv (n + 1) (embIso n g) = psi n (ogEquiv n g) := by
    simp [psi]
  rw [this, detSpinorNorm_psi]



open CFSG.Open Matrix CFSG.ClassicalGroups.Orthogonal CFSG.LieType.Universal.Spin

variable {K : Type} [Field K] {n : ℕ}

theorem eichFun_eichFun (e w w' x : Ix n → K) (he : StatedQuadOdd n K e = 0) (hew : Bf e w = 0)
    (hew' : Bf e w' = 0) :
    eichFun e w (eichFun e w' x) = eichFun e (w' + w) x := by
  have hee : Bf e e = 0 := by rw [Bf_self, he]; ring
  have hwe : Bf w e = 0 := by rw [Bf_comm]; exact hew
  have hwe' : Bf w' e = 0 := by rw [Bf_comm]; exact hew'
  obtain ⟨y, hy⟩ : ∃ y, y = eichFun e w' x := ⟨_, rfl⟩
  have h1 : Bf y e = Bf x e := by
    rw [hy, Bf_eichFun_left, hee, hwe']; ring
  have h2 : Bf y w = Bf x w + Bf x e * Bf w' w := by
    rw [hy, Bf_eichFun_left, hew]; ring
  rw [← hy]
  have hy' : y = x + Bf x e • w' - Bf x w' • e - (StatedQuadOdd n K w' * Bf x e) • e := by
    rw [hy]; rfl
  unfold eichFun
  rw [h1, h2, hy', Bf_add_right, Q_add]
  have : Bf w w' = Bf w' w := Bf_comm _ _
  module


theorem GL_ext_act {g h : GL (Ix n) K} (H : ∀ v, act g v = act h v) : g = h := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [entry_eq_act n g, entry_eq_act n h, H]

theorem eichGL_pow (e w : Ix n → K) (he : StatedQuadOdd n K e = 0) (hew : Bf e w = 0) (k : ℕ) :
    (eichGL e w he hew) ^ k =
      eichGL e ((k : K) • w) he (by rw [Bf_smul_right, hew, mul_zero]) := by
  induction k with
  | zero =>
    refine GL_ext_act fun v => ?_
    rw [act_eichGL, pow_zero, act_one]
    unfold eichFun
    have h0 : Bf v 0 = 0 := by simpa using Bf_smul_right (0 : K) v 0
    have hq : StatedQuadOdd n K 0 = 0 := by simpa using Q_smul (0 : K) 0
    simp [h0, hq]
  | succ k ih =>
    refine GL_ext_act fun v => ?_
    rw [pow_succ, act_mul, ih, act_eichGL, act_eichGL, act_eichGL,
      eichFun_eichFun e ((k : K) • w) w v he (by rw [Bf_smul_right, hew, mul_zero]) hew]
    congr 1
    push_cast
    module

theorem sqc_sq (s : Multiplicative (TauCeti.SquareClassGroup K)) : s ^ 2 = 1 := by
  induction s using Multiplicative.rec with
  | ofAdd q =>
    induction q using QuotientAddGroup.induction_on with
    | H x =>
      rw [← ofAdd_nsmul, ← ofAdd_zero]
      congr 1
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
      refine ⟨Additive.toMul x, ?_⟩
      rw [two_nsmul, toMul_add]


theorem eq_one_of_pow_char (p : ℕ) [Fact p.Prime] [CharP K p] (hp2 : p ≠ 2)
    (t : Kˣ × Multiplicative (TauCeti.SquareClassGroup K)) (ht : t ^ p = 1) : t = 1 := by
  obtain ⟨m, hm⟩ := (Fact.out : p.Prime).odd_of_ne_two hp2
  refine Prod.ext ?_ ?_
  · have h := congrArg Prod.fst ht
    rw [Prod.pow_fst] at h; simp only [Prod.fst_one] at h
    have h' : ((t.1 : K) - 1) ^ p = 0 := by
      rw [sub_pow_char, ← Units.val_pow_eq_pow_val, h]; simp
    have := pow_eq_zero_iff (n := p) (Fact.out : p.Prime).ne_zero |>.1 h'
    exact Units.ext (by simpa [sub_eq_zero] using this)
  · have h := congrArg Prod.snd ht
    rw [Prod.pow_snd] at h; simp only [Prod.snd_one] at h
    have : t.2 ^ p = t.2 := by
      rw [hm, pow_succ, pow_mul, sqc_sq]; exact (congrArg (· * t.2) (one_pow m)).trans (one_mul t.2)
    simpa [this] using h

theorem Phi_eichGL [Finite K] [Invertible (2 : K)] (e w : Ix n → K)
    (he : StatedQuadOdd n K e = 0) (hew : Bf e w = 0) :
    Phi n ⟨eichGL e w he hew, eichGL_mem_iso e w he hew⟩ = 1 := by
  obtain ⟨p, hp⟩ := CharP.exists K
  haveI : NeZero p := ⟨by
    rintro rfl
    haveI := CharP.charP_to_charZero K
    exact not_finite K⟩
  haveI : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero K p).resolve_right (NeZero.ne p)⟩
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact Invertible.ne_zero (2 : K) (by exact_mod_cast CharP.cast_eq_zero K 2)
  refine eq_one_of_pow_char p hp2 _ ?_
  rw [← map_pow]
  have : (⟨eichGL e w he hew, eichGL_mem_iso e w he hew⟩ : IsoGrp (StatedQuadOdd n K)) ^ p = 1 := by
    refine Subtype.ext ?_
    show (eichGL e w he hew) ^ p = 1
    rw [eichGL_pow]
    refine GL_ext_act fun v => ?_
    rw [act_eichGL, act_one]
    have h0 : ((p : ℕ) : K) = 0 := CharP.cast_eq_zero K p
    have hq : StatedQuadOdd n K (((p : ℕ) : K) • w) = 0 := by rw [h0]; simpa using Q_smul (0 : K) w
    have hb : Bf v (((p : ℕ) : K) • w) = 0 := by rw [h0]; simpa using Bf_smul_right (0 : K) v w
    have hb0 : Bf v 0 = 0 := by simpa using Bf_smul_right (0 : K) v 0
    have hq0 : StatedQuadOdd n K 0 = 0 := by simpa using Q_smul (0 : K) 0
    unfold eichFun
    simp [hq, hb, h0, hb0, hq0]
  rw [this, map_one]

end Levi

/-- **Spinor-norm tracking** (rank-free): `a · emb(g') · z ∈ SpinKer_{n+1}` with `a ∈ Z⁻`, `z ∈ Z⁺`
forces `g' ∈ SpinKer_n`. -/
theorem spinKer_of_levi (h2 : (2 : K) ≠ 0) (n : ℕ) {g' : GL (Ix n) K}
    (hg' : g' ∈ IsoGrp (StatedQuadOdd n K)) {a z : GL (Ix (n + 1)) K}
    (ha : a ∈ Zlow n K) (hz : z ∈ Zup n K)
    (h : a * embGL n g' * z ∈ spinKer h2 (n + 1)) : g' ∈ spinKer h2 n := by
  letI : Invertible (2 : K) := invertibleOfNonzero h2
  simp only [Zlow, Zup, Set.mem_setOf_eq] at ha hz
  obtain ⟨w, -, h1, h2', rfl⟩ := ha
  obtain ⟨w', -, h1', h2'', rfl⟩ := hz
  obtain ⟨hI, hΦ⟩ := mem_spinKer'.1 h
  refine mem_spinKer_of_iso hg' ?_
  have e : (⟨eichGL (f1 n) w h1 h2' * embGL n g' * eichGL (e1 n) w' h1' h2'', hI⟩ :
      IsoGrp (StatedQuadOdd (n + 1) K)) =
      ⟨eichGL (f1 n) w h1 h2', eichGL_mem_iso _ _ h1 h2'⟩ * embIso n ⟨g', hg'⟩ *
        ⟨eichGL (e1 n) w' h1' h2'', eichGL_mem_iso _ _ h1' h2''⟩ := rfl
  rw [e, map_mul, map_mul, Phi_eichGL, Phi_eichGL, Phi_embIso, one_mul, mul_one] at hΦ
  exact hΦ

/-- The original `omega_of_levi`, for `3 ≤ n`. -/
theorem omega_of_levi_of_three_le (h2 : (2 : K) ≠ 0) {n : ℕ} (hn : 3 ≤ n) {g' : GL (Ix n) K}
    (hg' : g' ∈ IsoGrp (StatedQuadOdd n K)) {a z : GL (Ix (n + 1)) K}
    (ha : a ∈ Zlow n K) (hz : z ∈ Zup n K)
    (hΩ : a * embGL n g' * z ∈ StatedOmega (StatedQuadOdd (n + 1) K)) :
    g' ∈ StatedOmega (StatedQuadOdd n K) :=
  spinKer_le_omega h2 hn (spinKer_of_levi h2 n hg' ha hz (omega_le_spinKer h2 _ hΩ))

end CFSG.LeanEval.Ore
