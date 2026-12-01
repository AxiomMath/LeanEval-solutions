module

public import LeanEval.NikolovSegal.Inputs.Quasisimple.Width.Om.Shape
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Parametrisation of the unipotent radical, and stabiliser of `Y` (node `wOm-param`)

* `om_param`: a totally isotropic `m`-dimensional `Z` with `Z ∩ X^⊥ = 0` (`X^⊥ = {vy = 0}`)
  is the image of `Y` under a unique-ish `u ∈ Rp`:  `Z = {(Ñ z-part…)}` is the graph of
  `φ = (T, N) : Y → X ⊕ V₀`, and `u = [[1, -NᵀB₀ , T],[0,1,N],[0,0,1]]`, where the isotropy of `Z`
  says exactly `T + Tᵀ = -NᵀB₀N`, `T_jj = -q₀(N e_j)`  (`B₀ = M₀ + M₀ᵀ`), which is the isometry
  condition.
* `om_stab`: an isometry mapping `Y` into itself is block lower triangular (it also preserves
  `Y^⊥ = {vx = 0}` since it preserves the polar form).
-/

public section

namespace NikolovSegal.Quasisimple.Width.Om

open Matrix CFSG.Open Module

variable {K : Type} [Field K] {m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- `Y = {vx = 0, vz = 0}`. -/
@[expose] noncomputable def Ysp (K : Type) [Field K] (m : ℕ) (κ : Type) [Fintype κ] :
    Submodule K (OI m κ → K) :=
  LinearMap.ker (LinearMap.funLeft K K (fun i : Fin m => ((Sum.inl (Sum.inl i)) : OI m κ))) ⊓
  LinearMap.ker (LinearMap.funLeft K K (fun k : κ => ((Sum.inl (Sum.inr k)) : OI m κ)))

/-- `X^⊥ = X ⊕ V₀ = {vy = 0}`. -/
@[expose] noncomputable def Xperp (K : Type) [Field K] (m : ℕ) (κ : Type) [Fintype κ] :
    Submodule K (OI m κ → K) :=
  LinearMap.ker (LinearMap.funLeft K K (fun i : Fin m => ((Sum.inr i) : OI m κ)))

/-- `X = {vz = 0, vy = 0}`. -/
@[expose] noncomputable def Xsp (K : Type) [Field K] (m : ℕ) (κ : Type) [Fintype κ] :
    Submodule K (OI m κ → K) :=
  LinearMap.ker (LinearMap.funLeft K K (fun i : Fin m => ((Sum.inr i) : OI m κ))) ⊓
  LinearMap.ker (LinearMap.funLeft K K (fun k : κ => ((Sum.inl (Sum.inr k)) : OI m κ)))

theorem mem_Ysp {v : OI m κ → K} : v ∈ Ysp K m κ ↔ vx v = 0 ∧ vz v = 0 := by
  simp [Ysp, Submodule.mem_inf, LinearMap.mem_ker, vx, vz, funext_iff]

theorem mem_Xperp {v : OI m κ → K} : v ∈ Xperp K m κ ↔ vy v = 0 := by
  simp [Xperp, LinearMap.mem_ker, vy, funext_iff]

theorem mem_Xsp {v : OI m κ → K} : v ∈ Xsp K m κ ↔ vz v = 0 ∧ vy v = 0 := by
  simp [Xsp, Submodule.mem_inf, LinearMap.mem_ker, vy, vz, funext_iff, and_comm]

/-- Assemble a vector from its three coordinate blocks. -/
@[expose] def omp_ins (a : Fin m → K) (b : κ → K) (c : Fin m → K) : OI m κ → K :=
  Sum.elim (Sum.elim a b) c

@[simp] theorem omp_vx_ins (a : Fin m → K) (b : κ → K) (c : Fin m → K) :
    vx (omp_ins a b c : OI m κ → K) = a := rfl
@[simp] theorem omp_vz_ins (a : Fin m → K) (b : κ → K) (c : Fin m → K) :
    vz (omp_ins a b c : OI m κ → K) = b := rfl
@[simp] theorem omp_vy_ins (a : Fin m → K) (b : κ → K) (c : Fin m → K) :
    vy (omp_ins a b c : OI m κ → K) = c := rfl

theorem omp_ext {v w : OI m κ → K} (hx : vx v = vx w) (hz : vz v = vz w) (hy : vy v = vy w) :
    v = w := by
  funext r
  rcases r with (i | k) | j
  · exact congrFun hx i
  · exact congrFun hz k
  · exact congrFun hy j

theorem omp_eta (v : OI m κ → K) : v = omp_ins (vx v) (vz v) (vy v) :=
  omp_ext rfl rfl rfl

/-- The matrix `[[1, Ñ, T],[0, 1, N],[0, 0, 1]]`, `Ñ = -Nᵀ (M₀ + M₀ᵀ)`. -/
@[expose] noncomputable def omp_u (M₀ : Matrix κ κ K) (T : Matrix (Fin m) (Fin m) K)
    (N : Matrix κ (Fin m) K) : Matrix (OI m κ) (OI m κ) K :=
  Matrix.fromBlocks (Matrix.fromBlocks 1 (-(Nᵀ * (M₀ + M₀ᵀ))) 0 1)
    (Matrix.of fun r j => Sum.elim (fun i => T i j) (fun k => N k j) r) 0 1

theorem omp_u_mulVec (M₀ : Matrix κ κ K) (T : Matrix (Fin m) (Fin m) K) (N : Matrix κ (Fin m) K)
    (v : OI m κ → K) :
    omp_u M₀ T N *ᵥ v = omp_ins (vx v + (-(Nᵀ * (M₀ + M₀ᵀ))) *ᵥ vz v + T *ᵥ vy v)
      (vz v + N *ᵥ vy v) (vy v) := by
  funext r
  rcases r with (i | k) | j
  · simp [omp_u, omp_ins, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, vx, vz, vy, add_assoc,
      Matrix.one_apply, ite_mul]
  · simp [omp_u, omp_ins, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, vx, vz, vy, add_assoc,
      Matrix.one_apply, ite_mul]
  · simp [omp_u, omp_ins, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, vx, vz, vy, add_assoc,
      Matrix.one_apply, ite_mul]

theorem omp_cross (M₀ : Matrix κ κ K) (N : Matrix κ (Fin m) K) (b : κ → K) (c : Fin m → K) :
    ((-(Nᵀ * (M₀ + M₀ᵀ))) *ᵥ b) ⬝ᵥ c =
      -((N *ᵥ c) ⬝ᵥ (M₀ *ᵥ b)) - b ⬝ᵥ (M₀ *ᵥ (N *ᵥ c)) := by
  rw [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, neg_dotProduct, dotProduct_comm,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.add_mulVec, dotProduct_add,
    Matrix.mulVec_transpose, dotProduct_comm (N *ᵥ c) (b ᵥ* M₀), ← Matrix.dotProduct_mulVec]
  ring

theorem omp_u_Qf (M₀ : Matrix κ κ K) (T : Matrix (Fin m) (Fin m) K) (N : Matrix κ (Fin m) K)
    (hT : ∀ y, (T *ᵥ y) ⬝ᵥ y + (N *ᵥ y) ⬝ᵥ (M₀ *ᵥ (N *ᵥ y)) = 0) (v : OI m κ → K) :
    Qf M₀ (omp_u M₀ T N *ᵥ v) = Qf M₀ v := by
  rw [omp_u_mulVec]
  simp only [Qf, omp_vx_ins, omp_vy_ins, omp_vz_ins]
  have h1 := omp_cross M₀ N (vz v) (vy v)
  have h2 := hT (vy v)
  rw [add_dotProduct, add_dotProduct, h1, Matrix.mulVec_add, dotProduct_add, add_dotProduct,
    add_dotProduct]
  linear_combination h2

theorem omp_u_mem (M₀ : Matrix κ κ K) (T : Matrix (Fin m) (Fin m) K) (N : Matrix κ (Fin m) K)
    (hT : ∀ y, (T *ᵥ y) ⬝ᵥ y + (N *ᵥ y) ⬝ᵥ (M₀ *ᵥ (N *ᵥ y)) = 0) :
    ∃ u ∈ Rp m M₀, (u : Matrix (OI m κ) (OI m κ) K) = omp_u M₀ T N := by
  have hdet : (omp_u M₀ T N).det ≠ 0 := by
    simp [omp_u, Matrix.det_fromBlocks_zero₂₁]
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (omp_u M₀ T N) hdet, ⟨?_, ?_⟩, rfl⟩
  · intro v
    exact omp_u_Qf M₀ T N hT v
  · intro i j hij
    show omp_u M₀ T N i j = (1 : Matrix _ _ K) i j
    rcases i with (i | k) | i <;> rcases j with (j | l) | j <;>
      simp_all [omp_u, rk, Matrix.fromBlocks, Matrix.one_apply]

/-- (node `wOm-param`) -/
theorem om_param (M₀ : Matrix κ κ K) (Z : Submodule K (OI m κ → K))
    (hZ : ∀ z ∈ Z, Qf M₀ z = 0) (hdim : finrank K Z = m) (hdisj : Z ⊓ Xperp K m κ = ⊥) :
    ∃ u ∈ Rp m M₀, Z = (Ysp K m κ).map (Matrix.mulVecLin (u : Matrix (OI m κ) (OI m κ) K)) := by
  classical
  let φ : Z →ₗ[K] (Fin m → K) :=
    (LinearMap.funLeft K K (fun j : Fin m => (Sum.inr j : OI m κ))) ∘ₗ Z.subtype
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    have h : (z : OI m κ → K) ∈ Z ⊓ Xperp K m κ := ⟨z.2, mem_Xperp.2 hz⟩
    rw [hdisj] at h
    exact Subtype.ext (by simpa using h)
  have hbij : Function.Bijective φ :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hdim])).1 hinj⟩
  let e := LinearEquiv.ofBijective φ hbij
  let ψ : (Fin m → K) →ₗ[K] (OI m κ → K) := Z.subtype ∘ₗ e.symm.toLinearMap
  have hψZ : ∀ y, ψ y ∈ Z := fun y => (e.symm y).2
  have hψy : ∀ y, vy (ψ y) = y := fun y => e.apply_symm_apply y
  have hψz : ∀ z : Z, ψ (vy (z : OI m κ → K)) = z := fun z => by
    have : e.symm (e z) = z := e.symm_apply_apply z
    exact congrArg Subtype.val this
  let T := LinearMap.toMatrix'
    ((LinearMap.funLeft K K (fun i : Fin m => (Sum.inl (Sum.inl i) : OI m κ))) ∘ₗ ψ)
  let N := LinearMap.toMatrix'
    ((LinearMap.funLeft K K (fun k : κ => (Sum.inl (Sum.inr k) : OI m κ))) ∘ₗ ψ)
  have hTy : ∀ y, T *ᵥ y = vx (ψ y) := fun y => by
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']; rfl
  have hNy : ∀ y, N *ᵥ y = vz (ψ y) := fun y => by
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']; rfl
  have hT : ∀ y, (T *ᵥ y) ⬝ᵥ y + (N *ᵥ y) ⬝ᵥ (M₀ *ᵥ (N *ᵥ y)) = 0 := fun y => by
    have h := hZ _ (hψZ y)
    simp only [Qf, hψy] at h
    rw [hTy, hNy]
    exact h
  obtain ⟨u, hu, huc⟩ := omp_u_mem M₀ T N hT
  have key : ∀ c, omp_u M₀ T N *ᵥ omp_ins 0 0 c = ψ c := fun c => by
    rw [omp_u_mulVec]
    refine omp_ext ?_ ?_ ?_
    · simp [hTy]
    · simp [hNy]
    · simp [hψy]
  refine ⟨u, hu, ?_⟩
  ext z
  rw [Submodule.mem_map]
  constructor
  · intro hz
    refine ⟨omp_ins 0 0 (vy z), mem_Ysp.2 ⟨rfl, rfl⟩, ?_⟩
    rw [Matrix.mulVecLin_apply, huc, key]
    exact hψz ⟨z, hz⟩
  · rintro ⟨y, hy, rfl⟩
    rw [Matrix.mulVecLin_apply, huc]
    have hy' : y = omp_ins 0 0 (vy y) := by
      rw [mem_Ysp] at hy
      exact omp_ext hy.1 hy.2 rfl
    rw [hy', key]
    exact hψZ _

theorem omp_Qf_add (M₀ : Matrix κ κ K) (a b : OI m κ → K) :
    Qf M₀ (a + b) = Qf M₀ a + Qf M₀ b + Pf M₀ a b := by
  have hx : vx (a + b) = vx a + vx b := rfl
  have hy : vy (a + b) = vy a + vy b := rfl
  have hz : vz (a + b) = vz a + vz b := rfl
  simp only [Qf, Pf, hx, hy, hz, add_dotProduct, dotProduct_add, Matrix.mulVec_add,
    Matrix.add_mulVec]
  have e : vz a ⬝ᵥ M₀ᵀ *ᵥ vz b = vz b ⬝ᵥ M₀ *ᵥ vz a := by
    rw [Matrix.mulVec_transpose, dotProduct_comm, ← Matrix.dotProduct_mulVec]
  linear_combination (-1 : K) * e

theorem omp_Pf_inv (M₀ : Matrix κ κ K) {h : GL (OI m κ) K} (hh : h ∈ OG m M₀) (a b : OI m κ → K) :
    Pf M₀ ((h : Matrix (OI m κ) (OI m κ) K) *ᵥ a) ((h : Matrix (OI m κ) (OI m κ) K) *ᵥ b) =
      Pf M₀ a b := by
  have h1 := omp_Qf_add M₀ ((h : Matrix (OI m κ) (OI m κ) K) *ᵥ a)
    ((h : Matrix (OI m κ) (OI m κ) K) *ᵥ b)
  have h2 := omp_Qf_add M₀ a b
  rw [← Matrix.mulVec_add, hh, hh, hh] at h1
  linear_combination h2 - h1

/-- (node `wOm-param`) An isometry mapping `Y` into itself lies in `P⁻`. -/
theorem om_stab (M₀ : Matrix κ κ K) {h : GL (OI m κ) K} (hh : h ∈ OG m M₀)
    (hY : ∀ y ∈ Ysp K m κ, (h : Matrix (OI m κ) (OI m κ) K) *ᵥ y ∈ Ysp K m κ) :
    h ∈ Pm m M₀ := by
  classical
  set H : Matrix (OI m κ) (OI m κ) K := (h : Matrix (OI m κ) (OI m κ) K) with hH
  have hcol : ∀ (r c : OI m κ), H r c = (H *ᵥ Pi.single c 1) r := fun r c => by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hinjH : ∀ w, H *ᵥ w = 0 → w = 0 := fun w hw => by
    have := congrArg (fun x => ((h⁻¹ : GL (OI m κ) K) : Matrix (OI m κ) (OI m κ) K) *ᵥ x) hw
    simpa [Matrix.mulVec_mulVec, hH] using this
  let f : (Fin m → K) →ₗ[K] (Fin m → K) :=
    { toFun := fun c => vy (H *ᵥ omp_ins 0 0 c)
      map_add' := fun c d => by
        have : omp_ins (0 : Fin m → K) (0 : κ → K) (c + d) = omp_ins 0 0 c + omp_ins 0 0 d := by
          funext r; rcases r with (i | k) | j <;> simp [omp_ins]
        rw [this, Matrix.mulVec_add]; rfl
      map_smul' := fun a c => by
        have : omp_ins (0 : Fin m → K) (0 : κ → K) (a • c) = a • omp_ins 0 0 c := by
          funext r; rcases r with (i | k) | j <;> simp [omp_ins]
        rw [this, Matrix.mulVec_smul]; rfl }
  have hfinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    have hm := mem_Ysp.1 (hY _ (mem_Ysp.2 ⟨rfl, rfl⟩ : omp_ins (0 : Fin m → K) (0 : κ → K) c ∈ _))
    have h0 : H *ᵥ omp_ins 0 0 c = 0 := omp_ext hm.1 hm.2 hc
    have := hinjH _ h0
    have := congrArg vy this
    rw [omp_vy_ins] at this
    exact this
  have hfsurj : Function.Surjective f :=
    LinearMap.injective_iff_surjective.1 hfinj
  have hX : ∀ (k : κ) (i : Fin m), H (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr k)) = 0 := by
    intro k i
    obtain ⟨c, hc⟩ := hfsurj (Pi.single i 1)
    have hm := mem_Ysp.1 (hY _ (mem_Ysp.2 ⟨rfl, rfl⟩ : omp_ins (0 : Fin m → K) (0 : κ → K) c ∈ _))
    have hP := omp_Pf_inv M₀ hh (Pi.single (Sum.inl (Sum.inr k) : OI m κ) 1)
      (omp_ins (0 : Fin m → K) (0 : κ → K) c)
    have hP0 : Pf M₀ (Pi.single (Sum.inl (Sum.inr k) : OI m κ) 1)
        (omp_ins (0 : Fin m → K) (0 : κ → K) c) = 0 := by
      have hx0 : vx (Pi.single (Sum.inl (Sum.inr k) : OI m κ) (1 : K)) = 0 := by
        funext i; simp [vx, Pi.single_apply]
      have hy0 : vy (Pi.single (Sum.inl (Sum.inr k) : OI m κ) (1 : K)) = 0 := by
        funext i; simp [vy, Pi.single_apply]
      simp [Pf, hx0, hy0]
    rw [hP0, ← hH] at hP
    have hc' : vy (H *ᵥ omp_ins 0 0 c) = Pi.single i 1 := hc
    simp only [Pf, hm.1, hm.2, hc', dotProduct_zero, zero_dotProduct, Matrix.mulVec_zero,
      add_zero] at hP
    rw [dotProduct_single, mul_one] at hP
    rw [hcol]
    exact hP
  refine ⟨hh, ?_⟩
  intro r c hrc
  show H r c = 0
  have hej : ∀ j : Fin m, (Pi.single (Sum.inr j : OI m κ) 1 : OI m κ → K) ∈ Ysp K m κ :=
    fun j => mem_Ysp.2 ⟨by funext i; simp [vx, Pi.single_apply],
      by funext k; simp [vz, Pi.single_apply]⟩
  rcases c with (j | l) | j
  · exfalso; simp [rkd, rk] at hrc; rcases r with (i | k) | i <;> simp at hrc
  · rcases r with (i | k) | i
    · exact hX l i
    · simp [rkd, rk] at hrc
    · simp [rkd, rk] at hrc
  · rcases r with (i | k) | i
    · have := mem_Ysp.1 (hY _ (hej j))
      rw [hcol]; exact congrFun this.1 i
    · have := mem_Ysp.1 (hY _ (hej j))
      rw [hcol]; exact congrFun this.2 k
    · simp [rkd, rk] at hrc

end NikolovSegal.Quasisimple.Width.Om
