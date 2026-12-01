module

public import LeanEval.Ore.Lie.POmegaPlus.SiegelEven
public import CFSG.ClassicalInvolution.Orders.OrthogonalIndex
public import CFSG.ClassicalGroups.Orthogonal.Matrix
public import CFSG.LieType.Universal.Spin.Forms
public import TauCeti.LinearAlgebra.QuadraticForm.CartanDieudonne.SpecialOrthogonal

/-!
# Spinor norm of the big cell for `Ω⁺_{2n}(K)`, `K` finite of odd characteristic (`sqCell_odd`)

`Φ = (det, spinor norm)` (corpus `detSpinorNorm`) on the matrix isometry group; `Ω ≤ ker Φ`;
`Φ(Lev P) = (1, [det P])`; hence the Levi part of a big-cell element of `Ω` has square determinant.
Port of `POmegaMinus/SmallField/SpinNorm.lean`.
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix CFSG.LieType.Universal.Spin CFSG.ClassicalGroups.Orthogonal

variable {n : ℕ} {K : Type} [Field K]

theorem ogMem_SP (g : isoGrp (StatedQuadPlus n K)) :
    toLinEquiv (Fin n ⊕ Fin n) K g.1 ∈ TauCeti.QuadraticMap.orthogonalGroup (quadPlus n K) := by
  rw [TauCeti.QuadraticMap.mem_orthogonalGroup_iff]
  intro v
  rw [toLinEquiv_apply, coe_quadPlus]
  exact (mem_isoGrp_iff _ _).1 g.2 v

/-- the matrix isometry group maps to the corpus orthogonal group -/
@[expose] noncomputable def ogHomP_SP (n : ℕ) (K : Type) [Field K] :
    isoGrp (StatedQuadPlus n K) →*
      TauCeti.QuadraticMap.orthogonalGroup (quadPlus n K) :=
  MonoidHom.mk' (fun g => ⟨toLinEquiv (Fin n ⊕ Fin n) K g.1, ogMem_SP g⟩) (by
    intro g h
    apply Subtype.ext
    exact map_mul (toLinEquiv (Fin n ⊕ Fin n) K) g.1 h.1)

theorem ogHomP_coe_SP (g : isoGrp (StatedQuadPlus n K)) :
    ((ogHomP_SP n K g : TauCeti.QuadraticMap.orthogonalGroup (quadPlus n K)) :
      (Fin n ⊕ Fin n → K) ≃ₗ[K] (Fin n ⊕ Fin n → K)) = toLinEquiv (Fin n ⊕ Fin n) K g.1 := rfl



section vec

/-- `e₀ - c f₀` -/
@[expose] def u2P_SP (i0 : Fin n) (c : K) : Fin n ⊕ Fin n → K :=
  Pi.single (Sum.inl i0) 1 + (-c) • Pi.single (Sum.inr i0) 1

theorem Q_u2P_SP (i0 : Fin n) (c : K) : quadPlus n K (u2P_SP i0 c) = -c := by
  rw [quadPlus_apply]
  simp [u2P_SP, Pi.single_apply, Finset.sum_ite_eq']

theorem polar_u2P_SP (i0 : Fin n) (c : K) (x : Fin n ⊕ Fin n → K) :
    QuadraticMap.polar (quadPlus n K) x (u2P_SP i0 c) = x (Sum.inr i0) - c * x (Sum.inl i0) := by
  rw [polar_quadPlus]
  simp [u2P_SP, Pi.single_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_ite_eq']
  ring

end vec

section Odd

variable [Finite K] [Invertible (2 : K)]

/-- `Φ = (det, spinor norm)` on the matrix isometry group. -/
noncomputable abbrev PhiP_SP (n : ℕ) (K : Type) [Field K] [Finite K] [Invertible (2 : K)] :
    isoGrp (StatedQuadPlus n K) →* Kˣ × Multiplicative (TauCeti.SquareClassGroup K) :=
  (CFSG.ClassicalInvolution.detSpinorNorm (nondegenerate_quadPlus n K)).comp (ogHomP_SP n K)

/-- `ker Φ` as a subgroup of `GL`. -/
noncomputable def spinKerP_SP (n : ℕ) (K : Type) [Field K] [Finite K] [Invertible (2 : K)] :
    Subgroup (GL (Fin n ⊕ Fin n) K) :=
  (PhiP_SP n K).ker.map (isoGrp (StatedQuadPlus n K)).subtype

theorem mem_spinKerP_SP {g : GL (Fin n ⊕ Fin n) K} :
    g ∈ spinKerP_SP n K ↔ ∃ hg : g ∈ isoGrp (StatedQuadPlus n K), PhiP_SP n K ⟨g, hg⟩ = 1 := by
  unfold spinKerP_SP
  simp only [Subgroup.mem_map, MonoidHom.mem_ker, Subgroup.coe_subtype, Subtype.exists,
    exists_and_right, exists_eq_right]

theorem omega_le_spinKerP_SP : StatedOmega (StatedQuadPlus n K) ≤ spinKerP_SP n K := by
  rw [statedOmega_eq, Subgroup.commutator_le]
  intro p hp q hq
  show p * q * p⁻¹ * q⁻¹ ∈ spinKerP_SP n K
  have hc : p * q * p⁻¹ * q⁻¹ ∈ isoGrp (StatedQuadPlus n K) :=
    Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hp hq) (Subgroup.inv_mem _ hp))
      (Subgroup.inv_mem _ hq)
  rw [mem_spinKerP_SP]
  refine ⟨hc, ?_⟩
  have : (⟨p * q * p⁻¹ * q⁻¹, hc⟩ : isoGrp (StatedQuadPlus n K)) =
      ⟨p, hp⟩ * ⟨q, hq⟩ * ⟨p, hp⟩⁻¹ * ⟨q, hq⟩⁻¹ := rfl
  rw [this, map_mul, map_mul, map_mul, map_inv, map_inv,
    mul_comm (PhiP_SP n K ⟨p, hp⟩)]
  group

theorem lev_dGL_eq_SP (i0 : Fin n) (d : Kˣ)
    [Invertible (quadPlus n K (u2P_SP i0 1))] [Invertible (quadPlus n K (u2P_SP i0 ((d⁻¹ : Kˣ) : K)))] :
    ogHomP_SP n K ⟨levGL (dGLS i0 d), isoGrp_levGL _⟩ =
      TauCeti.QuadraticMap.reflectionOrthogonal (quadPlus n K) (u2P_SP i0 1) *
        TauCeti.QuadraticMap.reflectionOrthogonal (quadPlus n K) (u2P_SP i0 ((d⁻¹ : Kˣ) : K)) := by
  refine Subtype.ext (LinearEquiv.ext fun v => funext fun a => ?_)
  have h1 := Q_u2P_SP (K := K) i0 (1 : K)
  have h2 := Q_u2P_SP (K := K) i0 ((d⁻¹ : Kˣ) : K)
  rw [ogHomP_coe_SP, toLinEquiv_apply, Subgroup.coe_mul, LinearEquiv.mul_apply,
    TauCeti.QuadraticMap.coe_reflectionOrthogonal, TauCeti.QuadraticMap.coe_reflectionOrthogonal,
    TauCeti.QuadraticMap.reflection_apply_eq_sub_div, TauCeti.QuadraticMap.reflection_apply_eq_sub_div]
  show ((levGL (dGLS i0 d) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) *ᵥ v) a = _
  rw [levGL_dGLS_val, Matrix.mulVec_diagonal]
  rw [QuadraticMap.polar_comm _ (u2P_SP i0 ((d⁻¹ : Kˣ) : K)) v, QuadraticMap.polar_comm _ (u2P_SP i0 1)]
  simp only [QuadraticMap.polar_sub_left, QuadraticMap.polar_smul_left, polar_u2P_SP, h1, h2]
  have hd : (d : K) ≠ 0 := d.ne_zero
  rcases a with k | k
  · by_cases hk : k = i0
    · subst hk
      simp [u2P_SP, Pi.single_apply]
      field_simp
      ring
    · simp [u2P_SP, Pi.single_apply, hk]
  · by_cases hk : k = i0
    · subst hk
      simp [u2P_SP, Pi.single_apply]
      field_simp
      ring
    · simp [u2P_SP, Pi.single_apply, hk]

theorem sqc_inv_SP (d : Kˣ) :
    TauCeti.squareClassHom (K := K) d⁻¹ = TauCeti.squareClassHom (K := K) d := by
  have hk : d * d ∈ (TauCeti.squareClassHom (K := K)).ker := by
    rw [TauCeti.ker_squareClassHom, Subgroup.mem_square]
    exact ⟨d, by simp [sq]⟩
  have h : TauCeti.squareClassHom (K := K) d * TauCeti.squareClassHom (K := K) d = 1 := by
    rw [← map_mul]; exact hk
  rw [map_inv]
  exact inv_eq_of_mul_eq_one_right h

theorem Phi_lev_dGL_SP (i0 : Fin n) (d : Kˣ) :
    PhiP_SP n K ⟨levGL (dGLS i0 d), isoGrp_levGL _⟩ = (1, TauCeti.squareClassHom d) := by
  haveI : Invertible (quadPlus n K (u2P_SP i0 1)) :=
    invertibleOfNonzero (by rw [Q_u2P_SP]; exact neg_ne_zero.2 one_ne_zero)
  haveI : Invertible (quadPlus n K (u2P_SP i0 ((d⁻¹ : Kˣ) : K))) :=
    invertibleOfNonzero (by rw [Q_u2P_SP]; exact neg_ne_zero.2 (d⁻¹).ne_zero)
  show CFSG.ClassicalInvolution.detSpinorNorm (nondegenerate_quadPlus n K)
    (ogHomP_SP n K ⟨levGL (dGLS i0 d), isoGrp_levGL _⟩) = _
  rw [lev_dGL_eq_SP, map_mul, CFSG.ClassicalInvolution.detSpinorNorm_reflectionOrthogonal,
    CFSG.ClassicalInvolution.detSpinorNorm_reflectionOrthogonal]
  have hu1 : unitOfInvertible (quadPlus n K (u2P_SP i0 1)) = -1 :=
    Units.ext (by rw [val_unitOfInvertible, Q_u2P_SP]; simp)
  have hu2 : unitOfInvertible (quadPlus n K (u2P_SP i0 ((d⁻¹ : Kˣ) : K))) = -d⁻¹ :=
    Units.ext (by rw [val_unitOfInvertible, Q_u2P_SP]; simp)
  rw [hu1, hu2]
  ext
  · simp
  · simp only [Prod.snd_mul, ← map_mul, neg_mul_neg, one_mul]
    exact sqc_inv_SP d

theorem levGL_det_one_mem_SP (hn : 3 ≤ n) (M : GL (Fin n) K)
    (hM : (M : Matrix (Fin n) (Fin n) K).det = 1) :
    levGL M ∈ StatedOmega (StatedQuadPlus n K) := by
  have := levGL_sl_mem hn (⟨(M : Matrix (Fin n) (Fin n) K), hM⟩ : Matrix.SpecialLinearGroup (Fin n) K)
  have e : Matrix.SpecialLinearGroup.toGL
      (⟨(M : Matrix (Fin n) (Fin n) K), hM⟩ : Matrix.SpecialLinearGroup (Fin n) K) = M := Units.ext rfl
  rwa [e] at this

theorem det_dGL_SP (i0 : Fin n) (d : Kˣ) :
    ((dGLS i0 d : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).det = d := by
  rw [dGLS_val, Matrix.det_diagonal, Finset.prod_eq_single i0]
  · simp
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem Phi_lev_SP (hn : 3 ≤ n) (P : GL (Fin n) K) :
    PhiP_SP n K ⟨levGL P, isoGrp_levGL _⟩ = (1, TauCeti.squareClassHom (Matrix.GeneralLinearGroup.det P)) := by
  let i0 : Fin n := ⟨0, by omega⟩
  set d := Matrix.GeneralLinearGroup.det P with hd
  have hdet : ((P * (dGLS i0 d)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).det = 1 := by
    have h1 : ((dGLS i0 d)⁻¹ : GL (Fin n) K).1.det = (d : K)⁻¹ := by
      rw [dGLS_inv_val, Matrix.det_diagonal, Finset.prod_eq_single i0]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Units.val_mul, Matrix.det_mul, h1]
    have : (P : Matrix (Fin n) (Fin n) K).det = d := by
      rw [hd, Matrix.GeneralLinearGroup.val_det_apply]
    rw [this]
    exact mul_inv_cancel₀ d.ne_zero
  have hΩ := levGL_det_one_mem_SP hn _ hdet
  obtain ⟨hI, h1⟩ := (mem_spinKerP_SP).1 (omega_le_spinKerP_SP hΩ)
  have e : (⟨levGL P, isoGrp_levGL _⟩ : isoGrp (StatedQuadPlus n K)) =
      ⟨levGL (P * (dGLS i0 d)⁻¹), hI⟩ * ⟨levGL (dGLS i0 d), isoGrp_levGL _⟩ := by
    apply Subtype.ext
    show levGL P = levGL (P * (dGLS i0 d)⁻¹) * levGL (dGLS i0 d)
    rw [← levGL_mul, inv_mul_cancel_right]
  rw [e, map_mul, h1, one_mul, Phi_lev_dGL_SP]

/-- **`SQCell` in odd characteristic**: the top-left block of an element of `Ω⁺` has square determinant. -/
theorem sqCell_of_odd (hn : 3 ≤ n) : SQCell n K := by
  intro g hg hdet
  obtain ⟨P, B, C, hB, hC, e, hP⟩ := cell_decomp g (statedOmega_le_isoGrp _ hg) hdet
  obtain ⟨s, hs⟩ := exists_siegelRegular n hn K
  have hlow := omega_le_spinKerP_SP (lowGL_mem_omega hs hC)
  have hup := omega_le_spinKerP_SP (upGL_mem_omega hs.1 hB)
  have hg' := omega_le_spinKerP_SP hg
  have hlev : levGL P ∈ spinKerP_SP n K := by
    have := (spinKerP_SP n K).mul_mem ((spinKerP_SP n K).mul_mem ((spinKerP_SP n K).inv_mem hlow) hg')
      ((spinKerP_SP n K).inv_mem hup)
    have e2 : (lowGL C)⁻¹ * g * (upGL B)⁻¹ = levGL P := by
      rw [e]; group
    rwa [e2] at this
  obtain ⟨hI, hΦ⟩ := (mem_spinKerP_SP).1 hlev
  have h3 := Phi_lev_SP hn P
  have : (⟨levGL P, hI⟩ : isoGrp (StatedQuadPlus n K)) = ⟨levGL P, isoGrp_levGL _⟩ := rfl
  rw [this, hΦ] at h3
  have h4 := congrArg Prod.snd h3
  simp only [Prod.snd_one] at h4
  have h5 : Matrix.GeneralLinearGroup.det P ∈ (TauCeti.squareClassHom (K := K)).ker := h4.symm
  rw [TauCeti.ker_squareClassHom, Subgroup.mem_square] at h5
  obtain ⟨r, hr⟩ := h5
  have hsqP : IsSquare ((P : Matrix (Fin n) (Fin n) K).det) :=
    ⟨r, by simpa [Matrix.GeneralLinearGroup.val_det_apply, sq] using (congrArg Units.val hr.symm).symm⟩
  rw [hP, Matrix.det_transpose, Matrix.det_nonsing_inv] at hsqP
  have hu : (Ring.inverse (toBlocks₁₁ (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)).det) =
      ((toBlocks₁₁ (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)).det)⁻¹ := by
    rw [Ring.inverse_eq_inv']
  rw [hu] at hsqP
  exact isSquare_inv.mp hsqP

end Odd

end CFSG.LeanEval.Ore
