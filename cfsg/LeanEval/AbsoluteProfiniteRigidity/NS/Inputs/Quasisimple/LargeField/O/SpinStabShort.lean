module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.SpinStabGen
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.SpinStabLev
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.SpinStabMinus
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.SpinSim
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.SpinEichler
public import CFSG.ClassicalInvolution.Models.TwistedPairs.SpinMinus

/-!
# Stability of the short-root `SL₂(q²)`'s of `Spin⁻_{2n}` (node `om_lf_spinstab_short`)
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.O

open Matrix NikolovSegal.Quasisimple.Width.Om CFSG.Open CFSG.Assembly.LowTwoRank QuadraticMap

variable {K : Type} [Field K]

section Gen

variable [Finite K] {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ]

theorem sim_reindex (e : ι ≃ OI m κ) {Q₁ : (ι → K) → K} (M₀ : Matrix κ κ K)
    (h : ∀ v, Qf M₀ v = Q₁ (fun i => v (e i))) {ℓ : GL (OI m κ) K} {σ : K ≃+* K} {ν : K}
    (hs : ∀ w : OI m κ → K, Qf M₀ ((ℓ : Matrix (OI m κ) (OI m κ) K) *ᵥ fun i => σ (w i)) =
      ν * σ (Qf M₀ w)) (v : ι → K) :
    Q₁ ((Matrix.reindex e.symm e.symm (ℓ : Matrix (OI m κ) (OI m κ) K)) *ᵥ fun i => σ (v i)) =
      ν * σ (Q₁ v) := by
  have hv : ∀ u : ι → K, Q₁ u = Qf M₀ (fun j => u (e.symm j)) := fun u => by
    rw [h]; simp
  rw [hv, hv]
  have := hs (fun j => v (e.symm j))
  convert this using 2
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← Equiv.sum_comp e.symm]
  simp

end Gen


section Gen2

variable [Finite K] {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ]

theorem D_eich {G : Type} [Group G] (S : G →* GL ι K) {Q₁ : (ι → K) → K}
    (hS : ∀ g, S g ∈ StatedOmega Q₁) (e : ι ≃ OI m κ) (M₀ : Matrix κ κ K)
    (h : ∀ v, Qf M₀ v = Q₁ (fun i => v (e i))) {ℓ : GL (OI m κ) K} {σ : K ≃+* K}
    (hℓ : OHs M₀ ℓ σ) (Qq : QuadraticMap K (ι → K) K) (hQq : ⇑Qq = Q₁) {ν : K} (hν0 : ν ≠ 0)
    (hs : ∀ w : OI m κ → K, Qf M₀ ((ℓ : Matrix (OI m κ) (OI m κ) K) *ᵥ fun i => σ (w i)) =
      ν * σ (Qf M₀ w)) (g : G) (u w : ι → K)
    (hg : ∀ v, (S g : Matrix ι ι K) *ᵥ v = eich Qq u w v) :
    ∃ x'' : StatedOmega Q₁,
      obr_tr (uU e M₀ h).symm (omDesc M₀ hℓ)
        ((⟨S g, hS g⟩ : StatedOmega Q₁) : StatedProj (StatedOmega Q₁)) =
        (x'' : StatedProj (StatedOmega Q₁)) ∧
      ∀ v, ((x'' : GL ι K) : Matrix ι ι K) *ᵥ v =
        eich Qq (Matrix.reindex e.symm e.symm (ℓ : Matrix (OI m κ) (OI m κ) K) *ᵥ fun i => σ (u i))
          (ν⁻¹ • (Matrix.reindex e.symm e.symm (ℓ : Matrix (OI m κ) (OI m κ) K) *ᵥ
            fun i => σ (w i))) v := by
  obtain ⟨x'', hx1, hx2⟩ := D_mk_mat e M₀ h hℓ ⟨S g, hS g⟩
  refine ⟨x'', hx1, fun v => ?_⟩
  have hdet : IsUnit (Matrix.reindex e.symm e.symm (ℓ : Matrix (OI m κ) (OI m κ) K)).det := by
    rw [Matrix.reindex_apply, Matrix.det_submatrix_equiv_self]
    exact (Matrix.isUnits_det_units ℓ)
  refine eichler_conj Qq σ ν hν0 _ hdet (fun v => ?_) u w (S g : Matrix ι ι K) ((x'' : GL ι K) : Matrix ι ι K) hg hx2 v
  rw [show Qq (Matrix.reindex e.symm e.symm (ℓ : Matrix (OI m κ) (OI m κ) K) *ᵥ fun i => σ (v i)) = Q₁ _ from congrFun hQq _,
    show Qq v = Q₁ v from congrFun hQq v]
  exact sim_reindex e M₀ h hs v

end Gen2


section Mn

open CFSG.LieType.Universal.Spin CFSG.LieType.Universal.Spin.Twisted

variable (n : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]

theorem eich_smul_left (Q : QuadraticMap K (ι → K) K) (c : K) (u w v : ι → K) :
    eich Q (c • u) w v = eich Q u (c • w) v := by
  unfold eich
  simp only [polar_smul_right, QuadraticMap.map_smul, smul_smul]
  match_scalars <;> ring

theorem levL_eVec (a b : Fin (n - 1) → Kˣ) (H : GL (Fin 2) K) (k : Fin (n - 1)) :
    Matrix.reindex (obr_eXYZ (n - 1) (Fin 2)).symm (obr_eXYZ (n - 1) (Fin 2)).symm
        (levGL a b H : Matrix (OI (n - 1) (Fin 2)) (OI (n - 1) (Fin 2)) K) *ᵥ eVec n k =
      (a k : K) • eVec n k := by
  ext r
  have := (lev_hcol (obr_eXYZ (n - 1) (Fin 2)) a b H (.inl k) (.inr (.inl k)) k rfl rfl r).1
  simp only [Matrix.mulVec, dotProduct, eVec, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Pi.smul_apply, smul_eq_mul]
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  simp only [Equiv.symm_symm]
  rw [this]

theorem levL_fVec (a b : Fin (n - 1) → Kˣ) (H : GL (Fin 2) K) (k : Fin (n - 1)) :
    Matrix.reindex (obr_eXYZ (n - 1) (Fin 2)).symm (obr_eXYZ (n - 1) (Fin 2)).symm
        (levGL a b H : Matrix (OI (n - 1) (Fin 2)) (OI (n - 1) (Fin 2)) K) *ᵥ fVec n k =
      (b k : K) • fVec n k := by
  ext r
  have := (lev_hcol (obr_eXYZ (n - 1) (Fin 2)) a b H (.inl k) (.inr (.inl k)) k rfl rfl r).2
  simp only [Matrix.mulVec, dotProduct, fVec, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Pi.smul_apply, smul_eq_mul]
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  simp only [Equiv.symm_symm]
  rw [this]

theorem levL_planeVec (a b : Fin (n - 1) → Kˣ) (H : GL (Fin 2) K) (w : Fin 2 → K) :
    Matrix.reindex (obr_eXYZ (n - 1) (Fin 2)).symm (obr_eXYZ (n - 1) (Fin 2)).symm
        (levGL a b H : Matrix (OI (n - 1) (Fin 2)) (OI (n - 1) (Fin 2)) K) *ᵥ planeVec n w =
      planeVec n ((H : Matrix (Fin 2) (Fin 2) K) *ᵥ w) := by
  ext r
  rcases r with i | i | s
  · simp [Matrix.mulVec, dotProduct, planeVec, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.reindex_apply, levGL_val, obr_eXYZ]
  · simp [Matrix.mulVec, dotProduct, planeVec, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.reindex_apply, levGL_val, obr_eXYZ]
  · simp [Matrix.mulVec, dotProduct, planeVec, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.reindex_apply, levGL_val, obr_eXYZ]

end Mn


section DShort

open CFSG.LieType.Universal.Spin CFSG.LieType.Universal.Spin.Twisted
open CFSG.LieType.Steinberg

variable [Finite K]

theorem spinMatrix_shortPos_mulVec (n : ℕ) {b c : K} (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0)
    (k : Fin (n - 1)) (a : Fin 2 → K) (v : Vm n K) :
    (spinMatrix (quadMinus n K b c) (shortPosHom n hirr k (.ofAdd a)) :
        Matrix (Fin (n - 1) ⊕ Fin (n - 1) ⊕ Fin 2) (Fin (n - 1) ⊕ Fin (n - 1) ⊕ Fin 2) K) *ᵥ v =
      eich (quadMinus n K b c) (eVec n k) (planeVec n a) v := by
  rw [spinMatrix_mulVec, spinAction_shortPosHom]
  unfold eich
  rw [quadMinus_planeVec']

theorem spinMatrix_shortNeg_mulVec (n : ℕ) {b c : K} (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0)
    (k : Fin (n - 1)) (a : Fin 2 → K) (v : Vm n K) :
    (spinMatrix (quadMinus n K b c) (shortNegHom n hirr k (.ofAdd a)) :
        Matrix (Fin (n - 1) ⊕ Fin (n - 1) ⊕ Fin 2) (Fin (n - 1) ⊕ Fin (n - 1) ⊕ Fin 2) K) *ᵥ v =
      eich (quadMinus n K b c) (fVec n k) (planeVec n a) v := by
  rw [spinMatrix_mulVec, spinAction_shortNegHom]
  unfold eich
  rw [quadMinus_planeVec']


theorem minus_D_short (n : ℕ) (hn : 4 ≤ n) (b c : K)
    (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0) {σ : K ≃+* K} {δ ν : Kˣ} {H : GL (Fin 2) K}
    (h : OHs (obr_M₀minus b c) (stdLev (m := n - 1) 1 1 δ ν H) σ)
    (hs : ∀ w : OI (n - 1) (Fin 2) → K, Qf (obr_M₀minus b c)
      (((stdLev (m := n - 1) 1 1 δ ν H : GL (OI (n - 1) (Fin 2)) K) :
        Matrix (OI (n - 1) (Fin 2)) (OI (n - 1) (Fin 2)) K) *ᵥ (fun i => σ (w i))) =
        (ν : K) * σ (Qf (obr_M₀minus b c) w))
    (k : Fin (n - 1)) (pos : Bool) (a : Fin 2 → K) :
    ∃ a' : Fin 2 → K,
      obr_tr (obr_minusUnif n K b c).symm (omDesc (obr_M₀minus b c) h)
        (spinToStatedProj (quadMinus n K b c) (range_spinMatrix_quadMinus hn hirr)
          (if pos then shortPosHom n hirr k (.ofAdd a) else shortNegHom n hirr k (.ofAdd a))) =
      spinToStatedProj (quadMinus n K b c) (range_spinMatrix_quadMinus hn hirr)
          (if pos then shortPosHom n hirr k (.ofAdd a') else shortNegHom n hirr k (.ofAdd a')) := by
  set g : spinGroup (quadMinus n K b c) :=
    if pos then shortPosHom n hirr k (.ofAdd a) else shortNegHom n hirr k (.ofAdd a) with hg
  set u : Vm n K := if pos then eVec n k else fVec n k with hu
  have hgv : ∀ v, (spinMatrix (quadMinus n K b c) g :
      Matrix (Fin (n - 1) ⊕ Fin (n - 1) ⊕ Fin 2) (Fin (n - 1) ⊕ Fin (n - 1) ⊕ Fin 2) K) *ᵥ v =
        eich (quadMinus n K b c) u (planeVec n a) v := by
    intro v
    rw [hg, hu]
    split_ifs
    · exact spinMatrix_shortPos_mulVec n hirr k a v
    · exact spinMatrix_shortNeg_mulVec n hirr k a v
  obtain ⟨x'', hx1, hx2⟩ := D_eich (spinMatrix (quadMinus n K b c))
    (Q₁ := StatedQuadMinus n K b c)
    (fun g => spinMatrix_mem_of_range_eq _ (range_spinMatrix_quadMinus hn hirr) g)
    (obr_eXYZ (n - 1) (Fin 2)) (obr_M₀minus b c) (obr_minusUnif_Q n b c) h (quadMinus n K b c)
    (coe_quadMinus n K b c) (ν.ne_zero) hs g u (planeVec n a) hgv
  rw [stdLev_one_eq] at hx2
  have hu' : (Matrix.reindex (obr_eXYZ (n - 1) (Fin 2)).symm (obr_eXYZ (n - 1) (Fin 2)).symm
      (levGL (m := n - 1) (stdA δ) (fun j => ν * (stdA δ j)⁻¹) H : Matrix (OI (n - 1) (Fin 2))
        (OI (n - 1) (Fin 2)) K)) *ᵥ (fun i => σ (u i)) =
      (if pos then (stdA δ k : K) else ((ν * (stdA δ k)⁻¹ : Kˣ) : K)) • u := by
    have h1 : (fun i => σ (u i)) = u := by
      funext i; rw [hu]; split_ifs <;> simp [eVec, fVec, Pi.single_apply] <;> split_ifs <;> simp
    rw [h1, hu]
    split_ifs
    · exact levL_eVec n _ _ H k
    · exact levL_fVec n _ _ H k
  have hw' : (Matrix.reindex (obr_eXYZ (n - 1) (Fin 2)).symm (obr_eXYZ (n - 1) (Fin 2)).symm
      (levGL (m := n - 1) (stdA δ) (fun j => ν * (stdA δ j)⁻¹) H : Matrix (OI (n - 1) (Fin 2))
        (OI (n - 1) (Fin 2)) K)) *ᵥ (fun i => σ (planeVec n a i)) =
      planeVec n ((H : Matrix (Fin 2) (Fin 2) K) *ᵥ fun t => σ (a t)) := by
    have h1 : (fun i => σ (planeVec n a i)) = planeVec n (fun t => σ (a t)) := by
      funext i; rcases i with i | i | t <;> simp [planeVec]
    rw [h1]
    exact levL_planeVec n _ _ H _
  set lam : K := if pos then (stdA δ k : K) else ((ν * (stdA δ k)⁻¹ : Kˣ) : K) with hlam
  set a' : Fin 2 → K := (lam * (ν : K)⁻¹) • ((H : Matrix (Fin 2) (Fin 2) K) *ᵥ fun t => σ (a t))
    with ha'
  refine ⟨a', ?_⟩
  have hg' : ∀ v, (spinMatrix (quadMinus n K b c)
      (if pos then shortPosHom n hirr k (.ofAdd a') else shortNegHom n hirr k (.ofAdd a')) :
      Matrix (Fin (n - 1) ⊕ Fin (n - 1) ⊕ Fin 2) (Fin (n - 1) ⊕ Fin (n - 1) ⊕ Fin 2) K) *ᵥ v =
        eich (quadMinus n K b c) u (planeVec n a') v := by
    intro v
    rw [hu]
    split_ifs
    · exact spinMatrix_shortPos_mulVec n hirr k a' v
    · exact spinMatrix_shortNeg_mulVec n hirr k a' v
  rw [spinToStatedProj_apply, spinToStatedProj_apply, obr_minusUnif_eq, hx1]
  congr 1
  apply Subtype.ext
  apply Units.ext
  refine Matrix.ext_iff_mulVec.mpr fun v => ?_
  rw [hx2 v, hg' v, hu', hw', eich_smul_left]
  congr 1
  rw [ha', planeVec_smul, smul_smul]


theorem spinStab_short (n : ℕ) (hn : 4 ≤ n) (b c : K)
    (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0) (hK4 : 4 ≤ Nat.card K)
    (β : MulAut (spinGroup (quadMinus n K b c))) :
    haveI := fact_shortField hirr
    haveI := finite_shortField (b := b) (c := c)
    ∃ cc : spinGroup (quadMinus n K b c), ∀ (k : Fin (n - 1)) (x : spinGroup (quadMinus n K b c)),
      x ∈ (CFSG.ClassicalInvolution.Models.TwistedPairs.shortBlock hirr n k).range ↔
        (β * MulAut.conj cc) x ∈ (CFSG.ClassicalInvolution.Models.TwistedPairs.shortBlock hirr n k).range := by
  classical
  haveI := fact_shortField hirr
  haveI := finite_shortField (b := b) (c := c)
  obtain ⟨g, σ, δ, ν, H, h, hs, hx⟩ := spin_aut_std_minus_sim n hn b c hirr β
  obtain ⟨hqs, -, hqk⟩ := spinToStatedProj_quadMinus (n := n) (K := K) hn hirr
  haveI : Finite (spinGroup (quadMinus n K b c)) :=
    finite_spinGroup_of_ker _ (coe_ker_spinMatrix_quadMinus hirr)
  set π := spinToStatedProj (quadMinus n K b c) (range_spinMatrix_quadMinus hn hirr) with hπ
  set D := obr_tr (obr_minusUnif n K b c).symm (omDesc (obr_M₀minus b c) h) with hD
  obtain ⟨cc, hc⟩ := hqs (D.symm g⁻¹)
  refine ⟨cc, fun k x => ?_⟩
  have hφ : ∀ x, π ((β * MulAut.conj cc) x) = D (π x) := by
    intro x
    rw [MulAut.mul_apply, MulAut.conj_apply, hx, MulAut.mul_apply, MulAut.conj_apply]
    simp only [map_mul, map_inv, hc, MulEquiv.apply_symm_apply]
    group
  have hcard : 4 ≤ Nat.card (ShortField b c) := CFSG.ClassicalInvolution.Models.TwistedPairs.four_le_card_shortField'
  have hperf := CFSG.ClassicalInvolution.sl2_isPerfect hcard
  have hU : ∀ t : ShortField b c, CFSG.ClassicalInvolution.Models.TwistedPairs.shortBlock hirr n k
      (upperSL2 t) = shortPosHom n hirr k (.ofAdd (fieldCoord t)) := fun t => by
    rw [← CFSG.ClassicalInvolution.WeakCT.tv01_eq_upperSL2,
      CFSG.ClassicalInvolution.Models.TwistedPairs.shortBlock_tv01]
  have hL : ∀ t : ShortField b c, CFSG.ClassicalInvolution.Models.TwistedPairs.shortBlock hirr n k
      (lowerSL2 t) = shortNegHom n hirr k (.ofAdd (starCoord t)) := fun t => by
    rw [← CFSG.ClassicalInvolution.WeakCT.tv10_eq_lowerSL2,
      CFSG.ClassicalInvolution.Models.TwistedPairs.shortBlock_tv10]
  refine stab_range_of_roots π hqk.le D (β * MulAut.conj cc) hφ _ hperf (fun t => ?_) (fun t => ?_) x
  · obtain ⟨a', ha'⟩ := minus_D_short n hn b c hirr h hs k true (fieldCoord t)
    simp only [if_true] at ha'
    refine ⟨CFSG.ClassicalInvolution.Models.TwistedPairs.shortBlock hirr n k
      (upperSL2 (⟨a' 0, a' 1⟩ : ShortField b c)), ⟨_, rfl⟩, ?_⟩
    have hf : fieldCoord (⟨a' 0, a' 1⟩ : ShortField b c) = a' := by
      ext j; fin_cases j <;> rfl
    rw [hU t, hU ⟨a' 0, a' 1⟩, hf]
    exact ha'
  · obtain ⟨a', ha'⟩ := minus_D_short n hn b c hirr h hs k false (starCoord t)
    simp only [Bool.false_eq_true, if_false] at ha'
    refine ⟨CFSG.ClassicalInvolution.Models.TwistedPairs.shortBlock hirr n k
      (lowerSL2 (⟨-(a' 0) - b * a' 1, a' 1⟩ : ShortField b c)), ⟨_, rfl⟩, ?_⟩
    have hf : starCoord (⟨-(a' 0) - b * a' 1, a' 1⟩ : ShortField b c) = a' := by
      ext j; fin_cases j
      · show -(-(a' 0) - b * a' 1 + b * a' 1) = a' 0
        ring
      · rfl
    rw [hL t, hL ⟨-(a' 0) - b * a' 1, a' 1⟩, hf]
    exact ha'

end DShort

end NikolovSegal.Quasisimple.LargeField.O
