module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.SpinAut
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.SpinStabMat
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.SpinBlock

/-!
# Action of the standard automorphism on stated matrices (node `om_lf_spinstab`)
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.O

open Matrix NikolovSegal.Quasisimple.Width.Om CFSG.Open CFSG.Assembly.LowTwoRank

variable {K : Type} [Field K]

theorem obr_projCongrEq_mk {ι : Type} [Fintype ι] [DecidableEq ι] {H H' : Subgroup (GL ι K)}
    (h : H = H') (x : H) :
    obr_projCongrEq h (x : StatedProj H) = ((⟨x.1, h ▸ x.2⟩ : H') : StatedProj H') := by
  subst h; rfl

theorem obr_reindexProj_mk {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    [DecidableEq ι₂] (e : ι₁ ≃ ι₂) {Q₁ : (ι₁ → K) → K} {Q₂ : (ι₂ → K) → K}
    (h : ∀ v, Q₂ v = Q₁ (fun i => v (e i))) (x : StatedOmega Q₁) :
    ∃ y : StatedOmega Q₂, (y : GL ι₂ K) = obr_gl e x ∧
      obr_reindexProj e h (x : StatedProj (StatedOmega Q₁)) = (y : StatedProj (StatedOmega Q₂)) :=
  ⟨⟨obr_gl e x, by rw [← obr_gl_map e h]; exact ⟨x, x.2, rfl⟩⟩, rfl, rfl⟩

section Unif

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- the uniform transport of `obr_oddUnif`/`obr_plusUnif`/`obr_minusUnif` -/
@[expose] noncomputable def uU (e : ι ≃ OI m κ) {Q₁ : (ι → K) → K} (M₀ : Matrix κ κ K)
    (h : ∀ v, Qf M₀ v = Q₁ (fun i => v (e i))) :
    StatedProj (StatedOmega Q₁) ≃* StatedProj (OmG m M₀) :=
  (obr_reindexProj e h).trans (obr_projCongrEq (obr_statedOmega_Qf M₀))

theorem uU_mk (e : ι ≃ OI m κ) {Q₁ : (ι → K) → K} (M₀ : Matrix κ κ K)
    (h : ∀ v, Qf M₀ v = Q₁ (fun i => v (e i))) (x : StatedOmega Q₁) :
    ∃ y : OmG m M₀, (y : GL (OI m κ) K) = obr_gl e x ∧
      uU e M₀ h (x : StatedProj (StatedOmega Q₁)) = (y : StatedProj (OmG m M₀)) := by
  obtain ⟨y, hy1, hy2⟩ := obr_reindexProj_mk e h x
  refine ⟨⟨y.1, by rw [← obr_statedOmega_Qf M₀]; exact y.2⟩, hy1, ?_⟩
  show obr_projCongrEq _ (obr_reindexProj e h _) = _
  rw [hy2, obr_projCongrEq_mk]

theorem uU_symm_mk (e : ι ≃ OI m κ) {Q₁ : (ι → K) → K} (M₀ : Matrix κ κ K)
    (h : ∀ v, Qf M₀ v = Q₁ (fun i => v (e i))) (z : OmG m M₀) :
    ∃ x : StatedOmega Q₁, obr_gl e x = (z : GL (OI m κ) K) ∧
      (uU e M₀ h).symm (z : StatedProj (OmG m M₀)) = (x : StatedProj (StatedOmega Q₁)) := by
  have hz : (z : GL (OI m κ) K) ∈ (StatedOmega Q₁).map (obr_gl e).toMonoidHom := by
    rw [obr_gl_map e h, obr_statedOmega_Qf]; exact z.2
  obtain ⟨x, hx, hxz⟩ := Subgroup.mem_map.1 hz
  refine ⟨⟨x, hx⟩, hxz, ?_⟩
  obtain ⟨y, hy1, hy2⟩ := uU_mk e M₀ h ⟨x, hx⟩
  rw [MulEquiv.symm_apply_eq, hy2]
  have : y = z := Subtype.ext (hy1.trans hxz)
  rw [this]

theorem D_mk [Finite K] (e : ι ≃ OI m κ) {Q₁ : (ι → K) → K} (M₀ : Matrix κ κ K)
    (h : ∀ v, Qf M₀ v = Q₁ (fun i => v (e i))) {ℓ : GL (OI m κ) K} {σ : K ≃+* K}
    (hℓ : OHs M₀ ℓ σ) (x : StatedOmega Q₁) :
    ∃ x'' : StatedOmega Q₁, obr_gl e x'' = omAut ℓ σ (obr_gl e x) ∧
      obr_tr (uU e M₀ h).symm (omDesc M₀ hℓ) (x : StatedProj (StatedOmega Q₁)) =
        (x'' : StatedProj (StatedOmega Q₁)) := by
  obtain ⟨y, hy1, hy2⟩ := uU_mk e M₀ h x
  obtain ⟨x'', hx1, hx2⟩ := uU_symm_mk e M₀ h (omRes M₀ hℓ y)
  refine ⟨x'', by rw [hx1, omRes_val, hy1], ?_⟩
  show (uU e M₀ h).symm (omDesc M₀ hℓ (uU e M₀ h (x : StatedProj (StatedOmega Q₁)))) = _
  rw [hy2]
  exact (congrArg (uU e M₀ h).symm (omDesc_mk M₀ hℓ y)).trans hx2

/-- stated-level form of `D_mk`: `x'' L = L σ(x)` with `L = ℓ` reindexed -/
theorem D_mk_mat [Finite K] (e : ι ≃ OI m κ) {Q₁ : (ι → K) → K} (M₀ : Matrix κ κ K)
    (h : ∀ v, Qf M₀ v = Q₁ (fun i => v (e i))) {ℓ : GL (OI m κ) K} {σ : K ≃+* K}
    (hℓ : OHs M₀ ℓ σ) (x : StatedOmega Q₁) :
    ∃ x'' : StatedOmega Q₁,
      obr_tr (uU e M₀ h).symm (omDesc M₀ hℓ) (x : StatedProj (StatedOmega Q₁)) =
        (x'' : StatedProj (StatedOmega Q₁)) ∧
      ((x'' : GL ι K) : Matrix ι ι K) * Matrix.reindex e.symm e.symm (ℓ : Matrix (OI m κ) (OI m κ) K) =
        Matrix.reindex e.symm e.symm (ℓ : Matrix (OI m κ) (OI m κ) K) *
          ((x : GL ι K) : Matrix ι ι K).map σ := by
  obtain ⟨x'', hx1, hx2⟩ := D_mk e M₀ h hℓ x
  refine ⟨x'', hx2, ?_⟩
  have hv := congrArg (fun g : GL (OI m κ) K => (g : Matrix (OI m κ) (OI m κ) K)) hx1
  simp only [obr_gl_val, omAut_apply, omTw, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mul,
    coe_omMap] at hv
  have hl : (((ℓ⁻¹ : GL (OI m κ) K) : Matrix (OI m κ) (OI m κ) K)) *
      (ℓ : Matrix (OI m κ) (OI m κ) K) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hv2 : Matrix.reindex e e ((x'' : GL ι K) : Matrix ι ι K) *
      (ℓ : Matrix (OI m κ) (OI m κ) K) = (ℓ : Matrix (OI m κ) (OI m κ) K) *
        (Matrix.reindex e e ((x : GL ι K) : Matrix ι ι K)).map σ := by
    rw [hv, Matrix.mul_assoc, hl, Matrix.mul_one]
  have hm : ∀ A B : Matrix (OI m κ) (OI m κ) K, Matrix.reindex e.symm e.symm (A * B) =
      Matrix.reindex e.symm e.symm A * Matrix.reindex e.symm e.symm B := fun A B => by
    simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
  have := congrArg (Matrix.reindex e.symm e.symm) hv2
  have hmap : ∀ A : Matrix (OI m κ) (OI m κ) K, Matrix.reindex e.symm e.symm (A.map σ) =
      (Matrix.reindex e.symm e.symm A).map σ := fun A => by ext; rfl
  simp only [hm, hmap] at this
  simpa [Matrix.reindex_apply, Matrix.submatrix_submatrix] using this

end Unif

end NikolovSegal.Quasisimple.LargeField.O

namespace NikolovSegal.Quasisimple.LargeField.O

open Matrix NikolovSegal.Quasisimple.Width.Om CFSG.Open CFSG.Assembly.LowTwoRank CFSG.LieType.Steinberg.SpinFrame

section Root

variable {K : Type} [Field K] [Finite K] {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {κ : Type}
  [Fintype κ] [DecidableEq κ] {n : ℕ}

theorem map_longMat (τ : K ≃+* K) (idx : Fin n → Bool → ι) (i j : Fin n) (s t : Bool) :
    (longMat K idx i j s t).map τ = longMat K idx i j s t := by
  ext r q
  simp only [longMat, Matrix.map_apply, Matrix.sub_apply, Matrix.single_apply]
  split_ifs <;> simp

/-- **Action of the standard automorphism on a long-root element**. -/
theorem D_root {G : Type} [Group G] (S : G →* GL ι K) {Q₁ : (ι → K) → K}
    (hS : ∀ g, S g ∈ StatedOmega Q₁) (e : ι ≃ OI m κ) (M₀ : Matrix κ κ K)
    (h : ∀ v, Qf M₀ v = Q₁ (fun i => v (e i))) {ℓ : GL (OI m κ) K} {σ : K ≃+* K}
    (hℓ : OHs M₀ ℓ σ) (idx : Fin n → Bool → ι) (R : ∀ i j : Fin n, i ≠ j → Bool → Bool → K → G)
    (hR : ∀ i j hij s t c, ((S (R i j hij s t c) : GL ι K) : Matrix ι ι K) =
      1 + c • longMat K idx i j s t)
    (lam : Fin n → Bool → K) (ν : K) (hν0 : ν ≠ 0) (P : Fin n → Prop)
    (hν : ∀ i, P i → ∀ s, lam i s * lam i (!s) = ν)
    (hcol : ∀ i, P i → ∀ s r, (ℓ : Matrix (OI m κ) (OI m κ) K) (e r) (e (idx i s)) =
      if r = idx i s then lam i s else 0)
    (hrow : ∀ i, P i → ∀ s q, (ℓ : Matrix (OI m κ) (OI m κ) K) (e (idx i s)) (e q) =
      if q = idx i s then lam i s else 0)
    (i j : Fin n) (hi : P i) (hj : P j) (hij : i ≠ j) (s t : Bool) (c : K) :
    ∃ c' : K, obr_tr (uU e M₀ h).symm (omDesc M₀ hℓ)
        ((⟨S (R i j hij s t c), hS _⟩ : StatedOmega Q₁) : StatedProj (StatedOmega Q₁)) =
      ((⟨S (R i j hij s t c'), hS _⟩ : StatedOmega Q₁) : StatedProj (StatedOmega Q₁)) := by
  obtain ⟨x'', hx1, hx2⟩ := D_mk_mat e M₀ h hℓ ⟨S (R i j hij s t c), hS _⟩
  set L : Matrix ι ι K := Matrix.reindex e.symm e.symm (ℓ : Matrix (OI m κ) (OI m κ) K) with hL
  have hLe : ∀ r q, L r q = (ℓ : Matrix (OI m κ) (OI m κ) K) (e r) (e q) := fun r q => rfl
  have hroot := root_conj L σ idx lam P (fun i hi s r => by rw [hLe]; exact hcol i hi s r)
    (fun i hi s q => by rw [hLe]; exact hrow i hi s q) ν hν0 hν i j hi hj s t c
  set c' := ν⁻¹ * lam i s * lam j t * σ c with hc'
  refine ⟨c', ?_⟩
  rw [hx1]
  congr 1
  apply Subtype.ext
  apply Units.ext
  show ((x'' : GL ι K) : Matrix ι ι K) = _
  have hxm := hR i j hij s t c
  have hxm' := hR i j hij s t c'
  have hmap : ((1 + c • longMat K idx i j s t : Matrix ι ι K).map σ) =
      1 + σ c • longMat K idx i j s t := by
    ext r q
    have hh := congrFun (congrFun (map_longMat σ idx i j s t) r) q
    simp only [Matrix.map_apply] at hh
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add,
      map_mul, hh]
    by_cases hrq : r = q <;> simp [Matrix.one_apply, hrq]
  have h1 : ((x'' : GL ι K) : Matrix ι ι K) * L = (1 + c' • longMat K idx i j s t) * L := by
    rw [hx2, hxm, hmap]
    exact hroot
  have hLinv : L * Matrix.reindex e.symm e.symm
      (((ℓ⁻¹ : GL (OI m κ) K) : Matrix (OI m κ) (OI m κ) K)) = 1 := by
    have h0 : (ℓ : Matrix (OI m κ) (OI m κ) K) * (((ℓ⁻¹ : GL (OI m κ) K)) :
        Matrix (OI m κ) (OI m κ) K) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have h2 := congrArg (Matrix.reindex e.symm e.symm) h0
    simpa [hL, Matrix.reindex_apply, Matrix.submatrix_mul_equiv] using h2
  have := congrArg (· * Matrix.reindex e.symm e.symm
      (((ℓ⁻¹ : GL (OI m κ) K) : Matrix (OI m κ) (OI m κ) K))) h1
  simp only [Matrix.mul_assoc, hLinv, Matrix.mul_one] at this
  rw [this, hxm']

/-- **Action of the standard automorphism on a long-root element, monomial version**
(the Levi element may swap the two coordinates of some frame pairs). -/
theorem D_root_mono {G : Type} [Group G] (S : G →* GL ι K) {Q₁ : (ι → K) → K}
    (hS : ∀ g, S g ∈ StatedOmega Q₁) (e : ι ≃ OI m κ) (M₀ : Matrix κ κ K)
    (h : ∀ v, Qf M₀ v = Q₁ (fun i => v (e i))) {ℓ : GL (OI m κ) K} {σ : K ≃+* K}
    (hℓ : OHs M₀ ℓ σ) (idx : Fin n → Bool → ι) (R : ∀ i j : Fin n, i ≠ j → Bool → Bool → K → G)
    (hR : ∀ i j hij s t c, ((S (R i j hij s t c) : GL ι K) : Matrix ι ι K) =
      1 + c • longMat K idx i j s t)
    (lam : Fin n → Bool → K) (fl : Fin n → Bool → Bool) (hfl : ∀ i s, fl i (!s) = !(fl i s))
    (ν : K) (hν0 : ν ≠ 0) (P : Fin n → Prop)
    (hν : ∀ i, P i → ∀ s, lam i s * lam i (!s) = ν)
    (hcol : ∀ i, P i → ∀ s r, (ℓ : Matrix (OI m κ) (OI m κ) K) (e r) (e (idx i s)) =
      if r = idx i (fl i s) then lam i s else 0)
    (hrow : ∀ i, P i → ∀ s q, (ℓ : Matrix (OI m κ) (OI m κ) K) (e (idx i (fl i s))) (e q) =
      if q = idx i s then lam i s else 0)
    (i j : Fin n) (hi : P i) (hj : P j) (hij : i ≠ j) (s t : Bool) (c : K) :
    ∃ c' : K, obr_tr (uU e M₀ h).symm (omDesc M₀ hℓ)
        ((⟨S (R i j hij s t c), hS _⟩ : StatedOmega Q₁) : StatedProj (StatedOmega Q₁)) =
      ((⟨S (R i j hij (fl i s) (fl j t) c'), hS _⟩ : StatedOmega Q₁) :
        StatedProj (StatedOmega Q₁)) := by
  obtain ⟨x'', hx1, hx2⟩ := D_mk_mat e M₀ h hℓ ⟨S (R i j hij s t c), hS _⟩
  set L : Matrix ι ι K := Matrix.reindex e.symm e.symm (ℓ : Matrix (OI m κ) (OI m κ) K) with hL
  have hLe : ∀ r q, L r q = (ℓ : Matrix (OI m κ) (OI m κ) K) (e r) (e q) := fun r q => rfl
  have hroot := root_conj_mono L σ idx lam fl hfl P (fun i hi s r => by rw [hLe]; exact hcol i hi s r)
    (fun i hi s q => by rw [hLe]; exact hrow i hi s q) ν hν0 hν i j hi hj s t c
  set c' := ν⁻¹ * lam i s * lam j t * σ c with hc'
  refine ⟨c', ?_⟩
  rw [hx1]
  congr 1
  apply Subtype.ext
  apply Units.ext
  show ((x'' : GL ι K) : Matrix ι ι K) = _
  have hxm := hR i j hij s t c
  have hxm' := hR i j hij (fl i s) (fl j t) c'
  have hmap : ((1 + c • longMat K idx i j s t : Matrix ι ι K).map σ) =
      1 + σ c • longMat K idx i j s t := by
    ext r q
    have hh := congrFun (congrFun (map_longMat σ idx i j s t) r) q
    simp only [Matrix.map_apply] at hh
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add,
      map_mul, hh]
    by_cases hrq : r = q <;> simp [Matrix.one_apply, hrq]
  have h1 : ((x'' : GL ι K) : Matrix ι ι K) * L =
      (1 + c' • longMat K idx i j (fl i s) (fl j t)) * L := by
    rw [hx2, hxm, hmap]
    exact hroot
  have hLinv : L * Matrix.reindex e.symm e.symm
      (((ℓ⁻¹ : GL (OI m κ) K) : Matrix (OI m κ) (OI m κ) K)) = 1 := by
    have h0 : (ℓ : Matrix (OI m κ) (OI m κ) K) * (((ℓ⁻¹ : GL (OI m κ) K)) :
        Matrix (OI m κ) (OI m κ) K) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have h2 := congrArg (Matrix.reindex e.symm e.symm) h0
    simpa [hL, Matrix.reindex_apply, Matrix.submatrix_mul_equiv] using h2
  have := congrArg (· * Matrix.reindex e.symm e.symm
      (((ℓ⁻¹ : GL (OI m κ) K) : Matrix (OI m κ) (OI m κ) K))) h1
  simp only [Matrix.mul_assoc, hLinv, Matrix.mul_one] at this
  rw [this, hxm']

end Root

end NikolovSegal.Quasisimple.LargeField.O
