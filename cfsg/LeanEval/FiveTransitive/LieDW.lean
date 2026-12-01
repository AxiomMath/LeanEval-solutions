module

public import LeanEval.FiveTransitive.LieBInst

public section

namespace CFSG.Applications.LeanEval.FiveTransitive.BV

open QuadraticMap Matrix CFSG.LieType.Universal.Spin CFSG.Applications.LeanEval.FiveTransitive.SL2

variable {K : Type} [Field K] {m : ℕ} {a : K}

/-- The even-dimensional orthogonal space `W_D = W_odd × K` with form `quadOdd + a t²`. -/
abbrev WD (K : Type) [Field K] (m : ℕ) := WW K m × K

/-- The quadratic form `quadOdd(w) + a t²`. -/
@[expose] noncomputable def quadD (a : K) (m : ℕ) : QuadraticForm K (WD K m) :=
  (quadOdd m K).prod (a • QuadraticMap.sq)

theorem quadD_apply (a : K) (x : WD K m) : quadD a m x = quadOdd m K x.1 + a * (x.2 * x.2) := by
  simp [quadD]

theorem polar_quadD (a : K) (x y : WD K m) :
    polar (quadD a m) x y = polar (quadOdd m K) x.1 y.1 + a * (2 * (x.2 * y.2)) := by
  simp [polar, quadD_apply]
  ring

/-- `polar quadOdd y (e_j) = y(f_j)`. -/
theorem polar_odd_ev (j : Fin m) (y : WW K m) :
    polar (quadOdd m K) y (ev j) = y (Sum.inr (Sum.inl j)) := by
  rw [polar_quadOdd]
  simp [ev, Pi.single_apply]

theorem polar_odd_fv (j : Fin m) (y : WW K m) :
    polar (quadOdd m K) y (fv j) = y (Sum.inl j) := by
  rw [polar_quadOdd]
  simp [fv, Pi.single_apply]

theorem odd_hnd' (hK : (2 : K) ≠ 0) (ha : a ≠ 0) :
    ∀ x : WD K m, x ≠ 0 → ∃ x', polar (quadD a m) x x' ≠ 0 := by
  rintro ⟨w, t⟩ hx
  by_cases hw : w = 0
  · subst hw
    have ht : t ≠ 0 := by
      rintro rfl; exact hx rfl
    refine ⟨(0, 1), ?_⟩
    rw [polar_quadD]
    simp only [map_zero, LinearMap.zero_apply, polar_zero_left, zero_add]
    exact mul_ne_zero ha (mul_ne_zero hK (by simpa using ht))
  · obtain ⟨w', hw'⟩ := odd_hnd hK m w hw
    refine ⟨(w', 0), ?_⟩
    rw [polar_quadD]
    simpa using hw'

section Refl

variable {M : Type} [AddCommGroup M] [Module K M] (Q : QuadraticForm K M)

/-- Reflection `x ↦ x - (B(x,v)/Q(v)) v`. -/
@[expose] noncomputable def reflMap (v : M) : M →ₗ[K] M where
  toFun x := x - (polar Q x v / Q v) • v
  map_add' x y := by
    simp only [QuadraticMap.polar_add_left, add_div, add_smul]; abel
  map_smul' c x := by
    simp only [QuadraticMap.polar_smul_left, smul_eq_mul, RingHom.id_apply, smul_sub, smul_smul]
    congr 2; ring

theorem reflMap_apply (v x : M) : reflMap Q v x = x - (polar Q x v / Q v) • v := rfl

theorem reflMap_reflMap {v : M} (hv : Q v ≠ 0) (x : M) : reflMap Q v (reflMap Q v x) = x := by
  rw [reflMap_apply, reflMap_apply]
  have h1 : polar Q (x - (polar Q x v / Q v) • v) v = - polar Q x v := by
    rw [QuadraticMap.polar_sub_left, QuadraticMap.polar_smul_left, QuadraticMap.polar_self]
    have hinv : Q v * (Q v)⁻¹ = 1 := mul_inv_cancel₀ hv
    simp only [div_eq_mul_inv, smul_eq_mul]
    linear_combination (-2 * polar Q x v) * hinv
  rw [h1]
  simp only [neg_div, neg_smul, sub_neg_eq_add]
  abel

theorem Q_reflMap {v : M} (hv : Q v ≠ 0) (x : M) : Q (reflMap Q v x) = Q x := by
  rw [reflMap_apply, sub_eq_add_neg, QuadraticMap.map_add Q, ← neg_smul, QuadraticMap.map_smul,
    QuadraticMap.polar_smul_right]
  have hinv : Q v * (Q v)⁻¹ = 1 := mul_inv_cancel₀ hv
  simp only [div_eq_mul_inv, smul_eq_mul]
  linear_combination (polar Q x v * polar Q x v * (Q v)⁻¹) * hinv

/-- The reflection as a linear equivalence. -/
@[expose] noncomputable def reflEquiv {v : M} (hv : Q v ≠ 0) : M ≃ₗ[K] M :=
  LinearEquiv.ofLinear (reflMap Q v) (reflMap Q v)
    (LinearMap.ext fun x => reflMap_reflMap Q hv x) (LinearMap.ext fun x => reflMap_reflMap Q hv x)

end Refl

section Ext

variable (K m)

/-- Extension of an automorphism of `W_odd` by the identity on the extra coordinate. -/
@[expose] noncomputable def liftWD : (WW K m ≃ₗ[K] WW K m) →* (WD K m ≃ₗ[K] WD K m) where
  toFun A := LinearEquiv.prodCongr A (LinearEquiv.refl K K)
  map_one' := by
    apply LinearEquiv.ext; intro x; rfl
  map_mul' A B := by
    apply LinearEquiv.ext; intro x; rfl

variable {K m}

theorem liftWD_apply (A : WW K m ≃ₗ[K] WW K m) (x : WD K m) : liftWD K m A x = (A x.1, x.2) := rfl

theorem quadD_liftWD (a : K) {A : WW K m ≃ₗ[K] WW K m} (hA : ∀ w, quadOdd m K (A w) = quadOdd m K w)
    (x : WD K m) : quadD a m (liftWD K m A x) = quadD a m x := by
  rw [quadD_apply, quadD_apply, liftWD_apply]
  simp [hA]

/-- The reflecting vector `(e_0, 1)`. -/
@[expose] def vv : WD K (m + 1) := (ev 0, 1)

theorem quadD_vv (a : K) : quadD a (m + 1) vv = a := by
  rw [quadD_apply]
  simp [vv, quadOdd_apply, ev, Pi.single_apply]

/-- The reflection in `vv`. -/
@[expose] noncomputable def rD (m : ℕ) (ha : a ≠ 0) : WD K (m + 1) ≃ₗ[K] WD K (m + 1) :=
  reflEquiv (quadD a (m + 1)) (v := vv) (by rw [quadD_vv]; exact ha)

theorem rD_apply (ha : a ≠ 0) (y : WW K (m + 1)) (t : K) :
    rD m ha (y, t) = (y - ((y (Sum.inr (Sum.inl 0)) + 2 * a * t) / a) • ev 0,
      t - (y (Sum.inr (Sum.inl 0)) + 2 * a * t) / a) := by
  show reflMap (quadD a (m + 1)) vv (y, t) = _
  rw [reflMap_apply, polar_quadD, quadD_vv]
  have h1 : polar (quadOdd (m + 1) K) (y, t).1 (vv : WD K (m + 1)).1 = y (Sum.inr (Sum.inl 0)) :=
    polar_odd_ev 0 y
  rw [h1]
  refine Prod.ext ?_ ?_
  · simp only [vv, Prod.fst_sub, Prod.smul_fst]
    congr 2; ring
  · simp only [vv, Prod.snd_sub, Prod.smul_snd, smul_eq_mul, mul_one]
    ring_nf

theorem rD_inv (ha : a ≠ 0) : (rD m ha)⁻¹ = rD m ha := by
  rw [inv_eq_iff_mul_eq_one]
  apply LinearEquiv.ext
  intro x
  exact reflMap_reflMap (quadD a (m + 1)) (v := vv) (by rw [quadD_vv]; exact ha) x

theorem quadD_rD (ha : a ≠ 0) (x : WD K (m + 1)) : quadD a (m + 1) (rD m ha x) = quadD a (m + 1) x :=
  Q_reflMap (quadD a (m + 1)) (v := vv) (by rw [quadD_vv]; exact ha) x

/-- `ψ_j` extended by the identity on the extra coordinate. -/
@[expose] noncomputable def extPsi (j : Fin (m + 1)) :
    Matrix.SpecialLinearGroup (Fin 2) K →* (WD K (m + 1) ≃ₗ[K] WD K (m + 1)) :=
  (liftWD K (m + 1)).comp (psiHom j)

/-- `d_j` extended by the identity. -/
@[expose] noncomputable def extD (j : Fin (m + 1)) : WD K (m + 1) ≃ₗ[K] WD K (m + 1) :=
  liftWD K (m + 1) (dEquiv j)

/-- The reflection-conjugate of `ψ_0`. -/
@[expose] noncomputable def cPsi (ha : a ≠ 0) :
    Matrix.SpecialLinearGroup (Fin 2) K →* (WD K (m + 1) ≃ₗ[K] WD K (m + 1)) :=
  (MulAut.conj (rD m ha)).toMonoidHom.comp (extPsi 0)

@[expose] noncomputable def cD (ha : a ≠ 0) : WD K (m + 1) ≃ₗ[K] WD K (m + 1) :=
  rD m ha * extD 0 * (rD m ha)⁻¹

theorem extPsi_iso (a : K) (j : Fin (m + 1)) (γ : Matrix.SpecialLinearGroup (Fin 2) K) (x : WD K (m + 1)) :
    quadD a (m + 1) (extPsi j γ x) = quadD a (m + 1) x :=
  quadD_liftWD a (fun w => quadOdd_psiMap j γ w) x

theorem extD_iso (a : K) (j : Fin (m + 1)) (x : WD K (m + 1)) :
    quadD a (m + 1) (extD j x) = quadD a (m + 1) x :=
  quadD_liftWD a (fun w => quadOdd_dMap j w) x

theorem extD_conjU (j : Fin (m + 1)) (c : K) :
    extD j * extPsi j (tU c) * (extD j)⁻¹ = extPsi j (tU (-c)) := by
  have h := congrArg (liftWD K (m + 1)) (dEquiv_conj_tU j c)
  simpa [extD, extPsi, map_mul, map_inv] using h

theorem extD_conjL (j : Fin (m + 1)) (c : K) :
    extD j * extPsi j (tL c) * (extD j)⁻¹ = extPsi j (tL (-c)) := by
  have h := congrArg (liftWD K (m + 1)) (dEquiv_conj_tL j c)
  simpa [extD, extPsi, map_mul, map_inv] using h

theorem cPsi_apply (ha : a ≠ 0) (γ : Matrix.SpecialLinearGroup (Fin 2) K) (x : WD K (m + 1)) :
    cPsi (m := m) ha γ x = rD m ha (extPsi 0 γ (rD m ha x)) := by
  show ((rD m ha * extPsi 0 γ * (rD m ha)⁻¹ : WD K (m + 1) ≃ₗ[K] WD K (m + 1)) x) = _
  rw [rD_inv]; rfl

theorem comp_snd (ha : a ≠ 0) :
    (cPsi (m := m) ha (tL 1) (fv 0, 0)).2 = -(a ^ 2)⁻¹ := by
  rw [cPsi_apply, rD_apply, extPsi, MonoidHom.comp_apply, liftWD_apply, rD_apply]
  simp only [psiHom_apply]
  simp [psiMap_f, Mad_tL_mulVec, vtrip, ev, fv, Pi.single_apply]
  field_simp
  ring

theorem comp_fst_z (ha : a ≠ 0) :
    (cPsi (m := m) ha (tL 1) (0, 1)).1 (Sum.inr (Sum.inr ())) = 2 := by
  rw [cPsi_apply, rD_apply, extPsi, MonoidHom.comp_apply, liftWD_apply, rD_apply]
  simp only [psiHom_apply]
  simp [psiMap_z, Mad_tL_mulVec, vtrip, ev, fv, Pi.single_apply]
  field_simp

theorem odd_fixed (hK : (2 : K) ≠ 0) (y : WW K (m + 1))
    (hU : ∀ j, psiHom j (tU 1) y - y = 0) (hL : ∀ j, psiHom j (tL 1) y - y = 0) : y = 0 := by
  have hz : y (Sum.inr (Sum.inr ())) = 0 := by
    have h := hU 0
    rw [psiHom_tU_sub] at h
    have h1 := congrFun h (Sum.inl 0)
    have h2 := congrFun h (Sum.inr (Sum.inr ()))
    simp [ev, zv, Pi.single_apply] at h1 h2
    have : (2 : K) * y (Sum.inr (Sum.inr ())) = 0 := by linear_combination (-1 : K) * h1 - h2
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hK
    · exact h0
  funext x
  rcases x with i | i | u
  · have h := hL i
    rw [psiHom_tL_sub] at h
    have h2 := congrFun h (Sum.inr (Sum.inr ()))
    simpa [fv, zv, Pi.single_apply] using h2
  · have h := hU i
    rw [psiHom_tU_sub] at h
    have h2 := congrFun h (Sum.inr (Sum.inr ()))
    simpa [ev, zv, Pi.single_apply] using h2
  · cases u; exact hz

theorem irrD (hK : (2 : K) ≠ 0) (ha : a ≠ 0) (S : Submodule K (WD K (m + 1)))
    (hext : ∀ (j : Fin (m + 1)) (γ : Matrix.SpecialLinearGroup (Fin 2) K), ∀ w ∈ S, extPsi j γ w ∈ S)
    (hc : ∀ (γ : Matrix.SpecialLinearGroup (Fin 2) K), ∀ w ∈ S, cPsi (m := m) ha γ w ∈ S) :
    S = ⊥ ∨ S = ⊤ := by
  classical
  let S₁ : Submodule K (WW K (m + 1)) := S.comap (LinearMap.inl K (WW K (m + 1)) K)
  have hmem₁ : ∀ y, y ∈ S₁ ↔ ((y, 0) : WD K (m + 1)) ∈ S := fun y => Iff.rfl
  have hS₁ : ∀ (j : Fin (m + 1)) (γ : Matrix.SpecialLinearGroup (Fin 2) K), ∀ y ∈ S₁,
      psiHom j γ y ∈ S₁ := by
    intro j γ y hy
    rw [hmem₁] at hy ⊢
    exact hext j γ _ hy
  by_cases hbot : S₁ = ⊥
  · left
    -- every element of `S` has zero `W_odd` component
    have hy0 : ∀ (y : WW K (m + 1)) (t : K), ((y, t) : WD K (m + 1)) ∈ S → y = 0 := by
      intro y t hyt
      have hdiff : ∀ (j : Fin (m + 1)) (γ : Matrix.SpecialLinearGroup (Fin 2) K),
          psiHom j γ y - y = 0 := by
        intro j γ
        have h1 := S.sub_mem (hext j γ _ hyt) hyt
        have h2 : psiHom j γ y - y ∈ S₁ := by
          rw [hmem₁]
          convert h1 using 1
          simp [extPsi, liftWD_apply]
        rw [hbot] at h2
        simpa using h2
      exact odd_fixed hK y (fun j => hdiff j _) (fun j => hdiff j _)
    by_contra hne
    obtain ⟨⟨y, t⟩, hyt, hne0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hy := hy0 y t hyt
    subst hy
    have ht : t ≠ 0 := by
      rintro rfl; exact hne0 rfl
    have h01 : ((0, 1) : WD K (m + 1)) ∈ S := by
      have := S.smul_mem t⁻¹ hyt
      have e : t⁻¹ • ((0 : WW K (m + 1)), t) = ((0 : WW K (m + 1)), (1 : K)) := by
        ext <;> simp [ht]
      rwa [e] at this
    have h2 := hc (tL 1) _ h01
    set x := cPsi (m := m) ha (tL 1) (0, 1) with hx
    have h3 : x.1 = 0 := hy0 x.1 x.2 (by simpa using h2)
    have h4 := comp_fst_z (m := m) ha
    rw [← hx, h3] at h4
    simp at h4
    exact hK (by simpa using h4.symm)
  · right
    have htop : S₁ = ⊤ := odd_irr_core hK S₁ hS₁ hbot
    have hall : ∀ y : WW K (m + 1), ((y, 0) : WD K (m + 1)) ∈ S := fun y => by
      have : y ∈ S₁ := by rw [htop]; trivial
      exact this
    have h01 : ((0, 1) : WD K (m + 1)) ∈ S := by
      have h1 := hc (tL 1) _ (hall (fv 0))
      have h2 := hall (cPsi (m := m) ha (tL 1) (fv 0, 0)).1
      have h3 := S.sub_mem h1 h2
      have e : cPsi (m := m) ha (tL 1) (fv 0, 0) - ((cPsi (m := m) ha (tL 1) (fv 0, 0)).1, 0) =
          ((0 : WW K (m + 1)), -(a ^ 2)⁻¹) := by
        ext
        · simp
        · simpa using comp_snd (m := m) ha
      rw [e] at h3
      have hne : -(a ^ 2)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 ha))
      have := S.smul_mem (-(a ^ 2)⁻¹)⁻¹ h3
      have e2 : (-(a ^ 2)⁻¹)⁻¹ • ((0 : WW K (m + 1)), -(a ^ 2)⁻¹) = ((0 : WW K (m + 1)), (1 : K)) := by
        ext
        · simp
        · simp only [Prod.smul_snd, smul_eq_mul]
          exact inv_mul_cancel₀ hne
      rwa [e2] at this
    rw [eq_top_iff]
    rintro ⟨y, t⟩ -
    have := S.add_mem (hall y) (S.smul_mem t h01)
    convert this using 1
    ext <;> simp

/-- The Levi data for `W_D = W_odd(m+1) × K`: `ψ_j` (extended by the identity) for `j : Fin (m+1)` and
the reflection-conjugate of `ψ_0` (which kills the invariant line `0 × K`). -/
@[expose] noncomputable def leviD (hK : (2 : K) ≠ 0) (ha : a ≠ 0) (m : ℕ) :
    LeviData (quadD a (m + 1)) (m + 2) where
  ψ := Fin.cons (cPsi (m := m) ha) extPsi
  ψ_iso := by
    intro j γ w
    induction j using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero]
      show quadD a (m + 1) (rD m ha (extPsi 0 γ ((rD m ha)⁻¹ w))) = _
      rw [quadD_rD, extPsi_iso, rD_inv, quadD_rD]
    | succ j =>
      simp only [Fin.cons_succ]
      exact extPsi_iso a j γ w
  d := Fin.cons (cD (m := m) ha) extD
  d_iso := by
    intro j w
    induction j using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero]
      show quadD a (m + 1) (rD m ha (extD 0 ((rD m ha)⁻¹ w))) = _
      rw [quadD_rD, extD_iso, rD_inv, quadD_rD]
    | succ j =>
      simp only [Fin.cons_succ]
      exact extD_iso a j w
  d_conjU := by
    intro j c
    induction j using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero]
      have h := congrArg (fun g => rD m ha * g * (rD m ha)⁻¹) (extD_conjU (m := m) 0 c)
      simp only [cD, cPsi, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at h ⊢
      rw [← h]; group
    | succ j =>
      simp only [Fin.cons_succ]
      exact extD_conjU j c
  d_conjL := by
    intro j c
    induction j using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero]
      have h := congrArg (fun g => rD m ha * g * (rD m ha)⁻¹) (extD_conjL (m := m) 0 c)
      simp only [cD, cPsi, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at h ⊢
      rw [← h]; group
    | succ j =>
      simp only [Fin.cons_succ]
      exact extD_conjL j c
  irr := by
    intro S hS
    refine irrD hK ha S (fun j γ w hw => ?_) (fun γ w hw => ?_)
    · simpa using hS j.succ γ w hw
    · simpa using hS 0 γ w hw

end Ext

end CFSG.Applications.LeanEval.FiveTransitive.BV
