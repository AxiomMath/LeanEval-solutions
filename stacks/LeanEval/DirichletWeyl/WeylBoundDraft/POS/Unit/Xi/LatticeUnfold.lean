module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.Shim1Base

set_option maxSynthPendingDepth 3

/-!
# Lattice unfolding: `Σ_{v ≠ 0} f(v) = 2 Σ_{n ≥ 1} Σ_{Γ∞\PSL₂(ℤ)} f(n · bottomRow)`

Conventions.  `vecAct v γ = v ᵥ* γ` is the right action of `SL₂(ℤ)` on row vectors `v = (v₁, v₂)`;
`bRow γ = (γ 1 0, γ 1 1)` is the bottom row, so `vecAct (0, n) γ = n • bRow γ`.
The covariance hypothesis for the unfolding theorem is
`hcov : ∀ γ v τ, f v (γ • τ) = f (vecAct v γ) τ`, which matches
`orbitSumInf P τ = ∑' c, P ((Quotient.out c)⁻¹ • τ)`.

Main results: `DirichletWeylBound.POS.Unit.Xi.lattice_unfold` and
`DirichletWeylBound.POS.Unit.Xi.summable_orbitSumInf_lattice`.
-/

@[expose] public section

namespace DirichletWeylBound.POS.Unit.Xi

open HyperbolicQuotient Matrix.SpecialLinearGroup
open scoped MatrixGroups

/-- Right action of `SL₂(ℤ)` on row vectors `v ᵥ* γ`. -/
def vecAct (v : ℤ × ℤ) (γ : SL(2, ℤ)) : ℤ × ℤ :=
  (v.1 * γ 0 0 + v.2 * γ 1 0, v.1 * γ 0 1 + v.2 * γ 1 1)

/-- The bottom row of an `SL₂(ℤ)` matrix. -/
def bRow (γ : SL(2, ℤ)) : ℤ × ℤ := (γ 1 0, γ 1 1)

/-- Sign flip indexed by a `Bool`. -/
def sgn (b : Bool) (v : ℤ × ℤ) : ℤ × ℤ := if b then -v else v

theorem vecAct_zero (n : ℤ) (γ : SL(2, ℤ)) : vecAct (0, n) γ = n • bRow γ := by
  simp [vecAct, bRow]

theorem bRow_neg (γ : SL(2, ℤ)) : bRow (-γ) = -bRow γ := by
  simp [bRow]

theorem isCoprime_bRow (γ : SL(2, ℤ)) : IsCoprime (bRow γ).1 (bRow γ).2 :=
  ModularGroup.bottom_row_coprime γ

theorem exists_bRow_eq {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) : ∃ γ : SL(2, ℤ), bRow γ = p := by
  obtain ⟨γ, -, hγ⟩ := ModularGroup.bottom_row_surj (R := ℤ)
    (show (![p.1, p.2] : Fin 2 → ℤ) ∈ {cd : Fin 2 → ℤ | IsCoprime (cd 0) (cd 1)} by simpa using hp)
  refine ⟨γ, ?_⟩
  have h0 := congrFun hγ 0
  have h1 := congrFun hγ 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact Prod.ext h0 h1

theorem bRow_ne_zero (γ : SL(2, ℤ)) : bRow γ ≠ 0 := by
  intro h
  have := isCoprime_bRow γ
  rw [h] at this
  change IsCoprime 0 0 at this
  exact not_isUnit_zero (isCoprime_zero_left.mp this)

theorem bRow_T_zpow_mul (k : ℤ) (γ : SL(2, ℤ)) : bRow (ModularGroup.T ^ k * γ) = bRow γ := by
  simp [bRow, Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_T_zpow]

theorem exists_T_zpow_of_bRow_eq {γ γ' : SL(2, ℤ)} (h : bRow γ' = bRow γ) :
    ∃ k : ℤ, γ' = ModularGroup.T ^ k * γ := by
  have h0 : γ' 1 0 = γ 1 0 := congrArg Prod.fst h
  have h1 : γ' 1 1 = γ 1 1 := congrArg Prod.snd h
  have hd : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.det_coe
    rw [Matrix.det_fin_two] at this
    exact this
  have hd' : γ' 0 0 * γ' 1 1 - γ' 0 1 * γ' 1 0 = 1 := by
    have := γ'.det_coe
    rw [Matrix.det_fin_two] at this
    exact this
  refine ⟨γ' 0 1 * γ 0 0 - γ' 0 0 * γ 0 1, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_T_zpow, h0, h1]
  · rw [h0, h1] at hd'
    linear_combination (-(γ' 0 0)) * hd + (γ 0 0) * hd'
  · rw [h0, h1] at hd'
    linear_combination (-(γ' 0 1)) * hd + (γ 0 1) * hd'

/-- An `SL₂(ℤ)`-lift of `(Quotient.out c)⁻¹`. -/
noncomputable def liftInv (c : EffectiveModular ⧸ infStab) : SL(2, ℤ) :=
  (effectiveProjection_surjective (Quotient.out c)⁻¹).choose

theorem proj_liftInv (c : EffectiveModular ⧸ infStab) :
    effectiveProjection (liftInv c) = (Quotient.out c)⁻¹ :=
  (effectiveProjection_surjective (Quotient.out c)⁻¹).choose_spec

theorem liftInv_smul (c : EffectiveModular ⧸ infStab) (τ : UpperHalfPlane) :
    (Quotient.out c)⁻¹ • τ = liftInv c • τ := by
  rw [← proj_liftInv]; rfl

/-- The bottom row attached to a coset (well defined up to sign). -/
noncomputable def cosetRow (c : EffectiveModular ⧸ infStab) : ℤ × ℤ := bRow (liftInv c)

theorem rows_of_mem_infStab {γ γ' : SL(2, ℤ)} {h : EffectiveModular} (hh : h ∈ infStab)
    (he : effectiveProjection γ' = h * effectiveProjection γ) :
    bRow γ' = bRow γ ∨ bRow γ' = -bRow γ := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
  have : effectiveProjection (γ' * (ModularGroup.T ^ k * γ)⁻¹) = 1 := by
    rw [map_mul, map_inv, map_mul, map_zpow, he]; group
  rcases (effectiveProjection_eq_one_iff _).mp this with h1 | h1
  · left
    have : γ' = ModularGroup.T ^ k * γ := mul_inv_eq_one.mp h1
    rw [this, bRow_T_zpow_mul]
  · right
    have : γ' = -(ModularGroup.T ^ k * γ) := by
      rw [mul_inv_eq_iff_eq_mul] at h1; simpa using h1
    rw [this, bRow_neg, bRow_T_zpow_mul]

theorem coset_eq_of_row {c c' : EffectiveModular ⧸ infStab}
    (h : cosetRow c' = cosetRow c ∨ cosetRow c' = -cosetRow c) : c = c' := by
  have key : ∃ k : ℤ, effectiveProjection (liftInv c') =
      effectiveProjection (ModularGroup.T ^ k * liftInv c) := by
    rcases h with h | h
    · obtain ⟨k, hk⟩ := exists_T_zpow_of_bRow_eq h
      exact ⟨k, by rw [← hk]⟩
    · have h' : bRow (-liftInv c') = cosetRow c := by
        rw [bRow_neg]; unfold cosetRow at h; rw [h]; simp; rfl
      obtain ⟨k, hk⟩ := exists_T_zpow_of_bRow_eq h'
      refine ⟨k, ?_⟩
      rw [← hk, effectiveProjection_neg]
  obtain ⟨k, hk⟩ := key
  rw [map_mul, map_zpow, proj_liftInv, proj_liftInv] at hk
  set P := effectiveProjection ModularGroup.T with hP
  have hmem : (Quotient.out c)⁻¹ * Quotient.out c' ∈ infStab := by
    have : (Quotient.out c)⁻¹ * Quotient.out c' = (P ^ k)⁻¹ := by
      rw [show Quotient.out c' = ((Quotient.out c')⁻¹)⁻¹ from (inv_inv _).symm, hk]; group
    rw [this]
    exact inv_mem (Subgroup.zpow_mem_zpowers _ _)
  have := (QuotientGroup.eq (s := infStab)).mpr hmem
  rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at this

theorem exists_coset_row {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) :
    ∃ c : EffectiveModular ⧸ infStab, cosetRow c = p ∨ cosetRow c = -p := by
  obtain ⟨γ, hγ⟩ := exists_bRow_eq hp
  set c : EffectiveModular ⧸ infStab := (((effectiveProjection γ)⁻¹ : EffectiveModular) :
    EffectiveModular ⧸ infStab) with hc
  refine ⟨c, ?_⟩
  have hmem : (effectiveProjection γ)⁻¹⁻¹ * Quotient.out c ∈ infStab :=
    QuotientGroup.eq.mp (by rw [hc]; exact (QuotientGroup.out_eq' c).symm)
  rw [inv_inv] at hmem
  have he : effectiveProjection (liftInv c) =
      (effectiveProjection γ * Quotient.out c)⁻¹ * effectiveProjection γ := by
    rw [proj_liftInv]; group
  rw [← hγ]
  exact rows_of_mem_infStab (inv_mem hmem) he

theorem cosetRow_ne_zero (c : EffectiveModular ⧸ infStab) : cosetRow c ≠ 0 := bRow_ne_zero _

theorem isCoprime_cosetRow (c : EffectiveModular ⧸ infStab) :
    IsCoprime (cosetRow c).1 (cosetRow c).2 := isCoprime_bRow _

@[simp] theorem sgn_sgn (b : Bool) (v : ℤ × ℤ) : sgn b (sgn b v) = v := by
  cases b <;> simp [sgn]

@[simp] theorem sgn_true (v : ℤ × ℤ) : sgn true v = -v := by simp [sgn]

@[simp] theorem sgn_false (v : ℤ × ℤ) : sgn false v = v := by simp [sgn]

theorem neg_ne_self_of_ne_zero {v : ℤ × ℤ} (hv : v ≠ 0) : -v ≠ v := by
  intro h
  apply hv
  have a := congrArg Prod.fst h
  have b := congrArg Prod.snd h
  simp only [Prod.fst_neg, Prod.snd_neg] at a b
  exact Prod.ext (by simpa using (by omega : v.1 = 0)) (by simpa using (by omega : v.2 = 0))

theorem sgn_smul (b : Bool) (n : ℤ) (v : ℤ × ℤ) : sgn b (n • v) = n • sgn b v := by
  cases b <;> simp [sgn]

theorem sgn_eq_zero {b : Bool} {v : ℤ × ℤ} : sgn b v = 0 ↔ v = 0 := by
  cases b <;> simp [sgn]

theorem gcd_smul_of_isCoprime {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) (n : ℕ) :
    Int.gcd ((n : ℤ) • p).1 ((n : ℤ) • p).2 = n := by
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [Int.gcd_mul_left, Int.isCoprime_iff_gcd_eq_one.mp hp]; simp

theorem gcd_sgn (b : Bool) (p : ℤ × ℤ) : Int.gcd (sgn b p).1 (sgn b p).2 = Int.gcd p.1 p.2 := by
  cases b <;> simp [sgn]

/-- The parametrisation `ℕ+ × (Γ∞\PSL₂(ℤ) × {±}) ≃ {v ≠ 0}`, `(n, c, ε) ↦ ε · n · bottomRow c`. -/
noncomputable def latticeEquiv :
    ℕ+ × ((EffectiveModular ⧸ infStab) × Bool) ≃ {v : ℤ × ℤ // v ≠ 0} :=
  Equiv.ofBijective
    (fun x => ⟨sgn x.2.2 ((x.1 : ℤ) • cosetRow x.2.1), by
      rw [Ne, sgn_eq_zero, smul_eq_zero]
      rintro (h | h)
      · exact x.1.ne_zero (by exact_mod_cast h)
      · exact cosetRow_ne_zero _ h⟩) (by
    constructor
    · rintro ⟨n, c, b⟩ ⟨n', c', b'⟩ h
      have h := congrArg Subtype.val h
      simp only at h
      have hn : (n : ℕ) = n' := by
        have := congrArg (fun w : ℤ × ℤ => Int.gcd w.1 w.2) h
        simp only [gcd_sgn] at this
        rwa [gcd_smul_of_isCoprime (isCoprime_cosetRow c), gcd_smul_of_isCoprime
          (isCoprime_cosetRow c')] at this
      have hn' : n = n' := PNat.eq hn
      subst hn'
      have h2 : sgn b (cosetRow c) = sgn b' (cosetRow c') := by
        rw [sgn_smul, sgn_smul] at h
        exact smul_right_injective _ (by exact_mod_cast n.ne_zero) h
      have hcc : c = c' := by
        apply coset_eq_of_row
        cases b <;> cases b' <;> simp only [sgn_true, sgn_false] at h2
        · exact Or.inl h2.symm
        · exact Or.inr (by rw [h2]; simp)
        · exact Or.inr (by rw [← h2])
        · exact Or.inl (neg_inj.mp h2).symm
      subst hcc
      have hbb : b = b' := by
        cases b <;> cases b' <;> simp only [sgn_true, sgn_false] at h2
        · rfl
        · exact absurd h2 (neg_ne_self_of_ne_zero (cosetRow_ne_zero c)).symm
        · exact absurd h2 (neg_ne_self_of_ne_zero (cosetRow_ne_zero c))
        · rfl
      rw [hbb]
    · rintro ⟨v, hv⟩
      have hg : 0 < Int.gcd v.1 v.2 := Int.gcd_pos_iff.mpr (by
        by_contra hc; apply hv; push Not at hc; exact Prod.ext hc.1 hc.2)
      obtain ⟨g, m, n, hg0, hmn, h1, h2⟩ := Int.exists_gcd_one' hg
      obtain ⟨c, hc⟩ := exists_coset_row (p := (m, n)) (Int.isCoprime_iff_gcd_eq_one.mpr hmn)
      have hv' : v = (g : ℤ) • (m, n) := by
        ext <;> simp [h1, h2, mul_comm]
      have hb : ∃ b, (m, n) = sgn b (cosetRow c) := by
        rcases hc with hc | hc
        · exact ⟨false, by simp [hc]⟩
        · exact ⟨true, by rw [hc]; simp⟩
      obtain ⟨b, hb⟩ := hb
      refine ⟨(⟨g, hg0⟩, c, b), ?_⟩
      apply Subtype.ext
      simp only [PNat.mk_coe]
      rw [hv', hb, sgn_smul])

theorem orbitSumInf_eq_tsum_cosetRow (f : ℤ × ℤ → UpperHalfPlane → ℂ)
    (hcov : ∀ (γ : SL(2, ℤ)) v τ, f v (γ • τ) = f (vecAct v γ) τ) (n : ℤ) (τ : UpperHalfPlane) :
    orbitSumInf (f (0, n)) τ = ∑' c : EffectiveModular ⧸ infStab, f (n • cosetRow c) τ := by
  unfold orbitSumInf
  refine tsum_congr fun c => ?_
  rw [liftInv_smul, hcov, vecAct_zero]; rfl

/-- **Lattice unfolding.**  `Σ_{v ≠ 0} f(v, τ) = 2 Σ_{n ≥ 1} Σ_{γ ∈ Γ∞\PSL₂(ℤ)} f((0,n) γ, τ)`,
for `f` covariant (`f v (γ • τ) = f (v ᵥ* γ) τ`) and even in `v`, with `v ↦ f v τ` summable. -/
theorem lattice_unfold (f : ℤ × ℤ → UpperHalfPlane → ℂ)
    (hcov : ∀ (γ : SL(2, ℤ)) v τ, f v (γ • τ) = f (vecAct v γ) τ)
    (heven : ∀ v τ, f (-v) τ = f v τ) (τ : UpperHalfPlane)
    (hsum : Summable fun v : ℤ × ℤ => f v τ) :
    ∑' v : {v : ℤ × ℤ // v ≠ 0}, f v τ =
      2 * ∑' n : ℕ+, orbitSumInf (f (0, (n : ℤ))) τ := by
  set G : ℕ+ × ((EffectiveModular ⧸ infStab) × Bool) → ℂ := fun x => f (latticeEquiv x).1 τ with hG
  have hGs : Summable G := (latticeEquiv.summable_iff (f := fun v : {v : ℤ × ℤ // v ≠ 0} => f v τ)).mpr
    (hsum.subtype _)
  have hinner : ∀ n : ℕ+, ∑' x : (EffectiveModular ⧸ infStab) × Bool, G (n, x) =
      2 * orbitSumInf (f (0, (n : ℤ))) τ := by
    intro n
    have hs := hGs.prod_factor n
    rw [hs.tsum_prod, orbitSumInf_eq_tsum_cosetRow f hcov, ← tsum_mul_left]
    refine tsum_congr fun c => ?_
    rw [tsum_fintype, Fintype.sum_bool]
    simp only [hG, latticeEquiv, Equiv.ofBijective_apply, sgn_true, sgn_false]
    rw [heven]; ring
  have h1 : ∑' v : {v : ℤ × ℤ // v ≠ 0}, f v τ = ∑' x, G x :=
    (latticeEquiv.tsum_eq (fun v : {v : ℤ × ℤ // v ≠ 0} => f v τ)).symm
  rw [h1, hGs.tsum_prod, tsum_congr hinner, tsum_mul_left]

/-- Summability of the unfolded family `n ↦ Σ_{γ ∈ Γ∞\PSL₂(ℤ)} f((0,n) γ, τ)`. -/
theorem summable_orbitSumInf_lattice (f : ℤ × ℤ → UpperHalfPlane → ℂ)
    (hcov : ∀ (γ : SL(2, ℤ)) v τ, f v (γ • τ) = f (vecAct v γ) τ)
    (heven : ∀ v τ, f (-v) τ = f v τ) (τ : UpperHalfPlane)
    (hsum : Summable fun v : ℤ × ℤ => f v τ) :
    Summable fun n : ℕ+ => orbitSumInf (f (0, (n : ℤ))) τ := by
  set G : ℕ+ × ((EffectiveModular ⧸ infStab) × Bool) → ℂ := fun x => f (latticeEquiv x).1 τ with hG
  have hGs : Summable G := (latticeEquiv.summable_iff (f := fun v : {v : ℤ × ℤ // v ≠ 0} => f v τ)).mpr
    (hsum.subtype _)
  have : Summable fun n : ℕ+ => 2 * orbitSumInf (f (0, (n : ℤ))) τ := by
    refine (hGs.prod).congr fun n => ?_
    have hs := hGs.prod_factor n
    rw [hs.tsum_prod, orbitSumInf_eq_tsum_cosetRow f hcov, ← tsum_mul_left]
    refine tsum_congr fun c => ?_
    rw [tsum_fintype, Fintype.sum_bool]
    simp only [hG, latticeEquiv, Equiv.ofBijective_apply, sgn_true, sgn_false]
    rw [heven]; ring
  exact (summable_mul_left_iff (two_ne_zero)).mp this

end DirichletWeylBound.POS.Unit.Xi
