module

public import LeanEval.DirichletWeyl.WeylBoundDraft.KloostermanCosets
public import Mathlib.NumberTheory.Modular
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.Topology.LocallyFinite

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.PoincareSeries

open Complex Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open KloostermanCosets
open scoped MatrixGroups Topology ContDiff

/-- The full integral stabilizer of infinity inside Gamma0, including -I. -/
def GammaInfinity (q : ℕ) : Subgroup (Gamma0 q) where
  carrier := {g | g.val 1 0 = 0}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    change g.val 1 0 = 0 at hg
    change h.val 1 0 = 0 at hh
    change (g.val.val * h.val.val) 1 0 = 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, hg, hh]
  inv_mem' := by
    intro g hg
    change g.val 1 0 = 0 at hg
    change g.val⁻¹ 1 0 = 0
    simp [Matrix.adjugate_fin_two, hg]

theorem mem_GammaInfinity {q : ℕ} (g : Gamma0 q) :
    g ∈ GammaInfinity q ↔ g.val 1 0 = 0 := Iff.rfl

/-- An integral determinant-one upper triangular matrix is a signed translation. -/
theorem GammaInfinity_eq_signed_translation {q : ℕ} (g : Gamma0 q) :
    g ∈ GammaInfinity q ↔ ∃ n : ℤ,
      g = translationGamma0 q n ∨ g = minusIdentity q * translationGamma0 q n := by
  constructor
  · intro hg
    have hc : g.val 1 0 = 0 := hg
    have had : g.val 0 0 * g.val 1 1 = 1 := by
      simpa [hc] using determinant_entries g.val
    have ha : g.val 0 0 = 1 ∨ g.val 0 0 = -1 := by
      exact Int.eq_one_or_neg_one_of_mul_eq_one had
    rcases ha with ha | ha
    · have hd : g.val 1 1 = 1 := by simpa [ha] using had
      refine ⟨g.val 0 1, Or.inl ?_⟩
      apply Subtype.ext
      apply Matrix.SpecialLinearGroup.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp [translationGamma0, translation, ha, hc, hd]
    · have hd : g.val 1 1 = -1 := by rw [ha] at had; linarith
      refine ⟨-g.val 0 1, Or.inr ?_⟩
      apply Subtype.ext
      change g.val = (-1 : SL2) * translation (-g.val 0 1)
      rw [neg_mul, one_mul]
      apply Matrix.SpecialLinearGroup.ext
      intro i j
      change g.val.val i j = -(!![1,-g.val 0 1;0,1] i j)
      fin_cases i <;> fin_cases j <;> simp [ha, hc, hd]
  · rintro ⟨n, rfl | rfl⟩
    · rfl
    · change ((-1 : SL2) * translation n).val 1 0 = 0
      rw [neg_mul, one_mul]
      rfl

theorem nebentypus_GammaInfinity {q : ℕ} (χ : DirichletCharacter ℂ q)
    (g : GammaInfinity q) : nebentypus χ g.val = 1 := by
  obtain ⟨n, h | h⟩ := (GammaInfinity_eq_signed_translation g.val).mp g.property
  · rw [h, nebentypus_translation]
  · rw [h, map_mul, nebentypus_minusIdentity, nebentypus_translation, one_mul]

/-- The genuine Mobius denominator of an integral matrix. -/
def denominator (g : SL2) (z : UpperHalfPlane) : ℂ :=
  (g 1 0 : ℂ) * z + (g 1 1 : ℂ)

theorem im_smul (g : SL2) (z : UpperHalfPlane) :
    (g • z).im = z.im / Complex.normSq (denominator g z) := by
  change ((Matrix.SpecialLinearGroup.mapGL ℝ g) • z).im = _
  rw [UpperHalfPlane.im_smul_eq_div_normSq]
  simp [UpperHalfPlane.denom, denominator]

theorem normSq_denominator (g : SL2) (z : UpperHalfPlane) :
    Complex.normSq (denominator g z) =
      ((g 1 0 : ℝ) * z.im)^2 + ((g 1 0 : ℝ) * z.re + (g 1 1 : ℝ))^2 := by
  simp [denominator, Complex.normSq, pow_two]
  ring

theorem denominator_ne_zero (g : SL2) (z : UpperHalfPlane) : denominator g z ≠ 0 := by
  have h := UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ g) z
  simpa [UpperHalfPlane.denom, denominator] using h

theorem im_smul_eq_div_norm_sq (g : SL2) (z : UpperHalfPlane) :
    (g • z).im = z.im / ‖denominator g z‖^2 := by
  rw [im_smul, Complex.normSq_eq_norm_sq]

/-- Left GammaInfinity orbits; Mathlib calls this relation rightRel. -/
abbrev LeftCoset (q : ℕ) := Quotient (QuotientGroup.rightRel (GammaInfinity q))

def coset {q : ℕ} (g : Gamma0 q) : LeftCoset q := Quotient.mk _ g

theorem left_translation_row (g : SL2) (n : ℤ) :
    (translation n * g).val 1 = g.val 1 := by
  change (!![1,n;0,1] * g.val) 1 = g.val 1
  ext j
  fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem minusIdentity_mul_val {q : ℕ} (g : Gamma0 q) :
    (minusIdentity q * g).val = -g.val := by
  change (-1 : SL2) * g.val = -g.val
  rw [neg_mul, one_mul]

/-- Equality of actual left cosets is exactly equality of bottom rows up to sign. -/
theorem coset_eq_iff {q : ℕ} (g h : Gamma0 q) :
    coset g = coset h ↔ h.val.val 1 = g.val.val 1 ∨ h.val.val 1 = -g.val.val 1 := by
  rw [coset, coset, Quotient.eq, QuotientGroup.rightRel_apply]
  constructor
  · intro hrel
    obtain ⟨n, hn | hn⟩ := (GammaInfinity_eq_signed_translation _).mp hrel
    · have he : h = translationGamma0 q n * g := by
        simpa only [mul_assoc, inv_mul_cancel, mul_one] using congrArg (fun x => x * g) hn
      rw [he]
      left
      exact left_translation_row g.val n
    · have he : h = minusIdentity q * (translationGamma0 q n * g) := by
        simpa only [mul_assoc, inv_mul_cancel, mul_one] using congrArg (fun x => x * g) hn
      rw [he, minusIdentity_mul_val]
      right
      change -(translation n * g.val).val 1 = -g.val.val 1
      rw [left_translation_row]
  · intro hr
    change (h.val.val * g.val.val.adjugate) 1 0 = 0
    rw [Matrix.adjugate_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rcases hr with hr | hr
    · have hc := congrFun hr 0
      have hd := congrFun hr 1
      rw [hc, hd]
      ring
    · have hc := congrFun hr 0
      have hd := congrFun hr 1
      simp only [Pi.neg_apply] at hc hd
      rw [hc, hd]
      ring

theorem bottom_row_coprime {q : ℕ} (g : Gamma0 q) :
    IsCoprime (g.val 1 0) (g.val 1 1) := ModularGroup.bottom_row_coprime g.val

theorem bottom_row_level {q : ℕ} (g : Gamma0 q) : (q : ℤ) ∣ g.val 1 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp (Gamma0_mem.mp g.property)

/-- Every primitive integer row satisfying the level condition occurs. -/
theorem exists_matrix_of_row {q : ℕ} (p : Fin 2 → ℤ)
    (hp : IsCoprime (p 0) (p 1)) (hq : (q : ℤ) ∣ p 0) :
    ∃ g : Gamma0 q, g.val.val 1 = p := by
  obtain ⟨g, -, hg⟩ := ModularGroup.bottom_row_surj hp
  refine ⟨⟨g, Gamma0_mem.mpr ?_⟩, hg⟩
  change g.val 1 = p at hg
  have hc := congrFun hg 0
  change (g.val 1 0 : ZMod q) = 0
  rw [hc]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hq

/-- The chosen row is injective as a map on cosets, despite being noncanonical. -/
theorem out_row_injective (q : ℕ) :
    Function.Injective (fun x : LeftCoset q => x.out.val.val 1) := by
  intro x y h
  have he := (coset_eq_iff x.out y.out).mpr (Or.inl h.symm)
  simpa [coset, Quotient.out_eq] using he

/-- The denominator norm, and hence height, is independent of the left representative. -/
theorem normSq_denominator_eq_of_coset_eq {q : ℕ} (g h : Gamma0 q)
    (he : coset g = coset h) (z : UpperHalfPlane) :
    Complex.normSq (denominator g.val z) = Complex.normSq (denominator h.val z) := by
  rcases (coset_eq_iff g h).mp he with hr | hr
  · have hc := congrFun hr 0
    have hd := congrFun hr 1
    simp only [denominator, hc, hd]
  · have hc := congrFun hr 0
    have hd := congrFun hr 1
    simp only [Pi.neg_apply] at hc hd
    simp only [denominator, hc, hd, Int.cast_neg, neg_mul, ← neg_add, Complex.normSq_neg]

theorem im_smul_eq_of_coset_eq {q : ℕ} (g h : Gamma0 q)
    (he : coset g = coset h) (z : UpperHalfPlane) :
    (g.val • z).im = (h.val • z).im := by
  rw [im_smul, im_smul, normSq_denominator_eq_of_coset_eq g h he z]

/-- The geometric height cutoff bounds the true denominator. -/
theorem denominator_bound (g : SL2) (z : UpperHalfPlane) {a : ℝ}
    (ha : 0 < a) (h : a ≤ (g • z).im) :
    Complex.normSq (denominator g z) ≤ z.im / a := by
  rw [im_smul] at h
  have hd : 0 < Complex.normSq (denominator g z) :=
    Complex.normSq_pos.mpr (denominator_ne_zero g z)
  apply (le_div_iff₀ ha).mpr
  simpa only [mul_comm] using (le_div_iff₀ hd).mp h

/-- Only finitely many actual left cosets reach any fixed positive height. -/
theorem finite_height_cutoff (q : ℕ) (z : UpperHalfPlane) {a : ℝ} (ha : 0 < a) :
    Set.Finite {x : LeftCoset q | a ≤ (x.out.val • z).im} := by
  have hf : Set.Finite {p : Fin 2 → ℤ |
      Complex.normSq ((p 0 : ℂ) * z + (p 1 : ℂ)) ≤ z.im / a} := by
    simpa only [Filter.eventually_cofinite, not_lt] using
      (ModularGroup.tendsto_normSq_coprime_pair z).eventually
        (Filter.eventually_gt_atTop (z.im / a))
  exact (hf.preimage (out_row_injective q).injOn).subset (by
    intro x hx
    exact denominator_bound x.out.val z ha hx)

/-- Positive lower-left rows, together with the single row (0,1) at the identity cusp. -/
def Canonical (p : Fin 2 → ℤ) : Prop := 0 < p 0 ∨ p 0 = 0 ∧ p 1 = 1

theorem coset_minusIdentity {q : ℕ} (g : Gamma0 q) :
    coset (minusIdentity q * g) = coset g := by
  apply (coset_eq_iff _ _).mpr
  right
  rw [minusIdentity_mul_val]
  ext j
  change g.val.val 1 j = -(-g.val.val 1 j)
  simp

theorem exists_canonical_representative {q : ℕ} (x : LeftCoset q) :
    ∃ g : Gamma0 q, coset g = x ∧ Canonical (g.val.val 1) := by
  let g := x.out
  have hx : coset g = x := Quotient.out_eq x
  by_cases hc : 0 < g.val 1 0
  · exact ⟨g, hx, Or.inl hc⟩
  by_cases hz : g.val 1 0 = 0
  · have hd : g.val 1 1 = 1 ∨ g.val 1 1 = -1 := by
      have h := bottom_row_coprime g
      rw [hz, isCoprime_zero_left, Int.isUnit_iff] at h
      exact h
    refine ⟨1, ?_, Or.inr ⟨rfl, rfl⟩⟩
    rw [← hx]
    apply (coset_eq_iff _ _).mpr
    rcases hd with hd | hd
    · left
      ext j
      fin_cases j <;> simp [hz, hd]
    · right
      ext j
      fin_cases j <;> simp [hz, hd]
  · refine ⟨minusIdentity q * g, (coset_minusIdentity g).trans hx, Or.inl ?_⟩
    rw [minusIdentity_mul_val]
    change 0 < -g.val 1 0
    omega

/-- Canonical rows label actual cosets uniquely; there is no residual translation in d. -/
theorem coset_eq_iff_of_canonical {q : ℕ} (g h : Gamma0 q)
    (hg : Canonical (g.val.val 1)) (hh : Canonical (h.val.val 1)) :
    coset g = coset h ↔ h.val.val 1 = g.val.val 1 := by
  constructor
  · intro he
    rcases (coset_eq_iff g h).mp he with hr | hr
    · exact hr
    · have hc := congrFun hr 0
      have hd := congrFun hr 1
      simp only [Pi.neg_apply] at hc hd
      rcases hg with hg | ⟨hg, hgd⟩ <;> rcases hh with hh | ⟨hh, hhd⟩ <;> omega
  · intro hr
    exact (coset_eq_iff g h).mpr (Or.inl hr)

/-- An actual matrix representative with canonical sign. -/
def canonicalRepresentative {q : ℕ} (x : LeftCoset q) : Gamma0 q :=
  Classical.choose (exists_canonical_representative x)

theorem canonicalRepresentative_spec {q : ℕ} (x : LeftCoset q) :
    coset (canonicalRepresentative x) = x ∧
      Canonical ((canonicalRepresentative x).val.val 1) :=
  Classical.choose_spec (exists_canonical_representative x)

/-- Primitive rows of level q: c>0 with arbitrary integral d, plus (0,1). -/
def CanonicalRow (q : ℕ) :=
  {p : Fin 2 → ℤ // IsCoprime (p 0) (p 1) ∧ (q : ℤ) ∣ p 0 ∧ Canonical p}

def canonicalRow {q : ℕ} (x : LeftCoset q) : CanonicalRow q :=
  ⟨(canonicalRepresentative x).val.val 1,
    bottom_row_coprime _, bottom_row_level _, (canonicalRepresentative_spec x).2⟩

theorem canonicalRow_bijective (q : ℕ) : Function.Bijective (@canonicalRow q) := by
  constructor
  · intro x y he
    have hr := congrArg Subtype.val he
    have hc := (coset_eq_iff (canonicalRepresentative x) (canonicalRepresentative y)).mpr
      (Or.inl hr.symm)
    simpa only [(canonicalRepresentative_spec x).1, (canonicalRepresentative_spec y).1] using hc
  · intro p
    obtain ⟨g, hg⟩ := exists_matrix_of_row p.val p.property.1 p.property.2.1
    refine ⟨coset g, ?_⟩
    apply Subtype.ext
    have he := (coset_eq_iff_of_canonical g (canonicalRepresentative (coset g))
      (hg ▸ p.property.2.2) (canonicalRepresentative_spec _).2).mp
        (canonicalRepresentative_spec _).1.symm
    exact he.trans hg

/-- Exact geometric classification of all left GammaInfinity cosets. -/
def canonicalRowEquiv (q : ℕ) : LeftCoset q ≃ CanonicalRow q :=
  Equiv.ofBijective canonicalRow (canonicalRow_bijective q)

/-- A genuine weight-zero Fourier seed on the upper half-plane. -/
def seed (n : ℤ) (φ : ℝ → ℂ) (z : UpperHalfPlane) : ℂ :=
  Complex.exp ((n : ℂ) * (2 * Real.pi * I) * (z.re : ℂ)) * φ z.im

theorem seed_translation (n l : ℤ) (φ : ℝ → ℂ) (z : UpperHalfPlane) :
    seed n φ (translation l • z) = seed n φ z := by
  rw [translation_eq_T_zpow, UpperHalfPlane.modular_T_zpow_smul]
  simp only [seed, UpperHalfPlane.vadd_re, UpperHalfPlane.vadd_im, Complex.ofReal_add,
    Complex.ofReal_intCast]
  rw [show (n : ℂ) * (2 * Real.pi * I) * ((l : ℂ) + (z.re : ℂ)) =
    ((n*l : ℤ) : ℂ) * (2 * Real.pi * I) +
      (n : ℂ) * (2 * Real.pi * I) * (z.re : ℂ) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

theorem minusIdentity_smul (q : ℕ) (z : UpperHalfPlane) :
    (minusIdentity q).val • z = z := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  have h00 : (minusIdentity q).val 0 0 = -1 := by simp [minusIdentity]
  have h01 : (minusIdentity q).val 0 1 = 0 := by simp [minusIdentity]
  have h10 : (minusIdentity q).val 1 0 = 0 := by simp [minusIdentity]
  have h11 : (minusIdentity q).val 1 1 = -1 := by simp [minusIdentity]
  rw [h00, h01, h10, h11]
  simp

theorem seed_GammaInfinity (n : ℤ) (φ : ℝ → ℂ) {q : ℕ}
    (g : GammaInfinity q) (z : UpperHalfPlane) : seed n φ (g.val.val • z) = seed n φ z := by
  obtain ⟨l, h | h⟩ := (GammaInfinity_eq_signed_translation g.val).mp g.property
  · rw [h]
    exact seed_translation n l φ z
  · rw [h]
    change seed n φ (((minusIdentity q).val * translation l) • z) = _
    rw [mul_smul, minusIdentity_smul, seed_translation]

/-- The inverse nebentypus gives automorphy by the nebentypus itself. -/
def matrixTerm {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℤ) (φ : ℝ → ℂ)
    (g : Gamma0 q) (z : UpperHalfPlane) : ℂ :=
  (nebentypus χ g)⁻¹ * seed n φ (g.val • z)

theorem matrixTerm_left_invariant {q : ℕ} (χ : DirichletCharacter ℂ q)
    (n : ℤ) (φ : ℝ → ℂ) (k : GammaInfinity q) (g : Gamma0 q) (z : UpperHalfPlane) :
    matrixTerm χ n φ (k.val * g) z = matrixTerm χ n φ g z := by
  simp only [matrixTerm, map_mul, nebentypus_GammaInfinity, one_mul]
  change _ * seed n φ ((k.val.val * g.val) • z) = _
  rw [mul_smul, seed_GammaInfinity]

theorem matrixTerm_eq_of_coset_eq {q : ℕ} (χ : DirichletCharacter ℂ q)
    (n : ℤ) (φ : ℝ → ℂ) (g h : Gamma0 q) (he : coset g = coset h)
    (z : UpperHalfPlane) : matrixTerm χ n φ g z = matrixTerm χ n φ h z := by
  have hk : h * g⁻¹ ∈ GammaInfinity q :=
    QuotientGroup.rightRel_apply.mp (Quotient.exact he)
  have ht := matrixTerm_left_invariant χ n φ ⟨h*g⁻¹, hk⟩ g z
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using ht.symm

/-- The actual summand descends to left cosets. -/
def term {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℤ) (φ : ℝ → ℂ)
    (x : LeftCoset q) (z : UpperHalfPlane) : ℂ :=
  Quotient.lift (fun g => matrixTerm χ n φ g z)
    (fun g h he => matrixTerm_eq_of_coset_eq χ n φ g h (Quotient.sound he) z) x

theorem term_coset {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℤ) (φ : ℝ → ℂ)
    (g : Gamma0 q) (z : UpperHalfPlane) : term χ n φ (coset g) z = matrixTerm χ n φ g z := rfl

theorem term_out {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℤ) (φ : ℝ → ℂ)
    (x : LeftCoset q) (z : UpperHalfPlane) : term χ n φ x z = matrixTerm χ n φ x.out z := by
  rw [← term_coset, show coset x.out = x from Quotient.out_eq x]

theorem term_eq_zero_of_height {q : ℕ} (χ : DirichletCharacter ℂ q)
    (n : ℤ) (φ : ℝ → ℂ) {a : ℝ} (hφ : ∀ y < a, φ y = 0)
    (x : LeftCoset q) (z : UpperHalfPlane) (h : (x.out.val • z).im < a) :
    term χ n φ x z = 0 := by
  rw [term_out, matrixTerm, seed, hφ _ h, mul_zero, mul_zero]

theorem finite_term_support {q : ℕ} (χ : DirichletCharacter ℂ q)
    (n : ℤ) (φ : ℝ → ℂ) {a : ℝ} (ha : 0 < a) (hφ : ∀ y < a, φ y = 0)
    (z : UpperHalfPlane) : Set.Finite (Function.support (fun x => term χ n φ x z)) := by
  apply (finite_height_cutoff q z ha).subset
  intro x hx
  by_contra h
  exact hx (term_eq_zero_of_height χ n φ hφ x z (lt_of_not_ge h))

/-- The genuine Poincare series, whose support is finite under a positive height cutoff. -/
def series {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℤ) (φ : ℝ → ℂ)
    (z : UpperHalfPlane) : ℂ := ∑' x : LeftCoset q, term χ n φ x z

theorem summable_term {q : ℕ} (χ : DirichletCharacter ℂ q)
    (n : ℤ) (φ : ℝ → ℂ) {a : ℝ} (ha : 0 < a) (hφ : ∀ y < a, φ y = 0)
    (z : UpperHalfPlane) : Summable (fun x => term χ n φ x z) :=
  summable_of_hasFiniteSupport (finite_term_support χ n φ ha hφ z)

/-- Actual right multiplication permutes left GammaInfinity cosets. -/
def rightMul {q : ℕ} (δ : Gamma0 q) : LeftCoset q ≃ LeftCoset q where
  toFun := Quotient.map' (s₁ := QuotientGroup.rightRel (GammaInfinity q))
    (s₂ := QuotientGroup.rightRel (GammaInfinity q)) (fun g => g * δ) (by
    intro g h he
    rw [QuotientGroup.rightRel_apply] at he ⊢
    simpa only [_root_.mul_inv_rev, mul_assoc, mul_inv_cancel_left] using he)
  invFun := Quotient.map' (s₁ := QuotientGroup.rightRel (GammaInfinity q))
    (s₂ := QuotientGroup.rightRel (GammaInfinity q)) (fun g => g * δ⁻¹) (by
    intro g h he
    rw [QuotientGroup.rightRel_apply] at he ⊢
    simpa only [_root_.mul_inv_rev, mul_assoc, inv_inv, inv_mul_cancel_left] using he)
  left_inv := by
    intro x
    induction x using Quotient.inductionOn with | h g =>
      change coset ((g*δ)*δ⁻¹) = coset g
      simp only [mul_assoc, mul_inv_cancel, mul_one]
  right_inv := by
    intro x
    induction x using Quotient.inductionOn with | h g =>
      change coset ((g*δ⁻¹)*δ) = coset g
      simp only [mul_assoc, inv_mul_cancel, mul_one]

theorem rightMul_coset {q : ℕ} (δ g : Gamma0 q) :
    rightMul δ (coset g) = coset (g*δ) := rfl

theorem nebentypus_ne_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (g : Gamma0 q) :
    nebentypus χ g ≠ 0 := by
  intro h
  have hn := norm_nebentypus χ g
  rw [h, norm_zero] at hn
  norm_num at hn

theorem term_smul {q : ℕ} (χ : DirichletCharacter ℂ q)
    (n : ℤ) (φ : ℝ → ℂ) (δ : Gamma0 q) (x : LeftCoset q) (z : UpperHalfPlane) :
    term χ n φ x (δ.val • z) = nebentypus χ δ * term χ n φ (rightMul δ x) z := by
  induction x using Quotient.inductionOn with | h g =>
    change matrixTerm χ n φ g (δ.val • z) =
      nebentypus χ δ * matrixTerm χ n φ (g*δ) z
    unfold matrixTerm
    rw [map_mul]
    change _ = _ * (_ * seed n φ ((g.val * δ.val) • z))
    rw [mul_smul, _root_.mul_inv_rev]
    field_simp [nebentypus_ne_zero χ δ, nebentypus_ne_zero χ g]

/-- Genuine nebentypus automorphy, with the sign fixed by the inverse weight. -/
theorem series_smul {q : ℕ} (χ : DirichletCharacter ℂ q)
    (n : ℤ) (φ : ℝ → ℂ) (δ : Gamma0 q) (z : UpperHalfPlane) :
    series χ n φ (δ.val • z) = nebentypus χ δ * series χ n φ z := by
  unfold series
  simp_rw [term_smul]
  rw [tsum_mul_left]
  congr 1
  exact (rightMul δ).tsum_eq (fun x => term χ n φ x z)

/-- Explicit uniform row bound on an upper-half-plane rectangle. -/
theorem row_square_bound (c d x y y₀ X B : ℝ)
    (hy₀ : 0 < y₀) (hy : y₀ ≤ y) (hX : 0 ≤ X) (hx : |x| ≤ X)
    (hB : 0 ≤ B) (hD : (c*y)^2 + (c*x+d)^2 ≤ B) :
    c^2 + d^2 ≤ B / y₀^2 + 2*B + 2*(B/y₀^2)*X^2 := by
  have hy2 : y₀^2 ≤ y^2 := sq_le_sq₀ hy₀.le (hy₀.le.trans hy) |>.mpr hy
  have hc0 : c^2*y₀^2 ≤ B := by
    have hm := mul_le_mul_of_nonneg_left hy2 (sq_nonneg c)
    nlinarith [sq_nonneg (c*x+d)]
  have hc : c^2 ≤ B/y₀^2 := (le_div_iff₀ (sq_pos_of_pos hy₀)).mpr hc0
  have hx2 : x^2 ≤ X^2 := by
    nlinarith [sq_le_sq₀ (abs_nonneg x) hX |>.mpr hx, sq_abs x]
  have hcx : c^2*x^2 ≤ (B/y₀^2)*X^2 :=
    mul_le_mul hc hx2 (sq_nonneg x) (div_nonneg hB (sq_nonneg y₀))
  have hd : d^2 ≤ 2*B + 2*(B/y₀^2)*X^2 := by
    nlinarith [sq_nonneg (2*c*x+d), sq_nonneg (c*y)]
  linarith

/-- One finite coset set works uniformly over each rectangle bounded away from y=0. -/
theorem finite_height_cutoff_rectangle (q : ℕ) {a y₀ Y X : ℝ}
    (ha : 0 < a) (hy₀ : 0 < y₀) (hY : 0 ≤ Y) (hX : 0 ≤ X) :
    Set.Finite {u : LeftCoset q | ∃ z : UpperHalfPlane,
      y₀ ≤ z.im ∧ z.im ≤ Y ∧ |z.re| ≤ X ∧ a ≤ (u.out.val • z).im} := by
  let B := Y/a
  let R := B/y₀^2 + 2*B + 2*(B/y₀^2)*X^2
  have hf : Set.Finite {p : Fin 2 → ℤ |
      Complex.normSq ((p 0 : ℂ)*UpperHalfPlane.I + (p 1 : ℂ)) ≤ R} := by
    simpa only [Filter.eventually_cofinite, not_lt] using
      (ModularGroup.tendsto_normSq_coprime_pair UpperHalfPlane.I).eventually
        (Filter.eventually_gt_atTop R)
  apply (hf.preimage (out_row_injective q).injOn).subset
  rintro u ⟨z, hz0, hzY, hzx, hzu⟩
  have hd : Complex.normSq (denominator u.out.val z) ≤ B :=
    (denominator_bound _ _ ha hzu).trans (div_le_div_of_nonneg_right hzY ha.le)
  rw [normSq_denominator] at hd
  have hr := row_square_bound (u.out.val 1 0) (u.out.val 1 1) z.re z.im y₀ X B
    hy₀ hz0 hX hzx (div_nonneg hY ha.le) hd
  change Complex.normSq (denominator u.out.val UpperHalfPlane.I) ≤ R
  simpa only [normSq_denominator, UpperHalfPlane.I_im, UpperHalfPlane.I_re,
    mul_one, mul_zero, zero_add] using hr

/-- The height-cutoff family is locally finite on the genuine upper half-plane. -/
theorem locallyFinite_height_cutoff (q : ℕ) {a : ℝ} (ha : 0 < a) :
    LocallyFinite (fun u : LeftCoset q => {z : UpperHalfPlane | a ≤ (u.out.val • z).im}) := by
  intro z
  let t : Set UpperHalfPlane := {w | z.im/2 ≤ w.im ∧ w.im ≤ z.im+1 ∧ |w.re| ≤ |z.re|+1}
  have ht : t ∈ 𝓝 z := by
    have h1 : ∀ᶠ w in 𝓝 z, z.im/2 ≤ w.im :=
      UpperHalfPlane.continuous_im.continuousAt.eventually (eventually_ge_nhds (by
        have := z.im_pos; linarith))
    have h2 : ∀ᶠ w in 𝓝 z, w.im ≤ z.im+1 :=
      UpperHalfPlane.continuous_im.continuousAt.eventually (eventually_le_nhds (by linarith))
    have h3 : ∀ᶠ w in 𝓝 z, |w.re| ≤ |z.re|+1 :=
      UpperHalfPlane.continuous_re.abs.continuousAt.eventually (eventually_le_nhds (by linarith))
    exact h1.and (h2.and h3)
  refine ⟨t, ht, ?_⟩
  apply (finite_height_cutoff_rectangle q ha (half_pos z.im_pos)
    (by have := z.im_pos; positivity : 0 ≤ z.im+1)
    (by positivity : 0 ≤ |z.re|+1)).subset
  rintro u ⟨w, hw, hwt⟩
  exact ⟨w, hwt.1, hwt.2.1, hwt.2.2, hw⟩

theorem locallyFinite_term_support {q : ℕ} (χ : DirichletCharacter ℂ q)
    (n : ℤ) (φ : ℝ → ℂ) {a : ℝ} (ha : 0 < a) (hφ : ∀ y < a, φ y = 0) :
    LocallyFinite (fun u : LeftCoset q => Function.support (term χ n φ u)) := by
  apply (locallyFinite_height_cutoff q ha).subset
  intro u z hz
  by_contra h
  exact hz (term_eq_zero_of_height χ n φ hφ u z (lt_of_not_ge h))

/-- Uniform finiteness on every compact subset of the upper half-plane. -/
theorem finite_support_on_compact {q : ℕ} (χ : DirichletCharacter ℂ q)
    (n : ℤ) (φ : ℝ → ℂ) {a : ℝ} (ha : 0 < a) (hφ : ∀ y < a, φ y = 0)
    {K : Set UpperHalfPlane} (hK : IsCompact K) :
    Set.Finite {u : LeftCoset q | (Function.support (term χ n φ u) ∩ K).Nonempty} :=
  (locallyFinite_term_support χ n φ ha hφ).finite_nonempty_inter_compact hK

theorem continuous_seed (n : ℤ) (φ : ℝ → ℂ) (hφ : Continuous φ) : Continuous (seed n φ) := by
  unfold seed
  exact (Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp UpperHalfPlane.continuous_re))).mul
      (hφ.comp UpperHalfPlane.continuous_im)

theorem continuous_term {q : ℕ} (χ : DirichletCharacter ℂ q)
    (n : ℤ) (φ : ℝ → ℂ) (hφ : Continuous φ) (u : LeftCoset q) :
    Continuous (term χ n φ u) := by
  change Continuous (fun z => term χ n φ u z)
  simp_rw [term_out, matrixTerm]
  exact continuous_const.mul ((continuous_seed n φ hφ).comp (continuous_const_smul (Matrix.SpecialLinearGroup.mapGL ℝ u.out.val)))

/-- Locally the actual infinite sum is one fixed finite sum. -/
theorem series_eq_finite_sum_locally {q : ℕ} (χ : DirichletCharacter ℂ q)
    (n : ℤ) (φ : ℝ → ℂ) {a : ℝ} (ha : 0 < a) (hφ : ∀ y < a, φ y = 0)
    (z : UpperHalfPlane) : ∃ s : Finset (LeftCoset q),
      ∀ᶠ w in 𝓝 z, series χ n φ w = ∑ u ∈ s, term χ n φ u w := by
  classical
  obtain ⟨t, ht, hf⟩ := locallyFinite_term_support χ n φ ha hφ z
  refine ⟨hf.toFinset, ?_⟩
  filter_upwards [ht] with w hw
  apply tsum_eq_sum
  intro u hu
  by_contra hn
  apply hu
  exact hf.mem_toFinset.mpr ⟨w, hn, hw⟩

theorem continuous_series {q : ℕ} (χ : DirichletCharacter ℂ q)
    (n : ℤ) (φ : ℝ → ℂ) {a : ℝ} (ha : 0 < a) (hφ : ∀ y < a, φ y = 0)
    (hcont : Continuous φ) : Continuous (series χ n φ) := by
  rw [continuous_iff_continuousAt]
  intro z
  obtain ⟨s, hs⟩ := series_eq_finite_sum_locally χ n φ ha hφ z
  exact (continuous_finsetSum s (fun u _ => continuous_term χ n φ hcont u)).continuousAt.congr_of_eventuallyEq hs

/-- The genuine Mobius map written in the standard complex coordinate. -/
def mobius (g : SL2) (w : ℂ) : ℂ :=
  ((g 0 0 : ℂ)*w + (g 0 1 : ℂ)) / ((g 1 0 : ℂ)*w + (g 1 1 : ℂ))

theorem coe_smul_eq_mobius (g : SL2) (z : UpperHalfPlane) :
    (g • z : UpperHalfPlane) = UpperHalfPlane.ofComplex (mobius g z) := by
  have he : ((g • z : UpperHalfPlane) : ℂ) = mobius g z := by
    simpa [mobius] using UpperHalfPlane.coe_specialLinearGroup_apply g z
  rw [← he, UpperHalfPlane.ofComplex_apply]

/-- The summand in Euclidean coordinates, with no chart extension in its formula. -/
def chartTerm {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℤ) (φ : ℝ → ℂ)
    (g : Gamma0 q) (w : ℂ) : ℂ :=
  (nebentypus χ g)⁻¹ *
    (Complex.exp ((n : ℂ)*(2*Real.pi*I)*((mobius g.val w).re : ℂ)) * φ (mobius g.val w).im)

theorem term_ofComplex {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℤ) (φ : ℝ → ℂ)
    (u : LeftCoset q) {w : ℂ} (hw : 0 < w.im) :
    term χ n φ u (UpperHalfPlane.ofComplex w) = chartTerm χ n φ u.out w := by
  rw [term_out, matrixTerm, seed, UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  have he : (((u.out.val • (⟨w,hw⟩ : UpperHalfPlane)) : UpperHalfPlane) : ℂ) =
      mobius u.out.val w := by
    simpa [mobius] using UpperHalfPlane.coe_specialLinearGroup_apply u.out.val (⟨w,hw⟩ : UpperHalfPlane)
  have hre := congrArg Complex.re he
  have him := congrArg Complex.im he
  change (u.out.val • (⟨w,hw⟩ : UpperHalfPlane)).re = (mobius u.out.val w).re at hre
  change (u.out.val • (⟨w,hw⟩ : UpperHalfPlane)).im = (mobius u.out.val w).im at him
  change _ * (Complex.exp (_ * (((u.out.val • (⟨w,hw⟩ : UpperHalfPlane)) : UpperHalfPlane).re : ℂ)) *
    φ ((u.out.val • (⟨w,hw⟩ : UpperHalfPlane)) : UpperHalfPlane).im) = _
  rw [hre, him]
  rfl

theorem contDiffAt_chartTerm {q : ℕ} (χ : DirichletCharacter ℂ q)
    (n : ℤ) (φ : ℝ → ℂ) {k : WithTop ℕ∞} (hφ : ContDiff ℝ k φ)
    (g : Gamma0 q) {w : ℂ} (hw : 0 < w.im) : ContDiffAt ℝ k (chartTerm χ n φ g) w := by
  have hd : (g.val 1 0 : ℂ)*w + (g.val 1 1 : ℂ) ≠ 0 :=
    denominator_ne_zero g.val (⟨w,hw⟩ : UpperHalfPlane)
  have hmC : ContDiffAt ℂ k (mobius g.val) w := by
    unfold mobius
    exact ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const).div
      ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const) hd
  have hm : ContDiffAt ℝ k (mobius g.val) w := hmC.restrict_scalars ℝ
  have hr : ContDiffAt ℝ k (fun v => (mobius g.val v).re) w :=
    Complex.reCLM.contDiff.contDiffAt.comp w hm
  have hi : ContDiffAt ℝ k (fun v => (mobius g.val v).im) w :=
    Complex.imCLM.contDiff.contDiffAt.comp w hm
  unfold chartTerm
  exact contDiffAt_const.mul
    ((Complex.contDiff_exp.contDiffAt.comp w
      (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp w hr))).mul
        (hφ.contDiffAt.comp w hi))

theorem contDiffAt_term_ofComplex {q : ℕ} (χ : DirichletCharacter ℂ q)
    (n : ℤ) (φ : ℝ → ℂ) {k : WithTop ℕ∞} (hφ : ContDiff ℝ k φ)
    (u : LeftCoset q) {w : ℂ} (hw : 0 < w.im) :
    ContDiffAt ℝ k (fun v => term χ n φ u (UpperHalfPlane.ofComplex v)) w := by
  apply (contDiffAt_chartTerm χ n φ hφ u.out hw).congr_of_eventuallyEq
  filter_upwards [Complex.continuous_im.continuousAt.eventually (eventually_gt_nhds hw)] with v hv
  exact term_ofComplex χ n φ u hv

/-- Real C^k regularity of the actual Poincare series in the standard coordinate on H. -/
theorem contDiffOn_series {q : ℕ} (χ : DirichletCharacter ℂ q)
    (n : ℤ) (φ : ℝ → ℂ) {a : ℝ} (ha : 0 < a) (hsupport : ∀ y < a, φ y = 0)
    {k : WithTop ℕ∞} (hφ : ContDiff ℝ k φ) :
    ContDiffOn ℝ k (fun w => series χ n φ (UpperHalfPlane.ofComplex w)) {w : ℂ | 0 < w.im} := by
  intro w hw
  apply ContDiffAt.contDiffWithinAt
  obtain ⟨s, hs⟩ := series_eq_finite_sum_locally χ n φ ha hsupport (UpperHalfPlane.ofComplex w)
  have hc : ContinuousAt UpperHalfPlane.ofComplex w :=
    UpperHalfPlane.ofComplex.continuousAt (by
      simpa only [UpperHalfPlane.ofComplex, OpenPartialHomeomorph.symm_source,
        Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target, UpperHalfPlane.range_coe]
        using hw)
  have he := hc.eventually hs
  exact (ContDiffAt.sum (fun u _ => contDiffAt_term_ofComplex χ n φ hφ u hw)).congr_of_eventuallyEq he

/-- Absolute convergence follows from genuine finite support. -/
theorem summable_norm_term {q : ℕ} (χ : DirichletCharacter ℂ q)
    (n : ℤ) (φ : ℝ → ℂ) {a : ℝ} (ha : 0 < a) (hφ : ∀ y < a, φ y = 0)
    (z : UpperHalfPlane) : Summable (fun u : LeftCoset q => ‖term χ n φ u z‖) := by
  apply summable_of_hasFiniteSupport
  apply (finite_term_support χ n φ ha hφ z).subset
  intro u hu hz
  change term χ n φ u z = 0 at hz
  apply hu
  change ‖term χ n φ u z‖ = 0
  rw [hz, norm_zero]

/-- Any choice of actual representatives gives the same series. -/
theorem series_eq_representative_sum {q : ℕ} (χ : DirichletCharacter ℂ q)
    (n : ℤ) (φ : ℝ → ℂ) (r : LeftCoset q → Gamma0 q)
    (hr : ∀ u, coset (r u) = u) (z : UpperHalfPlane) :
    series χ n φ z = ∑' u : LeftCoset q, matrixTerm χ n φ (r u) z := by
  apply tsum_congr
  intro u
  rw [← term_coset, hr]

/-- Smooth seeds supported in a positive compact interval meet all geometric hypotheses. -/
theorem compact_seed_properties {q : ℕ} (χ : DirichletCharacter ℂ q)
    (n : ℤ) (φ : ℝ → ℂ) {a b : ℝ} (ha : 0 < a)
    (hs : Function.support φ ⊆ Set.Icc a b) (hφ : ContDiff ℝ ∞ φ) :
    (∀ z, Summable (fun u : LeftCoset q => ‖term χ n φ u z‖)) ∧
    LocallyFinite (fun u : LeftCoset q => Function.support (term χ n φ u)) ∧
    Continuous (series χ n φ) ∧
    ContDiffOn ℝ ∞ (fun w => series χ n φ (UpperHalfPlane.ofComplex w)) {w : ℂ | 0 < w.im} ∧
    ∀ (δ : Gamma0 q) z, series χ n φ (δ.val • z) = nebentypus χ δ * series χ n φ z := by
  have hz : ∀ y < a, φ y = 0 := by
    intro y hy
    by_contra h
    exact (not_le_of_gt hy) (hs h).1
  exact ⟨summable_norm_term χ n φ ha hz, locallyFinite_term_support χ n φ ha hz,
    continuous_series χ n φ ha hz hφ.continuous, contDiffOn_series χ n φ ha hz hφ,
    series_smul χ n φ⟩

end DirichletWeylBound.PoincareSeries
