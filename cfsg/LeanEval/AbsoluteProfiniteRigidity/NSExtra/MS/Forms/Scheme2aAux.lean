module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Schemes

/-!
# Forms families: semilinear conjugation of matrices and normalisers of sets of matrices

`BLUEPRINT-MSForms.md` §2, case 2a.  Helpers for `Scheme2a` (and the other `2x` schemes): the semilinear conjugation
`X ↦ A · φ(X) · A⁻¹` on `Matrix ι ι K`, its compatibility with commutants, centres of commutants
and `normSet`.

**References.** Aschbacher, *On the maximal subgroups of the finite classical groups*, Invent. Math. 76 (1984); Kleidman–Liebeck, *The subgroup structure of the finite classical groups*, Ch. 4; the scheme count is the Mann–Shalev step of Nikolov–Segal, *On finitely generated profinite groups, I*, Ann. Math. 165 (2007) (arXiv 1102.3037), §§ on the class bound.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix CFSG.Open NikolovSegal.KeyThm.T1.ClassNum

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]

/-- The semilinear conjugation `X ↦ A · φ(X) · A⁻¹` on matrices. -/
noncomputable def semiM (A : GL ι K) (φ : K ≃+* K) (X : Matrix ι ι K) : Matrix ι ι K :=
  (A : Matrix ι ι K) * X.map φ * ((A⁻¹ : GL ι K) : Matrix ι ι K)

/-- Inverse of `semiM`. -/
noncomputable def semiMInv (A : GL ι K) (φ : K ≃+* K) (Y : Matrix ι ι K) : Matrix ι ι K :=
  (((A⁻¹ : GL ι K) : Matrix ι ι K) * Y * (A : Matrix ι ι K)).map φ.symm

/-- `A⁻¹ * A = 1` as matrices. -/
lemma coe_inv_mul' (A : GL ι K) :
    ((A⁻¹ : GL ι K) : Matrix ι ι K) * (A : Matrix ι ι K) = 1 := by
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one]

/-- `A * A⁻¹ = 1` as matrices. -/
lemma coe_mul_inv' (A : GL ι K) :
    (A : Matrix ι ι K) * ((A⁻¹ : GL ι K) : Matrix ι ι K) = 1 := by
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one]

/-- Mapping entrywise by `φ.symm` and then by `φ` is the identity on matrices. -/
lemma map_symm_map (φ : K ≃+* K) (M : Matrix ι ι K) : (M.map φ.symm).map φ = M := by
  ext i j; simp

/-- `semiM A φ` is multiplicative: `semiM (X * Y) = semiM X * semiM Y`. -/
lemma semiM_mul (A : GL ι K) (φ : K ≃+* K) (X Y : Matrix ι ι K) :
    semiM A φ (X * Y) = semiM A φ X * semiM A φ Y := by
  have h := coe_inv_mul' A
  have hm : (X * Y).map φ = X.map φ * Y.map φ := Matrix.map_mul (f := φ.toRingHom)
  unfold semiM
  rw [hm]
  generalize (A : Matrix ι ι K) = a at *
  generalize ((A⁻¹ : GL ι K) : Matrix ι ι K) = b at *
  calc a * (X.map φ * Y.map φ) * b = a * X.map φ * (b * a) * Y.map φ * b := by
        rw [h, mul_one]; simp only [mul_assoc]
    _ = _ := by simp only [mul_assoc]

/-- `semiM A φ` preserves `1`. -/
lemma semiM_one (A : GL ι K) (φ : K ≃+* K) : semiM A φ 1 = 1 := by
  have h := coe_mul_inv' A
  have hm : (1 : Matrix ι ι K).map φ = 1 := Matrix.map_one φ.toRingHom (map_zero _) (map_one _)
  unfold semiM
  rw [hm, mul_one, h]

/-- `semiM A φ` preserves `0`. -/
lemma semiM_zero (A : GL ι K) (φ : K ≃+* K) : semiM A φ 0 = 0 := by
  simp [semiM]

/-- `semiMInv A φ` is a left inverse of `semiM A φ`. -/
lemma semiMInv_semiM (A : GL ι K) (φ : K ≃+* K) (X : Matrix ι ι K) :
    semiMInv A φ (semiM A φ X) = X := by
  have h1 := coe_inv_mul' A
  have h2 := coe_mul_inv' A
  unfold semiMInv semiM
  have : ((A⁻¹ : GL ι K) : Matrix ι ι K) * ((A : Matrix ι ι K) * X.map φ *
      ((A⁻¹ : GL ι K) : Matrix ι ι K)) * (A : Matrix ι ι K) = X.map φ := by
    generalize (A : Matrix ι ι K) = a at *
    generalize ((A⁻¹ : GL ι K) : Matrix ι ι K) = b at *
    calc b * (a * X.map φ * b) * a = (b * a) * X.map φ * (b * a) := by simp only [mul_assoc]
      _ = _ := by rw [h1]; simp
  rw [this]
  ext i j
  simp

/-- `semiMInv A φ` is a right inverse of `semiM A φ`. -/
lemma semiM_semiMInv (A : GL ι K) (φ : K ≃+* K) (Y : Matrix ι ι K) :
    semiM A φ (semiMInv A φ Y) = Y := by
  have h1 := coe_inv_mul' A
  have h2 := coe_mul_inv' A
  unfold semiMInv semiM
  rw [map_symm_map]
  generalize (A : Matrix ι ι K) = a at *
  generalize ((A⁻¹ : GL ι K) : Matrix ι ι K) = b at *
  calc a * (b * Y * a) * b = (a * b) * Y * (a * b) := by simp only [mul_assoc]
    _ = _ := by rw [h2]; simp

/-- `semiM A φ` is injective. -/
lemma semiM_injective (A : GL ι K) (φ : K ≃+* K) : Function.Injective (semiM A φ) :=
  Function.LeftInverse.injective (semiMInv_semiM A φ)

/-- `semiM A φ` is surjective. -/
lemma semiM_surjective (A : GL ι K) (φ : K ≃+* K) : Function.Surjective (semiM A φ) :=
  Function.RightInverse.surjective (semiM_semiMInv A φ)

/-- The matrix of `semiConj A φ g` is `semiM A φ g`. -/
lemma semiConj_val (A : GL ι K) (φ : K ≃+* K) (g : GL ι K) :
    ((semiConj A φ g : GL ι K) : Matrix ι ι K) = semiM A φ (g : Matrix ι ι K) := by
  simp [semiConj, fieldAutGL, semiM]

/-- Unfolding membership in `normSet C`: `g` conjugates `C` into and out of itself. -/
lemma mem_normSet_iff (C : Set (Matrix ι ι K)) (g : GL ι K) :
    g ∈ normSet C ↔ ∀ X, X ∈ C ↔ (g : Matrix ι ι K) * X * ((g⁻¹ : GL ι K) : Matrix ι ι K) ∈ C :=
  Iff.rfl

/-- Semilinear conjugation intertwines the conjugation actions: `semiConj g` conjugating `semiM Y` is `semiM` of `g Y g⁻¹`. -/
lemma semiConj_conj (A : GL ι K) (φ : K ≃+* K) (g : GL ι K) (Y : Matrix ι ι K) :
    ((semiConj A φ g : GL ι K) : Matrix ι ι K) * semiM A φ Y *
      (((semiConj A φ g)⁻¹ : GL ι K) : Matrix ι ι K) =
    semiM A φ ((g : Matrix ι ι K) * Y * ((g⁻¹ : GL ι K) : Matrix ι ι K)) := by
  rw [← map_inv, semiConj_val, semiConj_val, semiM_mul, semiM_mul]

/-- Transport of `normSet` along a semilinear conjugation. -/
lemma map_normSet (A : GL ι K) (φ : K ≃+* K) {C C' : Set (Matrix ι ι K)}
    (hC : ∀ X, X ∈ C ↔ semiM A φ X ∈ C') :
    (normSet C).map (semiConj A φ).toMonoidHom = normSet C' := by
  have key : ∀ g : GL ι K, semiConj A φ g ∈ normSet C' ↔ g ∈ normSet C := by
    intro g
    rw [mem_normSet_iff, mem_normSet_iff]
    constructor
    · intro h Y
      have := h (semiM A φ Y)
      rw [semiConj_conj, ← hC, ← hC] at this
      exact this
    · intro h X
      obtain ⟨Y, rfl⟩ := semiM_surjective A φ X
      rw [semiConj_conj, ← hC, ← hC]
      exact h Y
  ext x
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact (key g).2 hg
  · intro hx
    refine ⟨(semiConj A φ).symm x, ?_, by simp⟩
    exact (key _).1 (by simpa using hx)

/-- If `H` is stable under `semiConj A φ`, then `X` lies in the commutant of `H` iff `semiM A φ X` does. -/
lemma commutant_iff {A : GL ι K} {φ : K ≃+* K} {H : Subgroup (GL ι K)}
    (hH : H.map (semiConj A φ).toMonoidHom = H) (X : Matrix ι ι K) :
    X ∈ commutant H ↔ semiM A φ X ∈ commutant H := by
  have hmem : ∀ h ∈ H, semiConj A φ h ∈ H := fun h hh => by
    rw [← hH]; exact ⟨h, hh, rfl⟩
  constructor
  · intro hX h hh
    rw [← hH] at hh
    obtain ⟨h0, hh0, rfl⟩ := hh
    have := hX h0 hh0
    show semiM A φ X * ((semiConj A φ h0 : GL ι K) : Matrix ι ι K) =
      ((semiConj A φ h0 : GL ι K) : Matrix ι ι K) * semiM A φ X
    rw [semiConj_val, ← semiM_mul, ← semiM_mul, this]
  · intro hX h hh
    apply semiM_injective A φ
    have := hX _ (hmem h hh)
    rw [semiConj_val] at this
    rw [semiM_mul, semiM_mul]
    exact this

/-- If `H` is stable under `semiConj A φ`, then `X` lies in the centre of the commutant of `H` iff `semiM A φ X` does. -/
lemma commCenter_iff {A : GL ι K} {φ : K ≃+* K} {H : Subgroup (GL ι K)}
    (hH : H.map (semiConj A φ).toMonoidHom = H) (X : Matrix ι ι K) :
    X ∈ commCenter H ↔ semiM A φ X ∈ commCenter H := by
  show (X ∈ commutant H ∧ _) ↔ (semiM A φ X ∈ commutant H ∧ _)
  rw [← commutant_iff hH]
  refine and_congr_right fun _ => ⟨fun h Y hY => ?_, fun h Y hY => ?_⟩
  · obtain ⟨Y, rfl⟩ := semiM_surjective A φ Y
    rw [← semiM_mul, ← semiM_mul, h Y ((commutant_iff hH Y).2 hY)]
  · apply semiM_injective A φ
    rw [semiM_mul, semiM_mul]
    exact h _ ((commutant_iff hH Y).1 hY)

/-! ### Conjugation by group elements -/

/-- Conjugation of matrices by `g ∈ GL ι K`. -/
noncomputable abbrev cj (g : GL ι K) (X : Matrix ι ι K) : Matrix ι ι K :=
  semiM g (RingEquiv.refl K) X

/-- Unfolding `cj g X = g X g⁻¹`. -/
lemma cj_def (g : GL ι K) (X : Matrix ι ι K) :
    cj g X = (g : Matrix ι ι K) * X * ((g⁻¹ : GL ι K) : Matrix ι ι K) := by
  simp [semiM]

/-- Conjugation `cj g` is multiplicative. -/
lemma cj_mul (g : GL ι K) (X Y : Matrix ι ι K) : cj g (X * Y) = cj g X * cj g Y :=
  semiM_mul _ _ _ _

/-- Conjugation is a left action: `cj (g h) = cj g ∘ cj h`. -/
lemma cj_cj (g h : GL ι K) (X : Matrix ι ι K) : cj (g * h) X = cj g (cj h X) := by
  simp [cj_def, mul_assoc]

/-- Conjugation by `1` is the identity. -/
lemma cj_one (X : Matrix ι ι K) : cj (1 : GL ι K) X = X := by simp [cj_def]

/-- Conjugation `cj g` preserves `0`. -/
lemma cj_zero (g : GL ι K) : cj g (0 : Matrix ι ι K) = 0 := semiM_zero _ _

/-- `cj g⁻¹` is a left inverse of `cj g`. -/
lemma cj_inv_cj (g : GL ι K) (X : Matrix ι ι K) : cj g⁻¹ (cj g X) = X := by
  rw [← cj_cj, inv_mul_cancel, cj_one]

/-- `cj g⁻¹` is a right inverse of `cj g`. -/
lemma cj_cj_inv (g : GL ι K) (X : Matrix ι ι K) : cj g (cj g⁻¹ X) = X := by
  rw [← cj_cj, mul_inv_cancel, cj_one]

/-- Scalar matrices act trivially by conjugation. -/
lemma cj_of_mem_scalars {g : GL ι K} (hg : g ∈ StatedScalars ι K) (X : Matrix ι ι K) :
    cj g X = X := by
  obtain ⟨u, rfl⟩ := hg
  have hc : ((Matrix.GeneralLinearGroup.scalar ι u : GL ι K) : Matrix ι ι K) * X =
      X * ((Matrix.GeneralLinearGroup.scalar ι u : GL ι K) : Matrix ι ι K) := by
    rw [Matrix.GeneralLinearGroup.coe_scalar]
    exact (Matrix.scalar_commute _ (Commute.all _) X).eq
  rw [cj_def, hc, mul_assoc, coe_mul_inv', mul_one]

/-! ### Properness: no nontrivial idempotent in the centre of the commutant is normalised -/

/-- The stabiliser of a matrix `e` in `Ŝ` under conjugation. -/
def stabCj (Ŝ : Subgroup (GL ι K)) (e : Matrix ι ι K) : Subgroup Ŝ where
  carrier := {s | cj (s : GL ι K) e = e}
  mul_mem' := fun {a b} ha hb => by
    show cj ((a : GL ι K) * (b : GL ι K)) e = e
    rw [cj_cj]
    exact (congrArg (cj (a : GL ι K)) hb).trans ha
  one_mem' := by show cj (1 : GL ι K) e = e; exact cj_one e
  inv_mem' := fun {a} ha => by
    show cj ((a : GL ι K)⁻¹) e = e
    calc cj (a : GL ι K)⁻¹ e = cj (a : GL ι K)⁻¹ (cj (a : GL ι K) e) := by
          rw [show cj (a : GL ι K) e = e from ha]
      _ = e := cj_inv_cj _ _

/-- Membership in the stabiliser `stabCj Ŝ e` of a matrix `e` under conjugation. -/
lemma mem_stabCj {Ŝ : Subgroup (GL ι K)} {e : Matrix ι ι K} (s : Ŝ) :
    s ∈ stabCj Ŝ e ↔ cj (s : GL ι K) e = e := Iff.rfl

/-- If the conjugates of an idempotent `e ≠ 0` by `Ŝ` are equal to `e` or orthogonal to it, the
stabiliser of `e` has index at most `|ι|`. -/
lemma stabCj_index_le [Finite K] {Ŝ : Subgroup (GL ι K)} {e : Matrix ι ι K} (hee : e * e = e)
    (he0 : e ≠ 0) (orth : ∀ u ∈ Ŝ, e * cj u e ≠ 0 → cj u e = e) :
    (stabCj Ŝ e).index ≤ Fintype.card ι := by
  classical
  have orth2 : ∀ s t : Ŝ, s⁻¹ * t ∉ stabCj Ŝ e → cj (s : GL ι K) e * cj (t : GL ι K) e = 0 := by
    intro s t hst
    by_contra hne
    apply hst
    have h1 : cj (t : GL ι K) e = cj (s : GL ι K) (cj ((s⁻¹ * t : Ŝ) : GL ι K) e) := by
      rw [← cj_cj]; simp
    rw [h1, ← cj_mul] at hne
    have h2 : e * cj ((s⁻¹ * t : Ŝ) : GL ι K) e ≠ 0 := fun h => hne (by rw [h, cj_zero])
    exact orth _ (s⁻¹ * t).2 h2
  haveI : Fintype (Ŝ ⧸ stabCj Ŝ e) := Fintype.ofFinite _
  let rep : Ŝ ⧸ stabCj Ŝ e → Ŝ := fun q => Classical.choose (QuotientGroup.mk_surjective q)
  have hrep : ∀ q, ((rep q : Ŝ) : Ŝ ⧸ stabCj Ŝ e) = q :=
    fun q => Classical.choose_spec (QuotientGroup.mk_surjective q)
  let F : Ŝ ⧸ stabCj Ŝ e → Matrix ι ι K := fun q => cj (rep q : GL ι K) e
  have hFne : ∀ q, F q ≠ 0 := fun q h => he0 (by
    have := cj_inv_cj (rep q : GL ι K) e
    simp only [F] at h
    rw [h, cj_zero] at this; exact this.symm)
  have hFF : ∀ q, F q * F q = F q := fun q => by simp only [F]; rw [← cj_mul, hee]
  have hFo : ∀ q q', q ≠ q' → F q * F q' = 0 := by
    intro q q' hqq
    apply orth2
    intro hmem
    apply hqq
    have : ((rep q : Ŝ) : Ŝ ⧸ stabCj Ŝ e) = ((rep q' : Ŝ) : Ŝ ⧸ stabCj Ŝ e) :=
      QuotientGroup.eq.2 hmem
    rwa [hrep, hrep] at this
  have hex : ∀ M : Matrix ι ι K, M ≠ 0 → ∃ w, M *ᵥ w ≠ 0 := by
    intro M hM
    by_contra hcon
    push Not at hcon
    apply hM
    exact Matrix.toLin'.injective (LinearMap.ext fun v => by simpa using hcon v)
  choose w hw using fun q => hex (F q) (hFne q)
  have hli : LinearIndependent K (fun q => F q *ᵥ w q) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have h1 := congrArg (fun x => F j *ᵥ x) hg
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, Matrix.mulVec_zero] at h1
    rw [Finset.sum_eq_single j] at h1
    · rw [Matrix.mulVec_mulVec, hFF] at h1
      rcases smul_eq_zero.1 h1 with h | h
      · exact h
      · exact absurd h (hw j)
    · intro i _ hij
      rw [Matrix.mulVec_mulVec, hFo j i (Ne.symm hij), Matrix.zero_mulVec, smul_zero]
    · simp
  have := hli.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card] at this
  simpa [Subgroup.index, Nat.card_eq_fintype_card] using this

/-- A minimal nonzero idempotent `e` of a commutative `Ŝ`-stable subalgebra has conjugates equal to
or orthogonal to `e`. -/
lemma orth_of_minimal {Ŝ : Subgroup (GL ι K)} (Z : Subalgebra K (Matrix ι ι K))
    (hZc : ∀ x ∈ Z, ∀ y ∈ Z, x * y = y * x)
    (hZ : ∀ s ∈ Ŝ, ∀ X, X ∈ Z → cj s X ∈ Z) {e : Matrix ι ι K} (heZ : e ∈ Z) (hee : e * e = e)
    (he0 : e ≠ 0)
    (hm : ∀ g ∈ Z, g * g = g → g ≠ 0 → g * e = g → e * g = g → g = e) :
    ∀ u ∈ Ŝ, e * cj u e ≠ 0 → cj u e = e := by
  intro u hu hne
  have hu' : u⁻¹ ∈ Ŝ := Ŝ.inv_mem hu
  have hfZ : cj u e ∈ Z := hZ u hu e heZ
  have hff : cj u e * cj u e = cj u e := by rw [← cj_mul, hee]
  have hef : cj u e * e = e * cj u e := hZc _ hfZ e heZ
  have hp : e * cj u e = e := by
    apply hm (e * cj u e) (Z.mul_mem heZ hfZ) _ hne
    · calc e * cj u e * e = e * (cj u e * e) := mul_assoc _ _ _
        _ = e * (e * cj u e) := by rw [hef]
        _ = (e * e) * cj u e := (mul_assoc _ _ _).symm
        _ = e * cj u e := by rw [hee]
    · exact (mul_assoc _ _ _).symm.trans (by rw [hee])
    · calc e * cj u e * (e * cj u e) = e * (cj u e * e) * cj u e := by simp only [mul_assoc]
        _ = e * (e * cj u e) * cj u e := by rw [hef]
        _ = (e * e) * (cj u e * cj u e) := by simp only [mul_assoc]
        _ = e * cj u e := by rw [hee, hff]
  have hf'Z : cj u⁻¹ e ∈ Z := hZ _ hu' e heZ
  have hf'f' : cj u⁻¹ e * cj u⁻¹ e = cj u⁻¹ e := by rw [← cj_mul, hee]
  have hf'0 : cj u⁻¹ e ≠ 0 := fun h => he0 (by
    have := cj_cj_inv u e
    rw [h, cj_zero] at this; exact this.symm)
  have hf'e : cj u⁻¹ e * e = cj u⁻¹ e := by
    have := congrArg (cj u⁻¹) hp
    rw [cj_mul, cj_inv_cj] at this
    exact this
  have hef' : e * cj u⁻¹ e = cj u⁻¹ e := by
    rw [hZc e heZ _ hf'Z]; exact hf'e
  have hfe : cj u⁻¹ e = e := hm _ hf'Z hf'f' hf'0 hf'e hef'
  calc cj u e = cj u (cj u⁻¹ e) := by rw [hfe]
    _ = e := cj_cj_inv u e

/-- Existence of a minimal nonzero idempotent in a finite family closed under nothing: any nonempty
set of idempotents has an element `e` such that no `g ≠ e` in the set satisfies `g e = e g = g`. -/
lemma exists_minimal_idem [Finite K] (P : Set (Matrix ι ι K)) (hP : P.Nonempty) :
    ∃ e ∈ P, ∀ g ∈ P, g * e = g → e * g = g → g = e := by
  let r : Matrix ι ι K → Matrix ι ι K → Prop := fun g e => g ≠ e ∧ g * e = g ∧ e * g = g
  haveI : IsTrans _ r := ⟨fun a b c hab hbc => by
    refine ⟨fun h => ?_, ?_, ?_⟩
    · subst h
      exact hab.1 (hab.2.1.symm.trans hbc.2.2)
    · calc a * c = (a * b) * c := by rw [hab.2.1]
        _ = a * (b * c) := mul_assoc _ _ _
        _ = a * b := by rw [hbc.2.1]
        _ = a := hab.2.1
    · calc c * a = c * (b * a) := by rw [hab.2.2]
        _ = (c * b) * a := (mul_assoc _ _ _).symm
        _ = b * a := by rw [hbc.2.2]
        _ = a := hab.2.2⟩
  haveI : Std.Irrefl r := ⟨fun a h => h.1 rfl⟩
  have wf : WellFounded r := Finite.wellFounded_of_trans_of_irrefl r
  obtain ⟨e, he, hmin_e⟩ := wf.has_min P hP
  refine ⟨e, he, fun g hg h1 h2 => ?_⟩
  by_contra hne
  exact hmin_e g hg ⟨hne, h1, h2⟩

/-- If `Ŝ` has scalar commutant, `StatedProj Ŝ` has no proper subgroup of index `≤ |ι|`, then `Ŝ`
does not normalise the centre of the commutant of any subgroup with a nontrivial idempotent
there (primitive idempotents are permuted by `Ŝ`). -/
theorem not_le_normSet_commCenter {Ŝ : Subgroup (GL ι K)} [Finite K]
    (hsc : IsScalarCommutant Ŝ)
    (hmin : ∀ H : Subgroup (StatedProj Ŝ), H ≠ ⊤ → Fintype.card ι < H.index)
    (H : Subgroup (GL ι K)) (hH : HasNontrivIdem (commCenter H)) :
    ¬ Ŝ ≤ normSet ((commCenter H : Subalgebra K (Matrix ι ι K)) : Set (Matrix ι ι K)) := by
  classical
  intro hle
  obtain ⟨e0, he0Z, he0i, he0n, he01⟩ := hH
  have hZc : ∀ x ∈ commCenter H, ∀ y ∈ commCenter H, x * y = y * x :=
    fun x hx y hy => hx.2 y hy.1
  have hZ : ∀ s ∈ Ŝ, ∀ X, X ∈ commCenter H → cj s X ∈ commCenter H := fun s hs X hX => by
    rw [cj_def]; exact ((mem_normSet_iff _ _).1 (hle hs) X).1 hX
  obtain ⟨e, ⟨heZ, hee, he0'⟩, hmin_e⟩ := exists_minimal_idem
    {e | e ∈ commCenter H ∧ e * e = e ∧ e ≠ 0} ⟨e0, he0Z, he0i, he0n⟩
  have hm : ∀ g ∈ commCenter H, g * g = g → g ≠ 0 → g * e = g → e * g = g → g = e :=
    fun g hg hgg hg0 h1 h2 => hmin_e g ⟨hg, hgg, hg0⟩ h1 h2
  have orth := orth_of_minimal (Ŝ := Ŝ) (commCenter H) hZc hZ heZ hee he0' hm
  have hcard := stabCj_index_le (Ŝ := Ŝ) hee he0' orth
  have hker : (projS Ŝ).ker ≤ stabCj Ŝ e := by
    intro s hs
    rw [projS, QuotientGroup.ker_mk'] at hs
    exact cj_of_mem_scalars hs e
  have htop : stabCj Ŝ e = ⊤ := by
    by_contra hne
    let H1 : Subgroup (StatedProj Ŝ) := (stabCj Ŝ e).map (projS Ŝ)
    have hsurj : Function.Surjective (projS Ŝ) := QuotientGroup.mk'_surjective _
    have hcm : H1.comap (projS Ŝ) = stabCj Ŝ e := by
      rw [Subgroup.comap_map_eq]; exact sup_eq_left.2 hker
    have hidx : H1.index = (stabCj Ŝ e).index := by
      rw [← Subgroup.index_comap_of_surjective _ hsurj, hcm]
    have hH1 : H1 ≠ ⊤ := by
      intro h
      apply hne
      rw [← hcm, h, Subgroup.comap_top]
    have := hmin H1 hH1
    omega
  have hcomm : e ∈ commutant Ŝ := by
    intro s hs
    have h1 : cj s e = e := by
      have : (⟨s, hs⟩ : Ŝ) ∈ stabCj Ŝ e := htop ▸ Subgroup.mem_top _
      exact this
    rw [cj_def] at h1
    calc e * (s : Matrix ι ι K) = ((s : Matrix ι ι K) * e * ((s⁻¹ : GL ι K) : Matrix ι ι K)) *
          (s : Matrix ι ι K) := by rw [h1]
      _ = _ := by
        rw [mul_assoc, mul_assoc, coe_inv_mul', mul_one]
  obtain ⟨c, hc⟩ := hsc e hcomm
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact he0' (Subsingleton.elim _ _)
  obtain ⟨i⟩ := hne
  have hc1 : c = 1 := by
    have h1 : (e * e) i i = e i i := by rw [hee]
    rw [hc] at h1
    simp [Matrix.mul_apply, Matrix.one_apply] at h1
    have hc0 : c ≠ 0 := fun h => he0' (by rw [hc, h]; simp)
    exact mul_left_cancel₀ hc0 (by rw [mul_one]; exact h1)
  have he1 : e = 1 := by rw [hc, hc1]; simp
  exact he01 ((hm e0 he0Z he0i he0n (by rw [he1, mul_one]) (by rw [he1, one_mul])).trans he1)

end NikolovSegal.MS.Forms
