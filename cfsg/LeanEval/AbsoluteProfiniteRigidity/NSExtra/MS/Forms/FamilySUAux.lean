module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Generic
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.ClassNum.Groups

/-!
# Forms families: unitary groups, auxiliary lemmas

`BLUEPRINT-MSForms.md` §4 (family data for `StatedSU`).

Unitary transvections `x ↦ x + a B(x, v) v` (`B = matForm 1 σ`, `B(v, v) = 0`, `a + σ a = 0`), the
isotropic vectors `e_i + c e_j` (`c σ(c) = -1`), and from these:
* `irred_of_tv`: any subgroup of `GL` containing all unitary transvections is irreducible (`n ≥ 3`);
* `scalar_of_tv`: such a subgroup has scalar commutant (`n ≥ 3`);
* `mem_normalizer_isom_inf_ker`: similitudes of a form normalise the determinant-one isometry group.

The transvections are the unitary analogues of the Siegel transformations of Taylor, *The
geometry of the classical groups*; cf. Kleidman–Liebeck, ch. 2.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix CFSG.Open NikolovSegal.KeyThm.T1.ClassNum

section Field

/-- In a finite field with a nontrivial involution `σ`, every `σ`-fixed element is a norm
`a * σ a` (copy of the private lemma of `FormsWitt`). -/
theorem suAux_exists_norm_eq {L : Type*} [Field L] [Finite L] (σ : L ≃+* L)
    (hσ : ∀ x, σ (σ x) = x) (hne : σ ≠ RingEquiv.refl L) (c : L) (hc : σ c = c) :
    ∃ a : L, a * σ a = c := by
  classical
  let σ' : RingAut L := σ
  let H : Subgroup (RingAut L) := Subgroup.zpowers σ'
  haveI : Finite (RingAut L) := Finite.of_injective (fun f : RingAut L => (f : L → L))
    DFunLike.coe_injective
  haveI : Fintype H := Fintype.ofFinite H
  have hord : orderOf σ' = 2 := by
    apply orderOf_eq_prime
    · ext x; simpa [σ', pow_two] using hσ x
    · exact hne
  have hcard : Fintype.card H = 2 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, hord]
  let F := FixedPoints.subfield H L
  have hfin : Module.finrank F L = 2 := by
    rw [FixedPoints.finrank_eq_card H L, hcard]
  haveI : IsGalois F L := IsGalois.of_fixed_field L H
  haveI : FiniteDimensional F L := Module.finite_of_finrank_pos (by omega)
  have hF : ∀ a : F, σ (a : L) = a := by
    intro a
    have := a.2 ⟨σ', Subgroup.mem_zpowers _⟩
    exact this
  let τ : L ≃ₐ[F] L := { σ with commutes' := fun a => hF a }
  have hτ : τ ≠ 1 := by
    intro h
    apply hne
    ext x
    exact congrArg (fun f : L ≃ₐ[F] L => f x) h
  have hcardG : Nat.card (L ≃ₐ[F] L) = 2 := by
    rw [IsGalois.card_aut_eq_finrank, hfin]
  have huniv : (Finset.univ : Finset (L ≃ₐ[F] L)) = {1, τ} := by
    symm
    apply Finset.eq_univ_of_card
    rw [Finset.card_pair hτ.symm, ← Nat.card_eq_fintype_card, hcardG]
  have hinv : σ'⁻¹ = σ' := by
    rw [inv_eq_iff_mul_eq_one]; ext x; simpa [σ', pow_two] using hσ x
  have hz : ∀ n : ℤ, (σ' ^ n) c = c := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih => rw [_root_.zpow_add_one]; simpa [σ', hc] using ih
    | pred k ih => rw [_root_.zpow_sub_one, hinv]; simpa [σ', hc] using ih
  have hcF : c ∈ F := fun g => by
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp g.2
    show (g : RingAut L) c = c
    rw [← hn]
    exact hz n
  obtain ⟨a, ha⟩ := FiniteField.norm_surjective F L ⟨c, hcF⟩
  refine ⟨a, ?_⟩
  have := Algebra.norm_eq_prod_automorphisms F a
  rw [ha, huniv, Finset.prod_pair hτ.symm] at this
  exact this.symm

variable {K : Type} [Field K] [Finite K] (σ : K →+* K)

/-- Two distinct elements `c ≠ c'` with `c σ c = c' σ c' = -1`. -/
theorem suAux_two_norms (hσ : ∀ x, σ (σ x) = x) (hne : ∃ d, σ d ≠ d) :
    ∃ c c' : K, c * σ c = -1 ∧ c' * σ c' = -1 ∧ c ≠ c' := by
  let σe : K ≃+* K :=
    { toFun := σ, invFun := σ, left_inv := hσ, right_inv := hσ, map_mul' := map_mul σ,
      map_add' := map_add σ }
  have hσe : ∀ x, σe x = σ x := fun _ => rfl
  have hne' : σe ≠ RingEquiv.refl K := by
    intro h
    obtain ⟨d, hd⟩ := hne
    exact hd (by simpa [hσe] using congrArg (fun e : K ≃+* K => e d) h)
  obtain ⟨c, hc⟩ := suAux_exists_norm_eq σe (fun x => by simp only [hσe]; exact hσ x) hne' (-1)
    (by simp [hσe])
  obtain ⟨d, hd⟩ := hne
  have hd0 : d ≠ 0 := by rintro rfl; exact hd (map_zero σ)
  have hσd0 : σ d ≠ 0 := fun h => hd0 (by simpa [hσ] using congrArg σ h)
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp [hσe] at hc
  have hc' : c * σ c = -1 := hc
  refine ⟨c, c * (σ d / d), hc', ?_, ?_⟩
  · rw [map_mul, map_div₀, hσ]
    have : c * (σ d / d) * (σ c * (d / σ d)) = (c * σ c) * ((σ d / d) * (d / σ d)) := by ring
    rw [this, hc', div_mul_div_comm, mul_comm (σ d) d, div_self (mul_ne_zero hd0 hσd0)]
    simp
  · intro h
    have : c * (σ d / d) = c * 1 := by rw [← h, mul_one]
    have h1 := mul_left_cancel₀ hc0 this
    rw [div_eq_one_iff_eq hd0] at h1
    exact hd h1

/-- A nonzero `a` with `a + σ a = 0`. -/
theorem suAux_trace_zero (hσ : ∀ x, σ (σ x) = x) (hne : ∃ d, σ d ≠ d) :
    ∃ a : K, a ≠ 0 ∧ a + σ a = 0 := by
  obtain ⟨d, hd⟩ := hne
  refine ⟨d - σ d, sub_ne_zero.2 (Ne.symm hd), ?_⟩
  rw [map_sub, hσ]; ring

end Field

section Forms

variable {n : ℕ} {K : Type} [Field K] (σ : K →+* K)

/-- The identity-Gram sesquilinear form is `x ↦ y ↦ ∑ x m * σ (y m)`. -/
theorem suAux_form_apply (x y : Fin n → K) :
    matForm (1 : Matrix (Fin n) (Fin n) K) σ x y = ∑ m, x m * σ (y m) := by
  simp [matForm_apply, dotProduct]

/-- Value of the identity-Gram form on `a e_i + b e_j` against `y`. -/
theorem suAux_form_pair (i j : Fin n) (a b : K) (y : Fin n → K) :
    matForm (1 : Matrix (Fin n) (Fin n) K) σ (Pi.single i a + Pi.single j b) y =
      a * σ (y i) + b * σ (y j) := by
  rw [map_add, LinearMap.add_apply]
  simp [suAux_form_apply, Pi.single_apply]

/-- The vector `e_i + c e_j`. -/
def isoV (i j : Fin n) (c : K) : Fin n → K := Pi.single i 1 + Pi.single j c

/-- The vector `e_i + c e_j` with `c σ(c) = -1` is isotropic for the identity-Gram form. -/
theorem isoV_self (i j : Fin n) (hij : i ≠ j) (c : K) (hc : c * σ c = -1) :
    matForm (1 : Matrix (Fin n) (Fin n) K) σ (isoV i j c) (isoV i j c) = 0 := by
  rw [isoV, suAux_form_pair]
  simp [Pi.single_apply, hij, hij.symm, hc]

/-- The unitary transvection matrix `1 + a • v σ(v)ᵀ`. -/
def tvMat (a : K) (v : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  1 + Matrix.vecMulVec (a • v) (fun i => σ (v i))

/-- Action of the unitary transvection matrix `tvMat σ a v` on a vector. -/
theorem tvMat_mulVec (a : K) (v x : Fin n → K) :
    tvMat σ a v *ᵥ x = x + (a * (x ⬝ᵥ fun i => σ (v i))) • v := by
  rw [tvMat, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec]
  congr 1
  rw [dotProduct_comm, op_smul_eq_smul, smul_smul, mul_comm]

variable {σ}

/-- Composing two transvections along an isotropic `v` adds the parameters. -/
theorem tvMat_mulVec_mulVec (a b : K) (v x : Fin n → K)
    (hv : (v ⬝ᵥ fun i => σ (v i)) = 0) :
    tvMat σ a v *ᵥ (tvMat σ b v *ᵥ x) = x + ((a + b) * (x ⬝ᵥ fun i => σ (v i))) • v := by
  rw [tvMat_mulVec, tvMat_mulVec, add_dotProduct, smul_dotProduct, hv]
  simp only [smul_eq_mul, mul_zero, add_zero, add_smul, add_mul]
  abel

/-- For isotropic `v`, `tvMat σ a v` and `tvMat σ (-a) v` are mutually inverse. -/
theorem tvMat_mul_neg (a : K) (v : Fin n → K)
    (hv : (v ⬝ᵥ fun i => σ (v i)) = 0) : tvMat σ a v * tvMat σ (-a) v = 1 :=
  Matrix.ext_iff_mulVec.2 fun x => by
    rw [← Matrix.mulVec_mulVec, tvMat_mulVec_mulVec a (-a) v x hv]; simp

/-- A unitary transvection along an isotropic vector has determinant `1`. -/
theorem tvMat_det (a : K) (v : Fin n → K) (hv : (v ⬝ᵥ fun i => σ (v i)) = 0) :
    (tvMat σ a v).det = 1 := by
  rw [tvMat, Matrix.vecMulVec_eq Unit, Matrix.det_one_add_replicateCol_mul_replicateRow,
    dotProduct_comm, smul_dotProduct, hv]
  simp

/-- The unitary transvection as an element of `GL`. -/
def tvGL (a : K) (v : Fin n → K) (hv : (v ⬝ᵥ fun i => σ (v i)) = 0) : GL (Fin n) K :=
  ⟨tvMat σ a v, tvMat σ (-a) v, tvMat_mul_neg a v hv, by simpa using tvMat_mul_neg (-a) v hv⟩

/-- Underlying matrix of the `GL` element `tvGL a v hv`. -/
theorem tvGL_coe (a : K) (v : Fin n → K) (hv : (v ⬝ᵥ fun i => σ (v i)) = 0) :
    ((tvGL (σ := σ) a v hv : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = tvMat σ a v := rfl

/-- The identity-Gram form at `(v, v)` is `v ⬝ᵥ σ v`. -/
theorem form_one_apply_self (v : Fin n → K) :
    matForm (1 : Matrix (Fin n) (Fin n) K) σ v v = v ⬝ᵥ fun i => σ (v i) := by
  simp [matForm_apply]

/-- The identity-Gram form at `(x, v)` is `x ⬝ᵥ σ v`. -/
theorem form_one_dot (x v : Fin n → K) :
    matForm (1 : Matrix (Fin n) (Fin n) K) σ x v = x ⬝ᵥ fun i => σ (v i) := by
  simp [matForm_apply]

/-- Unitary transvections `x ↦ x + a B(x, v) v` (`B(v,v) = 0`, `a + σ a = 0`) preserve the identity-Gram form. -/
theorem tvMat_isom (hσ : ∀ x, σ (σ x) = x) (a : K) (v : Fin n → K)
    (hv : matForm (1 : Matrix (Fin n) (Fin n) K) σ v v = 0) (ha : a + σ a = 0) (x y : Fin n → K) :
    matForm (1 : Matrix (Fin n) (Fin n) K) σ (tvMat σ a v *ᵥ x) (tvMat σ a v *ᵥ y) =
      matForm (1 : Matrix (Fin n) (Fin n) K) σ x y := by
  have hB := isEpsHermitian_matForm_one (ι := Fin n) σ hσ
  rw [tvMat_mulVec, tvMat_mulVec, ← form_one_dot, ← form_one_dot]
  have h1 := hB.symm y v
  rw [one_mul] at h1
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_smulₛₗ,
    smul_eq_mul, map_mul, hv]
  rw [h1]
  linear_combination (σ (matForm (1 : Matrix (Fin n) (Fin n) K) σ y v) *
    matForm (1 : Matrix (Fin n) (Fin n) K) σ x v) * ha


/-- The `i`-th coordinate of `e_i + c e_j` is `1`. -/
theorem isoV_fst {i j : Fin n} (hij : i ≠ j) (c : K) : isoV i j c i = 1 := by
  simp [isoV, Pi.single_apply, hij]

/-- The `j`-th coordinate of `e_i + c e_j` is `c`. -/
theorem isoV_snd {i j : Fin n} (hij : i ≠ j) (c : K) : isoV i j c j = c := by
  simp [isoV, Pi.single_apply, hij.symm]

/-- All other coordinates of `e_i + c e_j` vanish. -/
theorem isoV_other {i j m : Fin n} (hi : m ≠ i) (hj : m ≠ j) (c : K) : isoV i j c m = 0 := by
  simp [isoV, Pi.single_apply, hi, hj]

/-- Form of `e_i + c e_j` against `y`: `σ (y i) + c σ (y j)`. -/
theorem form_isoV_left (hσ : ∀ x, σ (σ x) = x) (i j : Fin n) (c : K) (y : Fin n → K) :
    matForm (1 : Matrix (Fin n) (Fin n) K) σ (isoV i j c) y = σ (y i) + c * σ (y j) := by
  rw [isoV, suAux_form_pair]; ring

/-- Form of `x` against `e_i + c e_j`: `x i + σ c x j`. -/
theorem form_isoV_right (hσ : ∀ x, σ (σ x) = x) (i j : Fin n) (c : K) (x : Fin n → K) :
    matForm (1 : Matrix (Fin n) (Fin n) K) σ x (isoV i j c) = x i + σ c * x j := by
  have h := (isEpsHermitian_matForm_one (ι := Fin n) σ hσ).symm (isoV i j c) x
  rw [one_mul, form_isoV_left hσ] at h
  rw [h, map_add, map_mul, hσ, hσ]

/-- For `n ≥ 3` and `k, j : Fin n` there is an index different from both. -/
theorem exists_third (hn : 3 ≤ n) (k j : Fin n) : ∃ i : Fin n, i ≠ k ∧ i ≠ j := by
  classical
  have h : ({k, j} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt (Finset.card_le_two) (by omega)
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
  exact ⟨i, hi.1, hi.2⟩

/-- A single-coordinate vector `b e_i` is `b` times the standard basis vector. -/
theorem single_eq_smul (i : Fin n) (b : K) : (Pi.single i b : Fin n → K) = b • Pi.single i 1 := by
  ext m; simp [Pi.single_apply]

section Generic

variable (hσ : ∀ x, σ (σ x) = x) (hne : ∃ d, σ d ≠ d) {H : Subgroup (GL (Fin n) K)}

/-- `H` contains all unitary transvections. -/
def ContainsTv (σ : K →+* K) (H : Subgroup (GL (Fin n) K)) : Prop :=
  ∀ (v : Fin n → K) (a : K), matForm (1 : Matrix (Fin n) (Fin n) K) σ v v = 0 → a + σ a = 0 →
    ∃ g ∈ H, (g : Matrix (Fin n) (Fin n) K) = tvMat σ a v

variable [Finite K]
include hσ hne

/-- If a subspace `W` stable under a group containing all unitary transvections contains `w`, then it contains every isotropic `v` with `B(w, v) ≠ 0`. -/
theorem inv_iso (hT : ContainsTv σ H) {W : Submodule K (Fin n → K)}
    (hW : ∀ h ∈ H, ∀ v ∈ W, (h : Matrix (Fin n) (Fin n) K) *ᵥ v ∈ W)
    {w v : Fin n → K} (hw : w ∈ W)
    (hv : matForm (1 : Matrix (Fin n) (Fin n) K) σ v v = 0)
    (hwv : matForm (1 : Matrix (Fin n) (Fin n) K) σ w v ≠ 0) : v ∈ W := by
  obtain ⟨a, ha0, ha⟩ := suAux_trace_zero σ hσ hne
  obtain ⟨g, hg, hgm⟩ := hT v a hv ha
  have h1 := hW g hg w hw
  rw [hgm, tvMat_mulVec] at h1
  have h2 := W.sub_mem h1 hw
  have h3 := W.smul_mem (a * (w ⬝ᵥ fun i => σ (v i)))⁻¹ h2
  rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀, one_smul] at h3
  · exact h3
  · rw [← form_one_dot]; exact mul_ne_zero ha0 hwv

/-- A subgroup of `GL_n(K)` containing all unitary transvections (`n ≥ 3`) acts irreducibly on `K^n`. -/
theorem irred_of_tv (hT : ContainsTv σ H) (hn : 3 ≤ n) :
    ∀ W : Submodule K (Fin n → K), (∀ h ∈ H, ∀ v ∈ W, (h : Matrix (Fin n) (Fin n) K) *ᵥ v ∈ W) →
      W = ⊥ ∨ W = ⊤ := by
  intro W hW
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  obtain ⟨c₁, c₂, h₁, h₂, h12⟩ := suAux_two_norms σ hσ hne
  have hc0 : ∀ c : K, c * σ c = -1 → c ≠ 0 := by
    intro c hc h; rw [h] at hc; simp at hc
  obtain ⟨k, hk⟩ : ∃ k, w k ≠ 0 := by
    by_contra h; push Not at h; exact hw0 (funext h)
  obtain ⟨j, hjk, -⟩ := exists_third hn k k
  -- an isotropic vector `e_k + c e_j` of `W`
  have hv : ∃ c, c * σ c = -1 ∧ isoV k j c ∈ W := by
    by_cases hc : matForm (1 : Matrix (Fin n) (Fin n) K) σ w (isoV k j c₁) ≠ 0
    · exact ⟨c₁, h₁, inv_iso hσ hne hT hW hwW (isoV_self σ k j hjk.symm c₁ h₁) hc⟩
    by_cases hc' : matForm (1 : Matrix (Fin n) (Fin n) K) σ w (isoV k j c₂) ≠ 0
    · exact ⟨c₂, h₂, inv_iso hσ hne hT hW hwW (isoV_self σ k j hjk.symm c₂ h₂) hc'⟩
    exfalso
    push Not at hc hc'
    rw [form_isoV_right hσ] at hc hc'
    have e : w j * (σ c₁ - σ c₂) = 0 := by linear_combination hc - hc'
    rcases mul_eq_zero.1 e with e | e
    · rw [e] at hc; simp at hc; exact hk hc
    · exact h12 (by
        have : σ c₁ = σ c₂ := sub_eq_zero.1 e
        simpa [hσ] using congrArg σ this)
  obtain ⟨c, hc, hvW⟩ := hv
  have hcne := hc0 c hc
  -- `e_m ∈ W` for `m ∉ {k, j}`
  have hu : ∀ m, m ≠ k → m ≠ j → ∀ c', c' * σ c' = -1 → isoV k m c' ∈ W := by
    intro m hmk hmj c' hc'
    refine inv_iso hσ hne hT hW hvW (isoV_self σ k m hmk.symm c' hc') ?_
    rw [form_isoV_left hσ, isoV_fst hmk.symm, isoV_other hjk hmj.symm, map_one, map_zero]
    simp
  have hel : ∀ m, m ≠ k → m ≠ j → Pi.single m (1 : K) ∈ W := by
    intro m hmk hmj
    have h := W.sub_mem (hu m hmk hmj c₁ h₁) (hu m hmk hmj c₂ h₂)
    have e : isoV k m c₁ - isoV k m c₂ = (c₁ - c₂) • Pi.single m (1 : K) := by
      simp only [isoV, single_eq_smul m c₁, single_eq_smul m c₂]
      module
    have := W.smul_mem (c₁ - c₂)⁻¹ h
    rwa [e, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 h12), one_smul] at this
  have key : ∀ m m' : Fin n, m ≠ m' → ∀ c', c' * σ c' = -1 → isoV m m' c' ∈ W →
      Pi.single m (1 : K) ∈ W → Pi.single m' (1 : K) ∈ W := by
    intro m m' hmm c' hc' h1 h2
    have h := W.sub_mem h1 h2
    have e : isoV m m' c' - Pi.single m 1 = c' • Pi.single m' (1 : K) := by
      rw [isoV, add_sub_cancel_left, single_eq_smul m' c']
    have := W.smul_mem c'⁻¹ h
    rwa [e, smul_smul, inv_mul_cancel₀ (hc0 c' hc'), one_smul] at this
  obtain ⟨l, hlk, hlj⟩ := exists_third hn k j
  have hek : Pi.single k (1 : K) ∈ W := by
    refine key l k hlk c hc ?_ (hel l hlk hlj)
    refine inv_iso hσ hne hT hW hvW (isoV_self σ l k hlk c hc) ?_
    rw [form_isoV_left hσ, isoV_snd hlk, isoV_other hlj.symm hjk, map_zero, mul_zero,
      add_zero]
    simpa using hcne
  have hej : Pi.single j (1 : K) ∈ W := by
    refine key l j hlj c hc ?_ (hel l hlk hlj)
    refine inv_iso hσ hne hT hW hvW (isoV_self σ l j hlj c hc) ?_
    rw [form_isoV_left hσ, isoV_other hlk.symm hjk.symm, isoV_snd hlj, map_zero, hc]
    simp
  rw [eq_top_iff]
  intro x _
  rw [← Finset.univ_sum_single x]
  refine W.sum_mem fun m _ => ?_
  rw [single_eq_smul]
  refine W.smul_mem _ ?_
  by_cases hmk : m = k
  · rw [hmk]; exact hek
  by_cases hmj : m = j
  · rw [hmj]; exact hej
  exact hel m hmk hmj

/-- A matrix commuting with a subgroup containing all unitary transvections (`n ≥ 3`) is scalar. -/
theorem scalar_of_tv (hT : ContainsTv σ H) (hn : 3 ≤ n) (X : Matrix (Fin n) (Fin n) K)
    (hX : ∀ h ∈ H, X * (h : Matrix (Fin n) (Fin n) K) = (h : Matrix (Fin n) (Fin n) K) * X) :
    ∃ c : K, X = c • 1 := by
  obtain ⟨c₁, c₂, h₁, h₂, h12⟩ := suAux_two_norms σ hσ hne
  obtain ⟨a, ha0, ha⟩ := suAux_trace_zero σ hσ hne
  have hc0 : ∀ c : K, c * σ c = -1 → c ≠ 0 := by
    intro c hc h; rw [h] at hc; simp at hc
  -- isotropic vectors are eigenvectors
  have eig : ∀ i j : Fin n, i ≠ j → ∀ c, c * σ c = -1 →
      ∃ l : K, X *ᵥ isoV i j c = l • isoV i j c := by
    intro i j hij c hc
    obtain ⟨g, hg, hgm⟩ := hT (isoV i j c) a (isoV_self σ i j hij c hc) ha
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) K => M *ᵥ (Pi.single i (1 : K))) (hX g hg)
    simp only [← Matrix.mulVec_mulVec, hgm, tvMat_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul]
      at h
    have e1 : (Pi.single i (1 : K) : Fin n → K) ⬝ᵥ (fun m => σ (isoV i j c m)) = 1 := by
      simp [dotProduct_single, isoV_fst hij]
    rw [e1] at h
    have h' := add_left_cancel h
    refine ⟨(X *ᵥ Pi.single i (1 : K)) ⬝ᵥ (fun m => σ (isoV i j c m)), ?_⟩
    refine smul_right_injective _ ha0 ?_
    simpa [smul_smul] using h'
  have ent : ∀ i j : Fin n, i ≠ j → ∀ c, c * σ c = -1 → ∀ l : K,
      X *ᵥ isoV i j c = l • isoV i j c → ∀ k, X k i + c * X k j = l * isoV i j c k := by
    intro i j hij c hc l hl k
    have := congrFun hl k
    simpa [isoV, Matrix.mulVec_add, Matrix.mulVec_single] using this
  have off : ∀ k j : Fin n, k ≠ j → X k j = 0 := by
    intro k j hkj
    obtain ⟨i, hik, hij⟩ := exists_third hn k j
    obtain ⟨l₁, hl₁⟩ := eig i j hij c₁ h₁
    obtain ⟨l₂, hl₂⟩ := eig i j hij c₂ h₂
    have e1 := ent i j hij c₁ h₁ l₁ hl₁ k
    have e2 := ent i j hij c₂ h₂ l₂ hl₂ k
    rw [isoV_other hik.symm hkj] at e1 e2
    have : X k j * (c₁ - c₂) = 0 := by linear_combination e1 - e2
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 h12)
  have diag : ∀ i j : Fin n, i ≠ j → X i i = X j j := by
    intro i j hij
    obtain ⟨l, hl⟩ := eig i j hij c₁ h₁
    have e1 := ent i j hij c₁ h₁ l hl i
    have e2 := ent i j hij c₁ h₁ l hl j
    rw [isoV_fst hij, off i j hij] at e1
    rw [isoV_snd hij, off j i hij.symm] at e2
    have : (X j j - X i i) * c₁ = 0 := by linear_combination e2 - c₁ * e1
    have := (mul_eq_zero.1 this).resolve_right (hc0 c₁ h₁)
    linear_combination -this
  have i0 : Fin n := ⟨0, by omega⟩
  refine ⟨X i0 i0, ?_⟩
  ext k l
  by_cases hkl : k = l
  · subst hkl
    by_cases hk0 : k = i0
    · subst hk0; simp
    · simp [diag k i0 hk0]
  · simp [off k l hkl, Matrix.one_apply_ne hkl]

end Generic

end Forms

section Sim

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K] {σ : K →+* K}

/-- The inverse of a similitude of `B` is a similitude of `B`. -/
theorem sim_inv {B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K} {g : GL ι K} (hg : IsSimilitude B g) :
    IsSimilitude B g⁻¹ := by
  obtain ⟨c, hc, h⟩ := hg
  refine ⟨c⁻¹, inv_ne_zero hc, fun u v => ?_⟩
  have := h ((g⁻¹ : GL ι K) *ᵥ u) ((g⁻¹ : GL ι K) *ᵥ v)
  simp only [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    Matrix.one_mulVec] at this
  rw [this, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-- The isometries of `B` of determinant `1` are normalised by similitudes (one direction). -/
theorem conj_mem_isom_inf_ker {B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K} {g : GL ι K}
    (hg : IsSimilitude B g) {h : GL ι K}
    (hh : h ∈ isomGL B ⊓ (Matrix.GeneralLinearGroup.det : GL ι K →* Kˣ).ker) :
    g * h * g⁻¹ ∈ isomGL B ⊓ (Matrix.GeneralLinearGroup.det : GL ι K →* Kˣ).ker := by
  obtain ⟨c, hc, hgc⟩ := hg
  obtain ⟨h1, h2⟩ := hh
  refine ⟨fun u v => ?_, ?_⟩
  · have h3 := h1 ((g⁻¹ : GL ι K) *ᵥ u) ((g⁻¹ : GL ι K) *ᵥ v)
    have h4 := hgc ((g⁻¹ : GL ι K) *ᵥ u) ((g⁻¹ : GL ι K) *ᵥ v)
    simp only [Units.val_mul, ← Matrix.mulVec_mulVec]
    rw [hgc, h3]
    simp only [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.one_mulVec] at h4
    exact h4.symm
  · have h2' : (Matrix.GeneralLinearGroup.det : GL ι K →* Kˣ) h = 1 := h2
    show (Matrix.GeneralLinearGroup.det : GL ι K →* Kˣ) (g * h * g⁻¹) = 1
    rw [map_mul, map_mul, h2', map_inv]
    simp [mul_comm]

/-- A similitude of `B` normalises the subgroup of isometries of `B` with determinant `1`. -/
theorem mem_normalizer_isom_inf_ker {B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K} {g : GL ι K}
    (hg : IsSimilitude B g) :
    g ∈ Subgroup.normalizer
      ((isomGL B ⊓ (Matrix.GeneralLinearGroup.det : GL ι K →* Kˣ).ker : Subgroup (GL ι K)) :
        Set (GL ι K)) := by
  rw [Subgroup.mem_normalizer_iff]
  intro h
  refine ⟨conj_mem_isom_inf_ker hg, fun h' => ?_⟩
  have := conj_mem_isom_inf_ker (sim_inv hg) h'
  simpa [mul_assoc] using this

end Sim

end NikolovSegal.MS.Forms
