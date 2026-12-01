module

public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.AffineChartAlg
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.ProjectiveAt
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.InftyChartData

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Algebra of the SNC charts of the pencil at `H_∞` (Sawin–Shusterman, Lemma 2.4)
-/

@[expose] public noncomputable section

open Polynomial

namespace ChowlaDraft.Pencil

universe u

section CoordChange

variable {R : Type*} [CommRing R] {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The affine change of variables `X i ↦ d i + ∑ j, M i j X j` for inverse matrices `M, N`. -/
def affineSubstEquiv (M N : Matrix σ σ R) (hMN : M * N = 1) (hNM : N * M = 1) (d : σ → R) :
    MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun i => MvPolynomial.C (d i) +
      ∑ j, MvPolynomial.C (M i j) * MvPolynomial.X j)
    (MvPolynomial.aeval fun j => ∑ i, MvPolynomial.C (N j i) *
      (MvPolynomial.X i - MvPolynomial.C (d i)))
    (by
      refine MvPolynomial.algHom_ext fun j => ?_
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, map_sum, map_mul, map_sub,
        MvPolynomial.aeval_C, AlgHom.id_apply, MvPolynomial.algebraMap_eq, add_sub_cancel_left]
      simp only [Finset.mul_sum, ← mul_assoc, ← MvPolynomial.C_mul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, ← map_sum]
      have : ∀ l, ∑ i, N j i * M i l = (1 : Matrix σ σ R) j l := fun l => by
        rw [← hNM, Matrix.mul_apply]
      simp [this, Matrix.one_apply])
    (by
      refine MvPolynomial.algHom_ext fun i => ?_
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, map_sum, map_mul, map_add, map_sub,
        MvPolynomial.aeval_C, AlgHom.id_apply, MvPolynomial.algebraMap_eq]
      simp only [Finset.mul_sum, ← mul_assoc, ← MvPolynomial.C_mul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, ← map_sum]
      have : ∀ l, ∑ j, M i j * N j l = (1 : Matrix σ σ R) i l := fun l => by
        rw [← hMN, Matrix.mul_apply]
      simp [this, Matrix.one_apply, mul_sub, Finset.sum_sub_distrib])

/-- Extension of a linearly independent family to a basis indexed by `σ`, with `b (ι s) = v s`. -/
theorem exists_basis_extending {k : Type*} [Field k] {σ : Type*} [Fintype σ] [DecidableEq σ]
    {S : Type*} [Fintype S] (ι : S ↪ σ) (v : S → σ → k) (hv : LinearIndependent k v) :
    ∃ b : Module.Basis σ k (σ → k), ∀ s, b (ι s) = v s := by
  classical
  let B := Module.Basis.sumExtend hv
  haveI : Finite (S ⊕ Module.Basis.sumExtendIndex hv) := Module.Finite.finite_basis B
  haveI : Finite (Module.Basis.sumExtendIndex hv) := Finite.of_injective (Sum.inr : Module.Basis.sumExtendIndex hv → S ⊕ Module.Basis.sumExtendIndex hv) Sum.inr_injective
  haveI : Fintype (Module.Basis.sumExtendIndex hv) := Fintype.ofFinite _
  haveI : Fintype ↥(Set.range ι)ᶜ := Fintype.ofFinite _
  have hcard : Nat.card (S ⊕ Module.Basis.sumExtendIndex hv) = Nat.card σ := by
    haveI : Fintype (S ⊕ Module.Basis.sumExtendIndex hv) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, ← Module.finrank_eq_card_basis B,
      Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]
  have hE : Fintype.card (Module.Basis.sumExtendIndex hv) =
      Fintype.card (↥(Set.range ι)ᶜ) := by
    rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, Nat.card_sum] at *
    have h2 : Nat.card ↥(Set.range ι)ᶜ = Nat.card σ - Nat.card S := by
      rw [Nat.card_eq_fintype_card, Fintype.card_compl_set, Set.card_range_of_injective ι.injective]
      simp [Nat.card_eq_fintype_card]
    omega
  let e : S ⊕ Module.Basis.sumExtendIndex hv ≃ σ :=
    (Equiv.sumCongr (Equiv.ofInjective ι ι.injective) (Fintype.equivOfCardEq hE)).trans
      (Equiv.Set.sumCompl (Set.range ι))
  refine ⟨B.reindex e, fun s => ?_⟩
  have h1 : e (Sum.inl s) = ι s := rfl
  rw [show ι s = e (Sum.inl s) from h1.symm, Module.Basis.reindex_apply, e.symm_apply_apply]
  simp [B, Module.Basis.sumExtend, Module.Basis.reindex_apply]
  rfl

/-- **Coordinate change completing independent forms** (shared by the affine and the `H_∞` charts):
if the vectors `v s ∈ k^σ` (`s ∈ S`, `ι : S ↪ σ`) are linearly independent, then for any constants
`d s ∈ R` there is an `R`-automorphism `τ` of `R[X_σ]` with `τ (X_{ι s}) = d s + ∑_j v s j X_j`, and
`τ (X_i) ∉ Q` for all `i ∉ range ι` (`Q` a prime ideal); the remaining coordinates are shifted by `0` or
`1 ∈ k`. -/
theorem exists_affine_coord_change_general {k R : Type*} [Field k] [CommRing R] (κ : k →+* R)
    {σ : Type*} [Fintype σ] [DecidableEq σ] {S : Type*} [Fintype S] (ι : S ↪ σ) (v : S → σ → k)
    (hv : LinearIndependent k v) (d : S → R) (Q : Ideal (MvPolynomial σ R)) [Q.IsPrime] :
    ∃ τ : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R,
      (∀ s, τ (MvPolynomial.X (ι s)) =
        MvPolynomial.C (d s) + ∑ j, MvPolynomial.C (κ (v s j)) * MvPolynomial.X j) ∧
      ∀ i, i ∉ Set.range ι → τ (MvPolynomial.X i) ∉ Q := by
  classical
  obtain ⟨b, hb⟩ := exists_basis_extending ι v hv
  let e := Pi.basisFun k σ
  let Mk : Matrix σ σ k := Matrix.of fun i j => b i j
  let Nk : Matrix σ σ k := (b.toMatrix e).transpose
  have hMk : Mk = (e.toMatrix b).transpose := by
    ext i j
    simp [Mk, Matrix.transpose_apply, Module.Basis.toMatrix_apply, e]
  have hMN : Mk * Nk = 1 := by
    have h := congrArg Matrix.transpose (Module.Basis.toMatrix_mul_toMatrix_flip b e)
    rw [Matrix.transpose_mul, Matrix.transpose_one] at h
    rw [hMk]; exact h
  have hNM : Nk * Mk = 1 := by
    have h := congrArg Matrix.transpose (Module.Basis.toMatrix_mul_toMatrix_flip e b)
    rw [Matrix.transpose_mul, Matrix.transpose_one] at h
    rw [hMk]; exact h
  let lin : σ → MvPolynomial σ R := fun i => ∑ j, MvPolynomial.C (κ (b i j)) * MvPolynomial.X j
  have hshift : ∀ i, ∃ c : k, MvPolynomial.C (κ c) + lin i ∉ Q := by
    intro i
    by_contra hcon
    push Not at hcon
    have h0 := hcon 0
    have h1 := hcon 1
    simp only [map_zero, MvPolynomial.C_0, zero_add, map_one, MvPolynomial.C_1] at h0 h1
    have : (1 : MvPolynomial σ R) ∈ Q := by simpa using Q.sub_mem h1 h0
    exact Ideal.IsPrime.ne_top inferInstance ((Ideal.eq_top_iff_one Q).2 this)
  choose c hc using hshift
  let dd : σ → R := Function.extend ι d (fun i => κ (c i))
  have hdd1 : ∀ s, dd (ι s) = d s := fun s => ι.injective.extend_apply d _ s
  have hdd2 : ∀ i, i ∉ Set.range ι → dd i = κ (c i) := fun i hi =>
    Function.extend_apply' _ _ _ (by simpa using hi)
  refine ⟨affineSubstEquiv (Mk.map κ) (Nk.map κ) ?_ ?_ dd, ?_, ?_⟩
  · rw [← Matrix.map_mul, hMN]; simp
  · rw [← Matrix.map_mul, hNM]; simp
  · intro s
    simp [affineSubstEquiv, hdd1, Mk, hb]
  · intro i hi
    simp only [affineSubstEquiv, AlgEquiv.ofAlgHom_apply, MvPolynomial.aeval_X, Matrix.map_apply,
      hdd2 i hi]
    exact hc i

end CoordChange

section HomForms

variable {k : Type u} [Field k] (f : k[X]) (t : ℕ)

/-- Coefficients of the homogenised linear form `ℓ_α^h = x₀ (c₁ f(α) + c₂ α^t) + ∑_l x_{l+1} α^l`. -/
def pencilLinCoef (α : k) : Fin (t + 1) → BaseRing k :=
  Fin.cons (MvPolynomial.X 0 * MvPolynomial.C (f.eval α) + MvPolynomial.X 1 * MvPolynomial.C (α ^ t))
    (fun l : Fin t => MvPolynomial.C (α ^ (l : ℕ)))

/-- The homogenised linear form `ℓ_α^h` in `B[x₀, …, x_t]`. -/
def pencilLinHom (α : k) : MvPolynomial (Fin (t + 1)) (BaseRing k) :=
  ∑ j, MvPolynomial.X j * MvPolynomial.C (pencilLinCoef f t α j)

lemma pencilLinHom_isHomogeneous (α : k) : (pencilLinHom f t α).IsHomogeneous 1 := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
  simpa using (MvPolynomial.isHomogeneous_X _ j).mul (MvPolynomial.isHomogeneous_C _ _)

lemma dehom_pencilLinHom (α : k) : dehom (BaseRing k) t (pencilLinHom f t α) = pencilLin f t α := by
  simp [pencilLinHom, pencilLin, dehom, dehomCoord, Fin.sum_univ_succ, pencilLinCoef, mul_comm]

lemma isHomogeneous_multiset_prod_pencilLinHom (s : Multiset k) :
    ((s.map (pencilLinHom f t)).prod).IsHomogeneous (Multiset.card s) := by
  induction s using Multiset.induction_on with
  | empty => simpa using MvPolynomial.isHomogeneous_one _ _
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    have := (pencilLinHom_isHomogeneous f t a).mul ih
    rwa [Nat.add_comm 1 s.card] at this

local instance instGradedAlgebraGr (R : Type*) [CommRing R] (t : ℕ) :
    GradedAlgebra (gr R t) := MvPolynomial.gradedAlgebra

/-- A homogeneous polynomial of degree `n` over a domain is determined by its dehomogenisation. -/
theorem eq_of_dehom_eq {R : Type*} [CommRing R] [IsDomain R] (t : ℕ)
    {F G : MvPolynomial (Fin (t + 1)) R} {n : ℕ} (hF : F.IsHomogeneous n) (hG : G.IsHomogeneous n)
    (h : dehom R t F = dehom R t G) : F = G := by
  have hF' : F ∈ gr R t n := (MvPolynomial.mem_homogeneousSubmodule _ _).2 hF
  have hG' : G ∈ gr R t n := (MvPolynomial.mem_homogeneousSubmodule _ _).2 hG
  have h1 := chartEquiv_mk R t n F hF'
  have h2 := chartEquiv_mk R t n G hG'
  have h3 : (chartEquiv R t) (HomogeneousLocalization.Away.mk (gr R t) (X_zero_mem_gr R t) n F
      (by simpa using hF')) = chartEquiv R t (HomogeneousLocalization.Away.mk (gr R t)
      (X_zero_mem_gr R t) n G (by simpa using hG')) := by rw [h1, h2, h]
  have h4 := (chartEquiv R t).injective h3
  have h5 := congrArg HomogeneousLocalization.val h4
  simp only [HomogeneousLocalization.Away.val_mk] at h5
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at h5
  obtain ⟨c, hc⟩ := h5
  obtain ⟨m, hm⟩ := c.2
  have hX0 : (MvPolynomial.X 0 : MvPolynomial (Fin (t + 1)) R) ^ m * MvPolynomial.X 0 ^ n ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (MvPolynomial.X_ne_zero _)) (pow_ne_zero _ (MvPolynomial.X_ne_zero _))
  simp only [← hm] at hc
  refine mul_left_cancel₀ hX0 ?_
  linear_combination hc

/-- **Factorisation of the homogenised norm form**: `N^h = ∏_{α ∈ roots g} ℓ_α^h`. -/
theorem pencilNormHom_eq_prod [DecidableEq k] [IsAlgClosed k] {g : k[X]} (hg : g.Monic) :
    pencilNormHom k f g t = (g.roots.map (pencilLinHom f t)).prod := by
  have hcard : Multiset.card g.roots = g.natDegree := IsAlgClosed.card_roots_eq_natDegree
  refine eq_of_dehom_eq t (n := g.natDegree) (pencilNormHom_isHomogeneous k f g t) ?_ ?_
  · have := isHomogeneous_multiset_prod_pencilLinHom f t g.roots
    rwa [hcard] at this
  · rw [dehom_eq_aeval, pencilNormHom_dehomogenize, pencilNorm_eq_prod hg, map_multiset_prod,
      Multiset.map_map]
    congr 1
    refine congrArg (fun F => Multiset.map F g.roots) ?_
    funext α
    exact (dehom_pencilLinHom f t α).symm

end HomForms

section ChartForms

variable {k : Type u} [Field k] (f : k[X]) (t : ℕ) (i' : Fin t)

/-- The coordinates `y_j`, `j ≠ i'+1`, of the chart `D₊(x_{i'+1})`. -/
abbrev InftyIdx := {j : Fin (t + 1) // j ≠ i'.succ}

/-- The coordinate `y₀ = x₀ / x_{i'+1}` (the equation of `H_∞` in the chart). -/
def inftyIdx0 : InftyIdx t i' := ⟨0, (Fin.succ_ne_zero i').symm⟩

/-- The `k`-vector of the linear part (in `y_j`, `j ≠ 0`) of `ℓ_α^h` in the chart `x_{i'+1} = 1`. -/
def inftyVec (α : k) (j : InftyIdx t i') : k := if (j : Fin (t + 1)) = 0 then 0 else α ^ ((j : ℕ) - 1)

/-- `ℓ_α^h` in the chart `x_{i'+1} = 1`: constant `α^{i'}`, `y₀`-coefficient `c₁ f(α) + c₂ α^t`, and the
linear part `inftyVec`. -/
theorem dehomAt_pencilLinHom (α : k) :
    dehomAt (BaseRing k) t i'.succ (pencilLinHom f t α) =
      MvPolynomial.C (algebraMap k (BaseRing k) (α ^ (i' : ℕ))) +
        MvPolynomial.C (MvPolynomial.X 0 * MvPolynomial.C (f.eval α) +
          MvPolynomial.X 1 * MvPolynomial.C (α ^ t)) * MvPolynomial.X (inftyIdx0 t i') +
      ∑ j : InftyIdx t i', MvPolynomial.C (algebraMap k (BaseRing k) (inftyVec t i' α j)) *
        MvPolynomial.X j := by
  classical
  unfold pencilLinHom
  rw [map_sum, Fintype.sum_eq_add_sum_subtype_ne _ i'.succ]
  have hC : ∀ r : BaseRing k, dehomAt (BaseRing k) t i'.succ (MvPolynomial.C r) = MvPolynomial.C r :=
    fun r => by simp [dehomAt]
  simp only [map_mul, dehomAt_X_self, dehomAt_X_ne, hC, one_mul]
  have hpt : ∀ j : InftyIdx t i', (MvPolynomial.X j : MvPolynomial (InftyIdx t i') (BaseRing k)) *
        MvPolynomial.C (pencilLinCoef f t α j) =
      (if j = inftyIdx0 t i' then MvPolynomial.C (pencilLinCoef f t α 0) * MvPolynomial.X j else 0) +
        MvPolynomial.C (algebraMap k (BaseRing k) (inftyVec t i' α j)) * MvPolynomial.X j := by
    rintro ⟨j, hj⟩
    by_cases h0 : j = 0
    · subst h0
      simp [inftyIdx0, inftyVec, mul_comm]
    · obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 h0
      have : (⟨l.succ, hj⟩ : InftyIdx t i') ≠ inftyIdx0 t i' := by
        simp [inftyIdx0, Subtype.ext_iff]
      simp [this, inftyVec, pencilLinCoef, mul_comm]
  simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have : pencilLinCoef f t α i'.succ = MvPolynomial.C (α ^ (i' : ℕ)) := by simp [pencilLinCoef]
  rw [this]
  simp only [pencilLinCoef, Fin.cons_zero]
  have h3 : (MvPolynomial.C (α ^ (i' : ℕ)) : BaseRing k) = algebraMap k (BaseRing k) (α ^ (i' : ℕ)) := rfl
  rw [h3]
  ring

end ChartForms

section Vandermonde

variable {k : Type*} [Field k] [DecidableEq k]

/-- Power sums vanishing: if `|S| ≤ t` and `∑_{α∈S} c_α α^l = 0` for all `l < t` then `c = 0`. -/
theorem eq_zero_of_sum_pow_eq_zero (S : Finset k) (t : ℕ) (hS : S.card ≤ t) (c : S → k)
    (h : ∀ l : ℕ, l < t → ∑ α : S, c α * (α : k) ^ l = 0) : c = 0 := by
  funext α₀
  obtain ⟨h₁, hh₁⟩ := evalLM_surjective S t hS (Pi.single α₀ 1)
  have key : ∑ α : S, c α * (h₁ : k[X]).eval (α : k) = 0 := by
    have hmem := (mem_degreeLT.1 h₁.2)
    have hnat : (h₁ : k[X]).natDegree < t ∨ (h₁ : k[X]) = 0 := by
      by_cases h0 : (h₁ : k[X]) = 0
      · exact Or.inr h0
      · left
        rw [degree_eq_natDegree h0] at hmem
        exact_mod_cast hmem
    have : ∀ α : S, (h₁ : k[X]).eval (α : k) = ∑ l ∈ Finset.range t, (h₁ : k[X]).coeff l * (α : k) ^ l := by
      intro α
      rcases hnat with hn | h0
      · rw [eval_eq_sum_range' hn]
      · simp [h0]
    simp only [this, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l hl => ?_
    have := h l (Finset.mem_range.1 hl)
    calc ∑ α : S, c α * ((h₁ : k[X]).coeff l * (α : k) ^ l)
        = (h₁ : k[X]).coeff l * ∑ α : S, c α * (α : k) ^ l := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun α _ => by ring
      _ = 0 := by rw [this, mul_zero]
  have hc : ∀ α : S, (h₁ : k[X]).eval (α : k) = (Pi.single α₀ 1 : S → k) α := fun α => by
    have := congrFun hh₁ α
    simpa using this
  simp only [hc] at key
  simpa [Pi.single_apply] using key

end Vandermonde

section PrimeLemmas

variable {k : Type u} [Field k] (f : k[X]) (t : ℕ) (i' : Fin t)

/-- The scalar embedding `k → B[y_j : j ≠ i'+1]`. -/
abbrev inftyκ : k →+* ChartPoly k t i'.succ :=
  MvPolynomial.C.comp (algebraMap k (BaseRing k))

/-- **At most `t - 1` boundary components through a point of `H_∞`** (no goodness needed): if `y₀ ∈ P`,
at most `t - 1` distinct `α` have `ℓ_α ∈ P`.  Indeed modulo `P` the forms `ℓ_α` become the values at `α`
of the nonzero polynomial `T^{i'} + ∑_{j≠0} y_j T^{j-1}` of degree `< t`. -/
theorem card_lt_of_pencilLinHom_mem (P : Ideal (ChartPoly k t i'.succ)) [P.IsPrime]
    (hy0 : (MvPolynomial.X (inftyIdx0 t i') : ChartPoly k t i'.succ) ∈ P) (S : Finset k)
    (hS : ∀ α ∈ S, dehomAt (BaseRing k) t i'.succ (pencilLinHom f t α) ∈ P) : S.card < t := by
  classical
  let mk := Ideal.Quotient.mk P
  let κ : k →+* ChartPoly k t i'.succ ⧸ P := mk.comp (inftyκ t i')
  have hκ : Function.Injective κ := κ.injective
  let H : (ChartPoly k t i'.succ ⧸ P)[X] := Polynomial.X ^ (i' : ℕ) +
    ∑ j : InftyIdx t i', if (j : Fin (t + 1)) = 0 then 0 else
      Polynomial.C (mk (MvPolynomial.X j)) * Polynomial.X ^ ((j : ℕ) - 1)
  have hev : ∀ α ∈ S, H.eval (κ α) = 0 := by
    intro α hα
    have h1 := hS α hα
    rw [dehomAt_pencilLinHom] at h1
    have h2 := (Ideal.Quotient.eq_zero_iff_mem (I := P)).2 h1
    simp only [map_add, map_mul, map_sum, Ideal.Quotient.eq_zero_iff_mem.2 hy0, mul_zero, add_zero] at h2
    simp only [H, eval_add, eval_pow, eval_X, eval_finset_sum]
    rw [← h2]
    congr 1
    · simp only [κ, map_pow]; rfl
    · refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h0 : (j : Fin (t + 1)) = 0
      · simp [h0, inftyVec]
      · rw [if_neg h0, eval_mul, eval_C, eval_pow, eval_X, mul_comm]
        simp only [inftyVec, if_neg h0, map_pow]
        rfl
  have ht : 0 < t := Fin.pos i'
  have hdeg : H.natDegree < t := by
    have hi : (i' : ℕ) < t := i'.2
    have hd : H.natDegree ≤ t - 1 := by
      refine natDegree_add_le_of_degree_le (by rw [natDegree_X_pow]; omega) ?_
      refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
      split_ifs
      · simp
      · refine (natDegree_C_mul_X_pow_le _ _).trans ?_
        have := j.1.2
        omega
    omega
  have hH0 : H ≠ 0 := by
    intro h0
    have h1 : H.coeff (i' : ℕ) = 1 := by
      simp only [H, coeff_add, coeff_X_pow, if_true, finset_sum_coeff]
      rw [Finset.sum_eq_zero, add_zero]
      intro j _
      split_ifs with h0
      · simp
      · rw [coeff_C_mul, coeff_X_pow, if_neg, mul_zero]
        intro hj
        apply j.2
        apply Fin.ext
        have := j.1.2
        simp only [Fin.val_succ]
        have h0' : (j : ℕ) ≠ 0 := fun h => h0 (Fin.ext h)
        omega
    rw [h0, coeff_zero] at h1
    exact zero_ne_one h1
  have := Polynomial.card_le_degree_of_subset_roots (R := ChartPoly k t i'.succ ⧸ P) (p := H)
    (Z := S.image κ) (by
      intro x hx
      obtain ⟨α, hα, rfl⟩ := Finset.mem_image.1 hx
      exact (mem_roots hH0).2 (hev α hα))
  rw [Finset.card_image_of_injective _ hκ] at this
  omega

/-- Constant term bookkeeping: if `y₀ ∈ P` and all `ℓ_α ∈ P` (`α ∈ S`), a `k`-combination of the
`ℓ_α` whose linear part vanishes has vanishing constant term `∑ c_α α^{i'}`. -/
theorem sum_pow_eq_zero_of_mem (P : Ideal (ChartPoly k t i'.succ)) [P.IsPrime]
    (hy0 : (MvPolynomial.X (inftyIdx0 t i') : ChartPoly k t i'.succ) ∈ P) (S : Finset k)
    (hS : ∀ α ∈ S, dehomAt (BaseRing k) t i'.succ (pencilLinHom f t α) ∈ P) (c : k → k)
    (hlin : ∀ j : InftyIdx t i', ∑ α ∈ S, c α * inftyVec t i' α j = 0) :
    ∑ α ∈ S, c α * α ^ (i' : ℕ) = 0 := by
  classical
  set a : k → BaseRing k := fun α => MvPolynomial.X 0 * MvPolynomial.C (f.eval α) +
    MvPolynomial.X 1 * MvPolynomial.C (α ^ t) with ha
  have hmem : ∑ α ∈ S, inftyκ t i' (c α) * dehomAt (BaseRing k) t i'.succ (pencilLinHom f t α) ∈ P :=
    Ideal.sum_mem _ fun α hα => Ideal.mul_mem_left _ _ (hS α hα)
  have hid : ∑ α ∈ S, inftyκ t i' (c α) * dehomAt (BaseRing k) t i'.succ (pencilLinHom f t α) =
      MvPolynomial.C (algebraMap k (BaseRing k) (∑ α ∈ S, c α * α ^ (i' : ℕ))) +
      (∑ α ∈ S, inftyκ t i' (c α) * MvPolynomial.C (a α)) * MvPolynomial.X (inftyIdx0 t i') +
      ∑ j : InftyIdx t i', MvPolynomial.C (algebraMap k (BaseRing k)
        (∑ α ∈ S, c α * inftyVec t i' α j)) * MvPolynomial.X j := by
    simp only [dehomAt_pencilLinHom, mul_add, Finset.sum_add_distrib, Finset.mul_sum, map_sum,
      Finset.sum_mul, map_mul, MvPolynomial.C_mul]
    rw [Finset.sum_comm (s := S) (t := (Finset.univ : Finset (InftyIdx t i')))]
    simp only [inftyκ, RingHom.comp_apply, ← ha]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun α _ => ?_
      ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun α _ => ?_
      ring
  have hz : MvPolynomial.C (algebraMap k (BaseRing k) (∑ α ∈ S, c α * α ^ (i' : ℕ))) ∈ P := by
    have h3 : (∑ α ∈ S, inftyκ t i' (c α) * MvPolynomial.C (a α)) * MvPolynomial.X (inftyIdx0 t i') ∈ P :=
      Ideal.mul_mem_left _ _ hy0
    rw [hid] at hmem
    simp only [hlin, map_zero, MvPolynomial.C_0, zero_mul, Finset.sum_const_zero, add_zero] at hmem
    exact (Ideal.add_mem_iff_left P h3).1 hmem
  by_contra hne
  have hu : IsUnit (MvPolynomial.C (algebraMap k (BaseRing k) (∑ α ∈ S, c α * α ^ (i' : ℕ))) :
      ChartPoly k t i'.succ) := by
    refine IsUnit.map (inftyκ t i') (isUnit_iff_ne_zero.2 hne)
  exact Ideal.IsPrime.ne_top inferInstance ((Ideal.eq_top_iff_one P).2 (by
    simpa using Ideal.mul_mem_left P hu.unit⁻¹.val hz))

variable [DecidableEq k] in
/-- The vectors `e_{y₀}` and `inftyVec α` (`α ∈ S`, the boundary components through the point) are
linearly independent over `k`. -/
theorem linearIndependent_inftyFamily (P : Ideal (ChartPoly k t i'.succ)) [P.IsPrime]
    (hy0 : (MvPolynomial.X (inftyIdx0 t i') : ChartPoly k t i'.succ) ∈ P) (S : Finset k)
    (hS : ∀ α ∈ S, dehomAt (BaseRing k) t i'.succ (pencilLinHom f t α) ∈ P) :
    LinearIndependent k (fun s : Option S => match s with
      | none => (Pi.single (inftyIdx0 t i') 1 : InftyIdx t i' → k)
      | some α => inftyVec t i' (α : k)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hcard := card_lt_of_pencilLinHom_mem f t i' P hy0 S hS
  rw [Fintype.sum_option] at hc
  simp only [smul_eq_mul] at hc
  -- the `y₀`-component
  have hnone : c none = 0 := by
    have := congrFun hc (inftyIdx0 t i')
    simpa [inftyIdx0, inftyVec] using this
  have hlin : ∀ j : InftyIdx t i', ∑ α : S, c (some α) * inftyVec t i' (α : k) j = 0 := by
    intro j
    have := congrFun hc j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.zero_apply, hnone,
      zero_mul, zero_add] at this
    exact this
  -- extend `c` to a function on `k`
  let c' : k → k := fun α => if h : α ∈ S then c (some ⟨α, h⟩) else 0
  have hc' : ∀ α : S, c' α = c (some α) := fun α => by simp [c', α.2]
  have hsum : ∀ F : k → k, ∑ α : S, c (some α) * F α = ∑ α ∈ S, c' α * F α := by
    intro F
    rw [← Finset.sum_coe_sort S]
    exact Finset.sum_congr rfl fun α _ => by rw [hc']
  have hlin' : ∀ j : InftyIdx t i', ∑ α ∈ S, c' α * inftyVec t i' α j = 0 := fun j => by
    rw [← hsum]; exact hlin j
  have hconst := sum_pow_eq_zero_of_mem f t i' P hy0 S hS c' hlin'
  have hpow : ∀ l : ℕ, l < t → ∑ α : S, c (some α) * (α : k) ^ l = 0 := by
    intro l hl
    rw [hsum (fun α => α ^ l)]
    by_cases hli : l = (i' : ℕ)
    · rw [hli]; exact hconst
    · have hne : (⟨(⟨l, hl⟩ : Fin t).succ, by
          intro h; apply hli; have := congrArg Fin.val h; simpa using this⟩ : InftyIdx t i') ≠
          inftyIdx0 t i' := by
        simp [inftyIdx0, Subtype.ext_iff]
      have := hlin' ⟨(⟨l, hl⟩ : Fin t).succ, by
          intro h; apply hli; have := congrArg Fin.val h; simpa using this⟩
      simpa [inftyVec] using this
  have h0 := eq_zero_of_sum_pow_eq_zero S t (by omega) (fun α => c (some α)) hpow
  intro s
  rcases s with _ | α
  · exact hnone
  · exact congrFun h0 α

end PrimeLemmas

section Shear

variable {R : Type*} [CommRing R] {σ : Type*} [DecidableEq σ]

/-- The shear `X j ↦ X j + a j * X j₀` (with `a j₀ = 0`). -/
def shearEquiv (j₀ : σ) (a : σ → R) (ha : a j₀ = 0) : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun j => MvPolynomial.X j + MvPolynomial.C (a j) * MvPolynomial.X j₀)
    (MvPolynomial.aeval fun j => MvPolynomial.X j - MvPolynomial.C (a j) * MvPolynomial.X j₀)
    (by
      refine MvPolynomial.algHom_ext fun j => ?_
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, map_add, map_sub, map_mul,
        MvPolynomial.aeval_C, AlgHom.id_apply, MvPolynomial.algebraMap_eq]
      simp only [ha, map_zero, zero_mul, add_zero, sub_zero]; ring)
    (by
      refine MvPolynomial.algHom_ext fun j => ?_
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, map_add, map_sub, map_mul,
        MvPolynomial.aeval_C, AlgHom.id_apply, MvPolynomial.algebraMap_eq]
      simp only [ha, map_zero, zero_mul, add_zero, sub_zero]; ring)

theorem shearEquiv_X (j₀ : σ) (a : σ → R) (ha : a j₀ = 0) (j : σ) :
    shearEquiv j₀ a ha (MvPolynomial.X j) = MvPolynomial.X j + MvPolynomial.C (a j) * MvPolynomial.X j₀ := by
  simp [shearEquiv]

end Shear

section InftyData

variable {k : Type u} [Field k] [DecidableEq k] {f g : k[X]} {t : ℕ}

/-- **Algebraic data of an SNC chart (internal version of `InftyChartAlgData`, coordinates indexed by `InftyIdx`) at a point `P` of `H_∞ ⊂ D₊(x_{i'+1}) = Spec B[y_j : j ≠ i'+1]`**
(`y₀ ∈ P`) over the good open `V`: with `R = B_b` (`D(b) ⊆ V`, `b ∉ P ∩ B`) and `τ : R[z] ≃ₐ[R] R[y]` a
change of variables fixing `y₀` (so `y₀` is one of the coordinates), the dehomogenised norm form is
`N_i = u₀ · ∏_{j∈K} τ(z_j)^{m_j}` (`m_j ≥ 1` on `K`, `y₀ ∉ K`) with `u₀ · ∏_{j ∉ K ∪ {y₀}} τ(z_j)` not
vanishing at (a prime `Q` over) `P`.  Inverting that element gives the étale chart `A`; there
`D(y₀ N_i) = D(τ(z_{y₀}) ∏_K τ(z_j))` and `N = N_i · y₀^{-d}`. -/
structure InftyChartAlgDataIdx (V : (pencilBase k).Opens) (i' : Fin t)
    (P : PrimeSpectrum (ChartPoly k t i'.succ)) where
  b : BaseRing k
  hbP : b ∉ P.asIdeal.comap (algebraMap (BaseRing k) (ChartPoly k t i'.succ))
  hbV : ∀ p : PrimeSpectrum (BaseRing k), b ∉ p.asIdeal → p ∈ V
  τ : MvPolynomial (InftyIdx t i') (Localization.Away b) ≃ₐ[Localization.Away b]
    MvPolynomial (InftyIdx t i') (Localization.Away b)
  hτ0 : τ (MvPolynomial.X (inftyIdx0 t i')) = MvPolynomial.X (inftyIdx0 t i')
  K : Finset (InftyIdx t i')
  hK0 : inftyIdx0 t i' ∉ K
  m : InftyIdx t i' → ℕ
  hm : ∀ j ∈ K, 1 ≤ m j
  u₀ : MvPolynomial (InftyIdx t i') (Localization.Away b)
  hN : MvPolynomial.map (algebraMap (BaseRing k) (Localization.Away b))
      (dehomAt (BaseRing k) t i'.succ (pencilNormHom k f g t)) =
    u₀ * τ (∏ j ∈ K, MvPolynomial.X j ^ m j)
  Q : PrimeSpectrum (MvPolynomial (InftyIdx t i') (Localization.Away b))
  hQ : Q.asIdeal.comap (MvPolynomial.map (algebraMap (BaseRing k) (Localization.Away b))) = P.asIdeal
  hQa : u₀ * τ (∏ j ∈ (insert (inftyIdx0 t i') K)ᶜ, MvPolynomial.X j) ∉ Q.asIdeal

/-- Internal version of `exists_inftyChartAlgData`, with coordinates indexed by `InftyIdx`. -/
theorem exists_inftyChartAlgDataIdx [IsAlgClosed k] (hg : g.Monic) (V : (pencilBase k).Opens)
    (i' : Fin t) (P : PrimeSpectrum (ChartPoly k t i'.succ))
    (hy0 : (MvPolynomial.X (inftyIdx0 t i') : ChartPoly k t i'.succ) ∈ P.asIdeal)
    (hP : PrimeSpectrum.comap (algebraMap (BaseRing k) (ChartPoly k t i'.succ)) P ∈ V) :
    Nonempty (InftyChartAlgDataIdx (f := f) (g := g) V i' P) := by
  classical
  obtain ⟨_, ⟨b, rfl⟩, hpb, hbV⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    hP V.isOpen
  have hbP : b ∉ P.asIdeal.comap (algebraMap (BaseRing k) (ChartPoly k t i'.succ)) := hpb
  have hCb : (MvPolynomial.C b : ChartPoly k t i'.succ) ∉ P.asIdeal := hbP
  obtain ⟨Q, hQ⟩ := exists_prime_over_map b P hCb
  haveI := P.isPrime
  haveI := Q.isPrime
  set R := Localization.Away b with hR
  set S : Finset k := g.roots.toFinset.filter
    (fun α => dehomAt (BaseRing k) t i'.succ (pencilLinHom f t α) ∈ P.asIdeal) with hS
  have hSP : ∀ α ∈ S, dehomAt (BaseRing k) t i'.succ (pencilLinHom f t α) ∈ P.asIdeal := fun α hα =>
    (Finset.mem_filter.1 hα).2
  have hindep := linearIndependent_inftyFamily f t i' P.asIdeal hy0 S hSP
  -- the embedding
  have hcard := card_lt_of_pencilLinHom_mem f t i' P.asIdeal hy0 S hSP
  have hσ : Fintype.card (InftyIdx t i') = t := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; simp
  obtain ⟨ι₁⟩ : Nonempty (S ↪ {j : InftyIdx t i' // j ≠ inftyIdx0 t i'}) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hσ]
    simp only [Fintype.card_coe]
    omega
  let ι₂ : S ↪ InftyIdx t i' := ι₁.trans (Function.Embedding.subtype _)
  have hj0 : inftyIdx0 t i' ∉ Set.range ι₂ := by
    rintro ⟨α, hα⟩
    exact (ι₁ α).2 hα
  let ι : Option S ↪ InftyIdx t i' := Function.Embedding.optionElim ι₂ (inftyIdx0 t i') hj0
  have hι_none : ι none = inftyIdx0 t i' := rfl
  have hι_some : ∀ α, ι (some α) = ι₂ α := fun _ => rfl
  let v : Option S → InftyIdx t i' → k := fun s => match s with
    | none => (Pi.single (inftyIdx0 t i') 1 : InftyIdx t i' → k)
    | some α => inftyVec t i' (α : k)
  have hindep' : LinearIndependent k v := hindep
  let κ : k →+* R := (algebraMap (BaseRing k) R).comp (algebraMap k (BaseRing k))
  let aB : k → BaseRing k := fun α => MvPolynomial.X 0 * MvPolynomial.C (f.eval α) +
    MvPolynomial.X 1 * MvPolynomial.C (α ^ t)
  let d : Option S → R := fun s => match s with
    | none => 0
    | some α => κ ((α : k) ^ (i' : ℕ))
  obtain ⟨τk, hτk1, hτk2⟩ := exists_affine_coord_change_general κ ι v hindep' d Q.asIdeal
  let aS : InftyIdx t i' → R := Function.extend ι (fun s => match s with
    | none => 0
    | some α => algebraMap (BaseRing k) R (aB α)) 0
  have haS_ι : ∀ s, aS (ι s) = match s with
      | none => 0
      | some α => algebraMap (BaseRing k) R (aB α) := fun s => ι.injective.extend_apply _ _ s
  have haS_nr : ∀ j, j ∉ Set.range ι → aS j = 0 := fun j hj =>
    Function.extend_apply' _ _ _ (by simpa using hj)
  have haS0 : aS (inftyIdx0 t i') = 0 := haS_ι none
  let τ : MvPolynomial (InftyIdx t i') R ≃ₐ[R] MvPolynomial (InftyIdx t i') R :=
    (shearEquiv (inftyIdx0 t i') aS haS0).trans τk
  have hτk0 : τk (MvPolynomial.X (inftyIdx0 t i')) = MvPolynomial.X (inftyIdx0 t i') := by
    have := hτk1 none
    rw [hι_none] at this
    rw [this]
    simp [v, d, Pi.single_apply]
  have hτX : ∀ j, τ (MvPolynomial.X j) =
      τk (MvPolynomial.X j) + MvPolynomial.C (aS j) * MvPolynomial.X (inftyIdx0 t i') := by
    intro j
    simp only [τ, AlgEquiv.trans_apply, shearEquiv_X, map_add, map_mul, hτk0]
    have : τk (MvPolynomial.C (aS j)) = MvPolynomial.C (aS j) := by
      rw [← MvPolynomial.algebraMap_eq]; exact τk.commutes _
    rw [this]
  have hτnr : ∀ j, j ∉ Set.range ι → τ (MvPolynomial.X j) ∉ Q.asIdeal := by
    intro j hj
    rw [hτX, haS_nr j hj]
    simpa using hτk2 j hj
  set ℓ' : k → MvPolynomial (InftyIdx t i') R := fun α =>
    MvPolynomial.map (algebraMap (BaseRing k) R) (dehomAt (BaseRing k) t i'.succ (pencilLinHom f t α))
    with hℓ'def
  have hℓ' : ∀ α : S, ℓ' α = τ (MvPolynomial.X (ι₂ α)) := by
    intro α
    rw [hτX]
    have h1 := hτk1 (some α)
    rw [hι_some] at h1
    rw [h1]
    have h2 := haS_ι (some α)
    rw [hι_some] at h2
    rw [h2]
    simp only [hℓ'def, dehomAt_pencilLinHom, map_add, map_mul, map_sum, MvPolynomial.map_C,
      MvPolynomial.map_X, d, v, aB, κ, RingHom.comp_apply]
    ring
  set K : Finset (InftyIdx t i') := Finset.univ.map ι₂ with hK
  set m : InftyIdx t i' → ℕ := fun j => ∑ α : S, if ι₂ α = j then g.roots.count (α : k) else 0 with hm
  have hmι : ∀ α : S, m (ι₂ α) = g.roots.count (α : k) := by
    intro α
    simp [m, ι₂.injective.eq_iff]
  set u₀ : MvPolynomial (InftyIdx t i') R := ((g.roots.filter (fun α => α ∉ S)).map ℓ').prod with hu₀
  have hSroots : ∀ α : S, (α : k) ∈ g.roots := fun α => by
    have := α.2
    simp only [hS, Finset.mem_filter, Multiset.mem_toFinset] at this
    exact this.1
  have hℓQ : ∀ β : k, ℓ' β ∈ Q.asIdeal ↔ dehomAt (BaseRing k) t i'.succ (pencilLinHom f t β) ∈ P.asIdeal := by
    intro β
    have := congrArg PrimeSpectrum.asIdeal hQ
    rw [← this]; exact Iff.rfl
  refine ⟨⟨b, hbP, fun p hp => hbV hp, τ, ?_, K, ?_, m, ?_, u₀, ?_, Q, ?_, ?_⟩⟩
  · simp only [τ, AlgEquiv.trans_apply, shearEquiv_X, haS0, map_zero, zero_mul, add_zero, hτk0]
  · intro hmem
    exact hj0 (by simpa [K] using hmem)
  · intro j hj
    obtain ⟨α, -, rfl⟩ := Finset.mem_map.1 hj
    rw [hmι]
    exact Multiset.count_pos.2 (hSroots α)
  · rw [pencilNormHom_eq_prod f t hg, map_multiset_prod, map_multiset_prod, Multiset.map_map,
      Multiset.map_map]
    have hsplit : (g.roots.map (((MvPolynomial.map (algebraMap (BaseRing k) R)) ∘
        (dehomAt (BaseRing k) t i'.succ)) ∘ pencilLinHom f t)).prod =
        u₀ * ((g.roots.filter (fun α => α ∈ S)).map ℓ').prod := by
      rw [hu₀, mul_comm, ← Multiset.prod_add, ← Multiset.map_add, Multiset.filter_add_not]
      rfl
    rw [hsplit]
    congr 1
    have hfin : (g.roots.filter (fun α => α ∈ S)).toFinset = S := by
      ext α
      simp only [Multiset.toFinset_filter, Finset.mem_filter, Multiset.mem_toFinset, hS]
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨h.1, h⟩
    rw [Finset.prod_multiset_map_count, hfin]
    have hcount : ∀ α ∈ S, (g.roots.filter (fun α => α ∈ S)).count α = g.roots.count α :=
      fun α hα => Multiset.count_filter_of_pos hα
    rw [Finset.prod_congr rfl (fun α hα => by rw [hcount α hα]), ← Finset.prod_coe_sort S]
    rw [hK, Finset.prod_map, map_prod]
    refine Finset.prod_congr rfl fun α _ => ?_
    rw [hmι, map_pow, hℓ']
  · exact congrArg PrimeSpectrum.asIdeal hQ
  · rw [Ideal.IsPrime.mul_mem_iff_mem_or_mem inferInstance, not_or]
    constructor
    · rw [hu₀, Ideal.IsPrime.multiset_prod_mem_iff_exists_mem inferInstance]
      rintro ⟨a, ha, haQ⟩
      obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 ha
      rw [Multiset.mem_filter] at hβ
      exact hβ.2 (Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2 hβ.1, (hℓQ β).1 haQ⟩)
    · rw [map_prod, Ideal.IsPrime.prod_mem_iff]
      rintro ⟨j, hj, hjQ⟩
      refine hτnr j ?_ hjQ
      rintro ⟨s, rfl⟩
      rcases s with _ | α
      · exact (Finset.mem_compl.1 hj) (Finset.mem_insert_self _ _)
      · exact (Finset.mem_compl.1 hj) (Finset.mem_insert_of_mem (Finset.mem_map.2
          ⟨α, Finset.mem_univ _, rfl⟩))

/-- **Algebraic SNC chart at `H_∞`**: the datum `InftyChartAlgData` of `InftyChartData.lean` at a prime
`P` of the chart `D₊(x_i) = Spec B[y_j : j ≠ i]` (`i ≠ 0`) containing `y₀`, lying over the good open `V`.
(Goodness of `V` is not needed beyond `π P ∈ V`: at `H_∞` the forms `ℓ_α` reduce to the values at `α` of
a nonzero polynomial of degree `< t`.) -/
theorem exists_inftyChartAlgData [IsAlgClosed k] (hg : g.Monic) (V : (pencilBase k).Opens)
    (i : Fin (t + 1)) (hi : i ≠ 0) (P : PrimeSpectrum (ChartPoly k t i))
    (hy0 : chartY0 i hi (BaseRing k) ∈ P.asIdeal)
    (hP : PrimeSpectrum.comap (algebraMap (BaseRing k) (ChartPoly k t i)) P ∈ V) :
    Nonempty (InftyChartAlgData (f := f) (g := g) V i hi P) := by
  classical
  obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.2 hi
  obtain ⟨D⟩ := exists_inftyChartAlgDataIdx (f := f) (g := g) hg V i' P hy0 hP
  have hσ : Fintype.card (InftyIdx t i') = t := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; simp
  let e : Fin t ≃ InftyIdx t i' := Fintype.equivOfCardEq (by simp [hσ])
  refine ⟨⟨D.b, D.hbP, D.hbV, (MvPolynomial.renameEquiv _ e).trans D.τ, e.symm (inftyIdx0 t i'), ?_,
    D.K.map e.symm.toEmbedding, D.m ∘ e, ?_, ?_, D.u₀, ?_, D.Q, D.hQ, ?_⟩⟩
  · simp only [AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
      Equiv.apply_symm_apply]
    exact D.hτ0
  · intro l hl
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hl
    simpa using D.hm j hj
  · intro hmem
    obtain ⟨j, hj, hjeq⟩ := Finset.mem_map.1 hmem
    have : j = inftyIdx0 t i' := by simpa using hjeq
    exact D.hK0 (this ▸ hj)
  · rw [D.hN]
    congr 1
    simp only [AlgEquiv.trans_apply, Finset.prod_map, map_prod, map_pow, MvPolynomial.renameEquiv_apply,
      MvPolynomial.rename_X, Function.comp_apply, Equiv.coe_toEmbedding, Equiv.apply_symm_apply]
  · have : ((Finset.univ \ D.K.map e.symm.toEmbedding).erase (e.symm (inftyIdx0 t i'))).map e.toEmbedding =
        (insert (inftyIdx0 t i') D.K)ᶜ := by
      ext j
      simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Equiv.coe_toEmbedding, Finset.mem_compl, Finset.mem_insert, not_or]
      constructor
      · rintro ⟨l, ⟨hl1, hl2⟩, rfl⟩
        refine ⟨fun h => hl1 (e.injective (by simpa using h)), fun h => hl2 ⟨e l, h, by simp⟩⟩
      · rintro ⟨h1, h2⟩
        refine ⟨e.symm j, ⟨fun h => h1 (by simpa using congrArg e h), fun ⟨x, hx, hxe⟩ => h2 ?_⟩, by simp⟩
        have : x = j := by simpa using hxe
        exact this ▸ hx
    have h2 := D.hQa
    rw [← this, Finset.prod_map] at h2
    simpa only [AlgEquiv.trans_apply, map_prod, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
      Equiv.coe_toEmbedding] using h2

end InftyData

end ChowlaDraft.Pencil
