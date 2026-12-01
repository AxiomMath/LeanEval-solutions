module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.ES.PZ.Elliptic
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.ES.PZ.PropCBase
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.ES.PZ.PropCSplit
public import Mathlib.NumberTheory.Modular

set_option maxSynthPendingDepth 3

/-!
# (C) for `T̃_n`

By construction (eq. (12)) `T̃ = -E + H + (commutator terms)`.  Summing the folded coefficients
over a `±`-conjugacy class `𝒞` of `M₀`:
* the commutator terms `X - SXS`, `Y - U²YU`, `Z - U²ZU` contribute `0` (class is
  conjugation invariant, supports finite);
* `E` is supported on elliptic matrices and contributes `2 / |Γ_{M₀}|` on an elliptic class
  (fundamental domain `F`, `χ` = fraction of angle);
* `H` is supported on upper triangular matrices `[[a,b],[0,d]]`, `0 ≤ b ≤ d - a`, and contributes
  `2` on a split hyperbolic class, `1/3` on a scalar class, `0` on the others.
The factor `2` is the pair `{M, -M}`, since `classSumHat f = ∑_{N ∈ 𝒞} (f N + f (-N))`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open UpperHalfPlane

open Classical in
/-- the coefficient sum in `PropC` is half of the folded class sum. -/
theorem propC_sum_eq (n : ℕ) (hn : 1 ≤ n) (M₀ : Mat2) (hM₀ : M₀.det = n) :
    ∑ M ∈ (pzElem n hn).coeff.support with PMConj M₀ M, (pzElem n hn).coeff M
      = (1 / 2) * classSumHat pzFun M₀ := by
  have hcoeff : ∀ N, PMConj M₀ N → (pzElem n hn).coeff N = pzFun N := by
    intro N hN
    rw [coeff_pzElem, if_pos ((pmConj_det hN).trans hM₀)]
  set t := (pzElem n hn).coeff.support.filter (fun M => PMConj M₀ M) with ht
  have hsum1 : ∑ M ∈ t, (pzElem n hn).coeff M = ∑ M ∈ t, pzFun M :=
    Finset.sum_congr rfl (fun M hM => hcoeff M (Finset.mem_filter.mp hM).2)
  have hinter : {N : Mat2 | PMConj M₀ N} ∩ Function.support pzFun
      = ↑t ∩ Function.support pzFun := by
    ext N
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Function.mem_support, Finset.mem_coe,
      ht, Finset.mem_filter, Finsupp.mem_support_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨by rwa [hcoeff N h1], h1⟩, h2⟩
    · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h1, h2⟩
  have hA : ∑ᶠ N ∈ {N : Mat2 | PMConj M₀ N}, pzFun N = ∑ M ∈ t, pzFun M :=
    finsum_mem_eq_sum_of_inter_support_eq _ hinter
  have hfin : ({N : Mat2 | PMConj M₀ N} ∩ Function.support pzFun).Finite := by
    rw [hinter]; exact t.finite_toSet.inter_of_left _
  have hfin' := supp_fin_neg pzFun n (fun M hM h => pzFun_bound hn hM h) _ (class_det hM₀)
  unfold classSumHat pzHat
  rw [fm_add hfin hfin', finsum_class_neg, hA, hsum1]
  ring

def slOf (γ : Mat2) (hγ : γ.det = 1) : SL2Z := ⟨γ, hγ⟩

theorem classSumHat_shift_aux (M₀ : Mat2) (g : Mat2 → ℚ) (P Q γ : Mat2) (hγ : γ.det = 1)
    (hPQ : ∀ N, P * N * Q = γ.adjugate * N * γ ∨ P * N * Q = -(γ.adjugate * N * γ)) :
    ∀ N, pzHat g (P * N * Q) = pzHat g (cj (slOf γ hγ) N) := by
  intro N
  have hadj : γ.adjugate = ((slOf γ hγ)⁻¹).1 :=
    (Matrix.SpecialLinearGroup.coe_inv (slOf γ hγ)).symm
  rcases hPQ N with h | h
  · rw [h, hadj]; rfl
  · rw [h, pzHat_neg, hadj]; rfl

/-- the class sum of a finitely supported function is invariant under a conjugation shift. -/
theorem classSumHat_shift (n : ℕ) (M₀ : Mat2) (hM₀ : M₀.det = n) (g : Mat2 → ℚ)
    (hg : ∀ M : Mat2, M.det = n → g M ≠ 0 → ∀ i j, |M i j| ≤ n)
    (P Q γ : Mat2) (hγ : γ.det = 1)
    (hPQ : ∀ N, P * N * Q = γ.adjugate * N * γ ∨ P * N * Q = -(γ.adjugate * N * γ)) :
    ∑ᶠ N ∈ {N : Mat2 | PMConj M₀ N}, pzHat g (P * N * Q)
      = ∑ᶠ N ∈ {N : Mat2 | PMConj M₀ N}, pzHat g N := by
  have h := classSumHat_shift_aux M₀ g P Q γ hγ hPQ
  refine (finsum_mem_congr rfl (fun N _ => h N)).trans ?_
  refine finsum_mem_eq_of_bijOn (fun N => cj (slOf γ hγ) N) ⟨?_, ?_, ?_⟩ (fun _ _ => rfl)
  · intro N hN; exact pmConj_conj hN _
  · intro a _ b _ hab
    have := congrArg (cj (slOf γ hγ)⁻¹) hab
    rwa [cj_cj_inv, cj_cj_inv] at this
  · intro N hN
    exact ⟨cj (slOf γ hγ)⁻¹ N, pmConj_conj hN _, cj_inv_cj _ _⟩

theorem classSumHat_shift_fin (n : ℕ) (M₀ : Mat2) (hM₀ : M₀.det = n) (g : Mat2 → ℚ)
    (hg : ∀ M : Mat2, M.det = n → g M ≠ 0 → ∀ i j, |M i j| ≤ n)
    (P Q γ : Mat2) (hγ : γ.det = 1)
    (hPQ : ∀ N, P * N * Q = γ.adjugate * N * γ ∨ P * N * Q = -(γ.adjugate * N * γ)) :
    ({N : Mat2 | PMConj M₀ N} ∩ Function.support (fun N => pzHat g (P * N * Q))).Finite := by
  have h := classSumHat_shift_aux M₀ g P Q γ hγ hPQ
  set e := fun N => cj (slOf γ hγ) N with he
  have hinj : Function.Injective e := fun a b hab => by
    have := congrArg (cj (slOf γ hγ)⁻¹) hab
    simp only [he] at this
    rwa [cj_cj_inv, cj_cj_inv] at this
  refine Set.Finite.of_finite_image ?_ hinj.injOn
  refine (supp_fin_hat g n hg _ (class_det hM₀)).subset ?_
  rintro _ ⟨N, ⟨hN, hne⟩, rfl⟩
  refine ⟨pmConj_conj hN _, ?_⟩
  simp only [Function.mem_support] at hne ⊢
  rwa [h N] at hne

theorem matSinv_shift (N : Mat2) : matSinv * N * matSinv = (matSinv).adjugate * N * matSinv ∨
    matSinv * N * matSinv = -((matSinv).adjugate * N * matSinv) := by
  right
  rw [Matrix.eta_fin_two N]
  simp [matSinv, matS, Matrix.adjugate_fin_two, Matrix.mul_fin_two]

theorem matUinv_shift (N : Mat2) :
    matUinv * matUinv * N * matUinv = (matUinv).adjugate * N * matUinv ∨
      matUinv * matUinv * N * matUinv = -((matUinv).adjugate * N * matUinv) := by
  right
  rw [Matrix.eta_fin_two N]
  simp [matUinv, matU, Matrix.adjugate_fin_two, Matrix.mul_fin_two]
  refine ⟨⟨by ring, by ring⟩, by ring⟩

/-- (12) + shift invariance: `T̃` has the same class sums as `-E + H`. -/
theorem classSumHat_pzFun (n : ℕ) (hn : 1 ≤ n) (M₀ : Mat2) (hM₀ : M₀.det = n) :
    classSumHat pzFun M₀ = -classSumHat pzE M₀ + classSumHat pzH M₀ := by
  set C : Set Mat2 := {N : Mat2 | PMConj M₀ N} with hC
  have hCd := class_det hM₀
  have hE := supp_fin_hat pzE n (fun M hM h => pzE_bound hn hM h) C hCd
  have hH := supp_fin_hat pzH n (fun M hM h => pzH_bound hn hM h) C hCd
  have hX := supp_fin_hat pzX n (fun M hM h => pzX_bound hn hM h) C hCd
  have hY := supp_fin_hat pzY n (fun M hM h => pzY_bound hn hM h) C hCd
  have hZ := supp_fin_hat pzZ n (fun M hM h => pzZ_bound hn hM h) C hCd
  have detS : matSinv.det = 1 := by decide
  have detU : matUinv.det = 1 := by decide
  have hPS := matSinv_shift
  have hPU := matUinv_shift
  have hX' := classSumHat_shift_fin n M₀ hM₀ pzX (fun M hM h => pzX_bound hn hM h) _ _ _ detS hPS
  have hY' := classSumHat_shift_fin n M₀ hM₀ pzY (fun M hM h => pzY_bound hn hM h) _ _ _ detU hPU
  have hZ' := classSumHat_shift_fin n M₀ hM₀ pzZ (fun M hM h => pzZ_bound hn hM h) _ _ _ detU hPU
  have sX := classSumHat_shift n M₀ hM₀ pzX (fun M hM h => pzX_bound hn hM h) _ _ _ detS hPS
  have sY := classSumHat_shift n M₀ hM₀ pzY (fun M hM h => pzY_bound hn hM h) _ _ _ detU hPU
  have sZ := classSumHat_shift n M₀ hM₀ pzZ (fun M hM h => pzZ_bound hn hM h) _ _ _ detU hPU
  have hnE : (C ∩ Function.support (fun N => -pzHat pzE N)).Finite :=
    hE.subset (fun N ⟨h1, h2⟩ => ⟨h1, by simpa using h2⟩)
  have f1 := FS_add hnE hH
  have f2 := FS_add f1 (FS_sub hX hX')
  have f3 := FS_add f2 (FS_sub hY hY')
  unfold classSumHat
  rw [finsum_mem_congr rfl (fun N _ => pzFun_twelve N)]
  rw [fm_add (FS_add f2 (FS_sub hY hY')) (FS_sub hZ hZ'), fm_add f2 (FS_sub hY hY'),
    fm_add f1 (FS_sub hX hX'), fm_add hnE hH, fm_sub hX hX', fm_sub hY hY', fm_sub hZ hZ', sX, sY, sZ,
    fm_neg]
  ring

/-! ### Vanishing -/

theorem isElliptic_of_pmConj {M N : Mat2} (h : PMConj M N) : IsElliptic N ↔ IsElliptic M := by
  unfold IsElliptic; rw [pmConj_trace_sq h, pmConj_det h]

theorem pmConj_disc {M N : Mat2} (h : PMConj M N) :
    N.trace ^ 2 - 4 * N.det = M.trace ^ 2 - 4 * M.det := by
  rw [pmConj_trace_sq h, pmConj_det h]

theorem classSumHat_E_of_not_elliptic (M₀ : Mat2) (h : ¬ IsElliptic M₀) :
    classSumHat pzE M₀ = 0 := by
  refine finsum_mem_eq_zero_of_forall_eq_zero (fun N hN => ?_)
  have hN' : PMConj M₀ (-N) := pmConj_neg.mpr hN
  have h1 : pzE N = 0 := by
    by_contra hne
    exact h ((isElliptic_of_pmConj hN).mp (pzE_ne_zero hne).1)
  have h2 : pzE (-N) = 0 := by
    by_contra hne
    exact h ((isElliptic_of_pmConj hN').mp (pzE_ne_zero hne).1)
  simp [pzHat, h1, h2]

theorem pzH_not_elliptic {N : Mat2} (h : pzH N ≠ 0) : ¬ IsElliptic N := by
  obtain ⟨h1, h2, h3, h4⟩ := pzH_ne_zero h
  unfold IsElliptic
  rw [Matrix.trace_fin_two, Matrix.det_fin_two, h1]
  nlinarith [sq_nonneg (N 0 0 - N 1 1)]

theorem classSumHat_H_of_elliptic (M₀ : Mat2) (h : IsElliptic M₀) :
    classSumHat pzH M₀ = 0 := by
  refine finsum_mem_eq_zero_of_forall_eq_zero (fun N hN => ?_)
  have hN' : PMConj M₀ (-N) := pmConj_neg.mpr hN
  have h1 : pzH N = 0 := by
    by_contra hne
    exact pzH_not_elliptic hne ((isElliptic_of_pmConj hN).mpr h)
  have h2 : pzH (-N) = 0 := by
    by_contra hne
    exact pzH_not_elliptic hne ((isElliptic_of_pmConj hN').mpr h)
  simp [pzHat, h1, h2]

/-- non-split hyperbolic or parabolic non-scalar. -/
theorem classSumHat_H_of_other (M₀ : Mat2)
    (h1 : ¬ IsElliptic M₀) (h2 : ¬ (M₀ 0 1 = 0 ∧ M₀ 1 0 = 0 ∧ M₀ 0 0 = M₀ 1 1))
    (h3 : ¬ (0 < M₀.trace ^ 2 - 4 * M₀.det ∧ IsSquare (M₀.trace ^ 2 - 4 * M₀.det))) :
    classSumHat pzH M₀ = 0 := by
  have key : ∀ N, PMConj M₀ N → pzH N = 0 := by
    intro N hN
    by_contra hne
    obtain ⟨e1, e2, e3, e4⟩ := pzH_ne_zero hne
    have hD := pmConj_disc hN
    rw [Matrix.trace_fin_two, Matrix.det_fin_two, e1] at hD
    by_cases had : N 0 0 = N 1 1
    · have hb : N 0 1 = 0 := by omega
      have hsc : N 0 1 = 0 ∧ N 1 0 = 0 ∧ N 0 0 = N 1 1 := ⟨hb, e1, had⟩
      apply h2
      rcases pmConj_scalar hsc (pmConj_symm hN) with h | h <;> rw [h] <;> simp [hsc.1, hsc.2.1, hsc.2.2]
    · apply h3
      refine ⟨?_, ⟨N 0 0 - N 1 1, ?_⟩⟩
      · rw [← hD]; have : N 0 0 - N 1 1 ≠ 0 := sub_ne_zero.mpr had
        nlinarith [sq_pos_of_ne_zero this]
      · rw [← hD]; ring
  refine finsum_mem_eq_zero_of_forall_eq_zero (fun N hN => ?_)
  simp [pzHat, key N hN, key (-N) (pmConj_neg.mpr hN)]

/-! ### Hyperbolic and scalar classes -/

theorem pzHat_pzH_scalar (a : ℤ) (ha : a ≠ 0) : pzHat pzH !![a, 0; 0, a] = 1 / 6 := by
  rcases lt_or_gt_of_ne ha with h | h
  · have h1 : pzH !![a, 0; 0, a] = 0 := by
      by_contra hne
      have := (pzH_ne_zero hne).2.1
      simp at this; omega
    have h2 : (-(!![a, 0; 0, a] : Mat2)) = !![-a, 0; 0, -a] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [pzHat, h1, h2, pzH_scalar (-a) (by omega)]; simp
  · have h2 : pzH (-(!![a, 0; 0, a] : Mat2)) = 0 := by
      by_contra hne
      have := (pzH_ne_zero hne).2.1
      simp at this; omega
    rw [pzHat, h2, pzH_scalar a h]; simp

/-- scalar class `{M₀, -M₀}` (`det M₀ ≥ 1`). -/
theorem classSumHat_H_scalar (M₀ : Mat2) (hdet : 0 < M₀.det)
    (h : M₀ 0 1 = 0 ∧ M₀ 1 0 = 0 ∧ M₀ 0 0 = M₀ 1 1) : classSumHat pzH M₀ = 1 / 3 := by
  obtain ⟨h1, h2, h3⟩ := h
  have hM : M₀ = !![M₀ 0 0, 0; 0, M₀ 0 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [h1, h2, h3]
  have ha : M₀ 0 0 ≠ 0 := by
    intro h0
    rw [Matrix.det_fin_two, h1, h2, h3] at hdet
    rw [h3] at h0; simp [h0] at hdet
  have hne : M₀ ≠ -M₀ := by
    intro he
    apply ha
    have := congrFun (congrFun he 0) 0
    simp at this; omega
  have hC : {N : Mat2 | PMConj M₀ N} = {M₀, -M₀} := by
    ext N
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hN; exact pmConj_scalar ⟨h1, h2, h3⟩ hN
    · rintro (rfl | rfl)
      · exact pmConj_refl _
      · exact pmConj_neg.mpr (pmConj_refl _)
  unfold classSumHat
  rw [hC, finsum_mem_pair hne, pzHat_neg]
  have : pzHat pzH M₀ = 1 / 6 := by rw [hM]; exact pzHat_pzH_scalar _ ha
  rw [this]; norm_num

theorem split_main (M₀ M₁ : Mat2) (l m : ℤ) (hl : 0 < l) (hlm : l < m) (hdet1 : M₁.det = l * m)
    (htr1 : M₁.trace = l + m) (hdet0 : 0 < M₀.det) (hC : ∀ N, PMConj M₀ N ↔ PMConj M₁ N) :
    classSumHat pzH M₀ = 2 := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, M₀.det = n := ⟨M₀.det.toNat, (Int.toNat_of_nonneg hdet0.le).symm⟩
  have hn1 : 1 ≤ n := by omega
  have hCd := class_det hn
  have hf1 := supp_fin pzH n (fun M hM h => pzH_bound hn1 hM h) _ hCd
  have hf2 := supp_fin_neg pzH n (fun M hM h => pzH_bound hn1 hM h) _ hCd
  have hset : {N : Mat2 | PMConj M₀ N} = {N : Mat2 | PMConj M₁ N} := Set.ext hC
  unfold classSumHat pzHat
  rw [fm_add hf1 hf2, finsum_class_neg, ← two_mul, hset, hyp_core l m hl hlm M₁ hdet1 htr1]
  norm_num

/-- **Split hyperbolic classes.**  `D = t² - 4 det` a positive square, eigenvalues `λ ≠ μ ∈ ℤ`.
Up to sign `λ, μ > 0`; the class contains the upper triangular `[[λ,b],[0,μ]]` with `b` in one
residue class mod `μ - λ` (triangularise with `γ ∈ SL₂(ℤ)` having the primitive eigenvector as first
column; two such differ by `±Tᵏ`), and `H` selects `λ < μ`, `0 ≤ b ≤ μ - λ` with weight `1/2` at
the two ends. So the class sum is `1` (`2` after folding). -/
theorem classSumHat_H_split (M₀ : Mat2) (hdet : 0 < M₀.det)
    (hD : 0 < M₀.trace ^ 2 - 4 * M₀.det) (hsq : IsSquare (M₀.trace ^ 2 - 4 * M₀.det)) :
    classSumHat pzH M₀ = 2 := by
  obtain ⟨z0, hz0⟩ := hsq
  set z := |z0| with hzdef
  have hz : M₀.trace ^ 2 - 4 * M₀.det = z * z := by rw [hz0, hzdef, abs_mul_abs_self]
  have hzpos : 0 < z := by
    have : 0 ≤ z := abs_nonneg _
    rcases this.lt_or_eq with h | h
    · exact h
    · rw [← h] at hz; omega
  set t := M₀.trace with ht
  set δ := M₀.det with hδ
  have hab : (t - z) * (t + z) = 4 * δ := by linear_combination hz
  have heven : Even (t - z) := by
    by_contra hodd
    rw [Int.not_even_iff_odd] at hodd
    have h2 : Odd (t + z) := by
      have : t + z = (t - z) + 2 * z := by ring
      rw [this]; exact hodd.add_even (even_two_mul _)
    have h3 := hodd.mul h2
    rw [hab] at h3
    exact (Int.not_even_iff_odd.2 h3) ⟨2 * δ, by ring⟩
  obtain ⟨k, hk⟩ := heven
  have htk : t = k + (k + z) := by omega
  have hkk : k * (k + z) = δ := by
    have : (t - z) * (t + z) = 4 * (k * (k + z)) := by rw [htk]; ring
    linarith
  have ht0 : t ≠ 0 := by
    intro h0; rw [h0] at hz; nlinarith
  rcases lt_or_gt_of_ne ht0 with htn | htp
  · -- negative trace: use `-M₀`, eigenvalues `-(k+z) < -k`
    have hm0 : k + z < 0 := by
      by_contra hc; push Not at hc
      have : 0 < k := by
        by_contra hk0; push Not at hk0; nlinarith
      omega
    refine split_main M₀ (-M₀) (-(k + z)) (-k) (by omega) (by omega) ?_ ?_ hdet
      (fun N => pmConj_neg_left.symm)
    · rw [Matrix.det_neg]; simp [Matrix.det_fin_two] at *; nlinarith
    · rw [Matrix.trace_neg]; omega
  · have hl : 0 < k := by
      by_contra hk0; push Not at hk0
      have : 0 < k + z := by omega
      nlinarith
    refine split_main M₀ M₀ k (k + z) hl (by omega) hkk.symm (by omega) hdet
      (fun N => Iff.rfl)

/-! ### Assembly -/

theorem pzElem_propC (n : ℕ) (hn : 1 ≤ n) : PropC n (pzElem n hn) := by
  intro M₀ hM₀
  have hdet : 0 < M₀.det := by rw [hM₀]; exact_mod_cast hn
  rw [propC_sum_eq n hn M₀ hM₀, classSumHat_pzFun n hn M₀ hM₀]
  unfold pzWeight
  simp only
  by_cases hs : M₀ 0 1 = 0 ∧ M₀ 1 0 = 0 ∧ M₀ 0 0 = M₀ 1 1
  · rw [if_pos hs]
    have hne : ¬ IsElliptic M₀ := by
      unfold IsElliptic
      rw [Matrix.trace_fin_two, Matrix.det_fin_two, hs.1, hs.2.1, ← hs.2.2]
      nlinarith
    rw [classSumHat_E_of_not_elliptic M₀ hne, classSumHat_H_scalar M₀ hdet hs]
    norm_num
  · rw [if_neg hs]
    by_cases hell : IsElliptic M₀
    · have hD : M₀.trace ^ 2 - 4 * M₀.det < 0 := by unfold IsElliptic at hell; omega
      rw [if_pos hD, classSumHat_E_elliptic M₀ hell, classSumHat_H_of_elliptic M₀ hell]
      ring
    · have hD : ¬ M₀.trace ^ 2 - 4 * M₀.det < 0 := by unfold IsElliptic at hell; omega
      rw [if_neg hD, classSumHat_E_of_not_elliptic M₀ hell]
      by_cases hsp : 0 < M₀.trace ^ 2 - 4 * M₀.det ∧ IsSquare (M₀.trace ^ 2 - 4 * M₀.det)
      · rw [if_pos hsp, classSumHat_H_split M₀ hdet hsp.1 hsp.2]; norm_num
      · rw [if_neg hsp, classSumHat_H_of_other M₀ hell hs hsp]; norm_num

end RamanujanPetersson
