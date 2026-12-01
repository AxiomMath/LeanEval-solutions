module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HeckeTau
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HeckeAdjoint.Unfold

set_option maxSynthPendingDepth 3

/-!
# EQ-T3, step (D): the right `SL₂(ℤ)`-action on the coset set of `𝒯_p`

`Coset.point c = M_c • ·` with `M_c ∈ {diag(p²,1), (1 β;0 p²), (p κ;0 p)}`.  Right multiplication by `SL₂(ℤ)`
permutes the left cosets `Γ M_c`: `M_c g = g' M_{c·g}`.  Facts used by the assembly:

* the action is well defined (the `M_c` are pairwise inequivalent mod `Γ` on the left) — `exists_cosetAct`;
* `twist 0` (the scalar `pI`, weight `0`) is a fixed point, all other cosets form the single orbit of `dil`;
* `Stab(dil) = Γ₀(p²)`; `Stab(shift 0) = diag(p²,1) Stab(dil) diag(p²,1)⁻¹` (elementary divisors; this is the
  only place where the "adjugate double coset" `Γ adj(M) Γ = Γ M Γ` enters: `adj(dil) = shift 0`, so the adjoint of
  `Γ\Γ dil Γ`-sums is the `shift 0`-orbit sum).
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS.Equiv
open UpperHalfPlane MeasureTheory HyperbolicQuotient
open scoped MatrixGroups

section IntMatrices

variable (p N : ℕ)

/-- The integer matrix `M_c` of the coset `c`. -/
def Coset.mat : Coset p → Matrix (Fin 2) (Fin 2) ℤ
  | .dil => !![(p : ℤ) ^ 2, 0; 0, 1]
  | .shift b => !![1, (4 * (N : ℤ)) ^ 2 * (b.val : ℤ); 0, (p : ℤ) ^ 2]
  | .twist k => !![(p : ℤ), (4 * (N : ℤ)) ^ 2 * (k.val : ℤ); 0, (p : ℤ)]

lemma Coset.det_mat (c : Coset p) : (Coset.mat p N c).det = (p : ℤ) ^ 2 := by
  cases c <;> simp [Coset.mat, Matrix.det_fin_two] <;> ring

variable {p N}

/-- `(4N)²` is invertible modulo `q` when `q` is coprime to `2N`. -/
lemma isUnit_fourN_sq (q : ℕ) (hq : q.Coprime (2 * N)) : IsUnit (((4 * N : ℕ) ^ 2 : ℕ) : ZMod q) := by
  rw [ZMod.isUnit_iff_coprime]
  have h2 : q.Coprime (4 * N) := by
    have : 4 * N = 2 * (2 * N) := by ring
    rw [this]
    exact Nat.Coprime.mul_right (Nat.Coprime.coprime_dvd_right (dvd_mul_right 2 N) hq) hq
  exact (Nat.Coprime.pow_left 2 h2.symm)

lemma exists_val_fourN_sq (q : ℕ) [NeZero q] (hq : q.Coprime (2 * N)) (y : ℤ) :
    ∃ b : ZMod q, (q : ℤ) ∣ y - (4 * (N : ℤ)) ^ 2 * (b.val : ℤ) := by
  obtain ⟨u, hu⟩ := isUnit_fourN_sq q hq
  refine ⟨(↑u⁻¹ : ZMod q) * (y : ZMod q), ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val]
  have : ((4 * (N : ZMod q)) ^ 2) = (u : ZMod q) := by rw [hu]; push_cast; rfl
  rw [this]
  have h3 : (u : ZMod q) * ↑u⁻¹ = 1 := u.mul_inv
  rw [← mul_assoc, h3]; ring

lemma eq_of_dvd_fourN_sq (q : ℕ) [NeZero q] (hq : q.Coprime (2 * N)) (b b' : ZMod q)
    (hd : (q : ℤ) ∣ (4 * (N : ℤ)) ^ 2 * ((b.val : ℤ) - (b'.val : ℤ))) : b = b' := by
  obtain ⟨u, hu⟩ := isUnit_fourN_sq q hq
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hd
  push_cast at hd
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hd
  have hu' : IsUnit ((4 * (N : ZMod q)) ^ 2) := by
    have : ((4 * (N : ZMod q)) ^ 2) = (((4 * N : ℕ) ^ 2 : ℕ) : ZMod q) := by push_cast; rfl
    rw [this, ← hu]; exact u.isUnit
  exact sub_eq_zero.mp (hu'.mul_right_eq_zero.mp hd)

end IntMatrices

section Uniqueness

variable {p N : ℕ} [Fact p.Prime]

lemma Coset.mat_one_zero (c : Coset p) : Coset.mat p N c 1 0 = 0 := by cases c <;> simp [Coset.mat]

lemma Coset.mat_zero_zero_pos [NeZero N] (c : Coset p) : 0 < Coset.mat p N c 0 0 := by
  have := (Fact.out : p.Prime).pos
  cases c <;> simp [Coset.mat] <;> positivity

lemma Coset.mat_one_one_pos (c : Coset p) : 0 < Coset.mat p N c 1 1 := by
  have := (Fact.out : p.Prime).pos
  cases c <;> simp [Coset.mat] <;> positivity

/-- If `g'' M_{c'} = M_c` then the entries agree up to translation by a multiple of the lower right entry. -/
lemma Coset.mat_rel_entries [NeZero N] {c c' : Coset p} {g'' : SL(2, ℤ)}
    (e : g''.1 * Coset.mat p N c' = Coset.mat p N c) :
    ∃ m : ℤ, Coset.mat p N c 0 0 = Coset.mat p N c' 0 0 ∧ Coset.mat p N c 1 1 = Coset.mat p N c' 1 1 ∧
      Coset.mat p N c 0 1 = Coset.mat p N c' 0 1 + m * Coset.mat p N c' 1 1 := by
  have e00 := congrFun (congrFun e 0) 0
  have e01 := congrFun (congrFun e 0) 1
  have e10 := congrFun (congrFun e 1) 0
  have e11 := congrFun (congrFun e 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Coset.mat_one_zero, mul_zero, add_zero] at e00 e01 e10 e11
  have hd := g''.2
  rw [Matrix.det_fin_two] at hd
  have hx := Coset.mat_zero_zero_pos (N := N) c'
  have hx2 := Coset.mat_zero_zero_pos (N := N) c
  have hγ : g''.1 1 0 = 0 := by
    have : g''.1 1 0 * Coset.mat p N c' 0 0 = 0 := by rw [e10]
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · omega
  rw [hγ] at hd
  have hαδ : g''.1 0 0 * g''.1 1 1 = 1 := by linarith
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hαδ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨g''.1 0 1, ?_, ?_, ?_⟩
    · rw [← e00, h1]; ring
    · rw [← e11, hγ, h2]; ring
    · rw [← e01, h1]; ring
  · rw [h1] at e00
    nlinarith

variable (h : p.Coprime (2 * N))
include h

/-- **(D0, matrix form)** `g'' M_{c'} = M_c` forces `c = c'`. -/
lemma Coset.eq_of_mat_mul [NeZero N] {c c' : Coset p} {g'' : SL(2, ℤ)}
    (e : g''.1 * Coset.mat p N c' = Coset.mat p N c) : c = c' := by
  obtain ⟨m, hx, hz, hy⟩ := Coset.mat_rel_entries e
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hc1 : (p ^ 2).Coprime (2 * N) := Nat.Coprime.pow_left 2 h
  rcases c with _ | b | k <;> rcases c' with _ | b' | k' <;> simp only [Coset.mat] at hx hz hy <;>
    simp at hx hz hy
  all_goals first
    | rfl
    | (exfalso; nlinarith)
    | skip
  · congr 1
    apply eq_of_dvd_fourN_sq (p ^ 2) hc1
    refine ⟨m, ?_⟩
    push_cast
    simp only [ZMod.natCast_val]
    linarith
  · congr 1
    apply eq_of_dvd_fourN_sq p h
    refine ⟨m, ?_⟩
    simp only [ZMod.natCast_val]
    linarith

end Uniqueness

section Hermite

/-- The unipotent `(1 m; 0 1)` in `SL₂(ℤ)`. -/
def Coset.tm (m : ℤ) : SL(2, ℤ) := ⟨!![1, m; 0, 1], by simp [Matrix.det_fin_two]⟩

@[simp] lemma Coset.tm_val (m : ℤ) : (Coset.tm m).1 = !![1, m; 0, 1] := rfl

/-- Hermite normal form for left multiplication by `SL₂(ℤ)`. -/
lemma exists_hnf (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : M.det ≠ 0) :
    ∃ (U : SL(2, ℤ)) (x y z : ℤ), 0 < x ∧ x * z = M.det ∧ U.1 * M = !![x, y; 0, z] := by
  have hdet := Matrix.det_fin_two M
  set a := M 0 0
  set b := M 0 1
  set c := M 1 0
  set d := M 1 1
  have hg : 0 < Int.gcd a c := by
    rcases Nat.eq_zero_or_pos (Int.gcd a c) with h0 | h0
    · exfalso
      rw [Int.gcd_eq_zero_iff] at h0
      apply hM; rw [hdet]; simp [h0.1, h0.2]
    · exact h0
  obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_div_gcd_div_gcd hg)
  set x : ℤ := (Int.gcd a c : ℤ) with hx
  have hxa : x * (a / x) = a := Int.mul_ediv_cancel' (Int.gcd_dvd_left a c)
  have hxc : x * (c / x) = c := Int.mul_ediv_cancel' (Int.gcd_dvd_right a c)
  set a' := a / x
  set c' := c / x
  let U : SL(2, ℤ) := ⟨!![u, v; -c', a'], by simp [Matrix.det_fin_two]; linarith⟩
  refine ⟨U, x, u * b + v * d, a' * d - c' * b, by rw [hx]; exact_mod_cast hg, ?_, ?_⟩
  · rw [hdet, ← hxa, ← hxc]; ring
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two, a, b, c, d, ← hxa, ← hxc] <;>
      first | linear_combination x * huv | linear_combination (exp := 1) 0 | ring

end Hermite

section Rel

variable {p N : ℕ} [Fact p.Prime] [NeZero N]

/-- `c'` is the coset of `M_c g`: `M_c g = g'' M_{c'}`. -/
def Coset.Rel (g : SL(2, ℤ)) (c c' : Coset p) : Prop :=
  ∃ g'' : SL(2, ℤ), g''.1 * Coset.mat p N c' = Coset.mat p N c * g.1

lemma rel_of_hnf {M : Matrix (Fin 2) (Fin 2) ℤ} (U V : SL(2, ℤ)) (c' : Coset p)
    (e : U.1 * M = V.1 * Coset.mat p N c') : ∃ g'' : SL(2, ℤ), g''.1 * Coset.mat p N c' = M := by
  refine ⟨U⁻¹ * V, ?_⟩
  have hUU : (U⁻¹).1 * U.1 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]; rfl
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc, ← e, ← Matrix.mul_assoc, hUU, Matrix.one_mul]

lemma Coset.rel_one (c : Coset p) : Coset.Rel (N := N) 1 c c := ⟨1, by simp⟩

lemma Coset.rel_mul {g₁ g₂ : SL(2, ℤ)} {c c₁ c₂ : Coset p} (h₁ : Coset.Rel (N := N) g₁ c c₁)
    (h₂ : Coset.Rel (N := N) g₂ c₁ c₂) : Coset.Rel (N := N) (g₁ * g₂) c c₂ := by
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  refine ⟨a * b, ?_⟩
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc, hb,
    ← Matrix.mul_assoc, ha, Matrix.mul_assoc]

variable (h : p.Coprime (2 * N))
include h

lemma Coset.rel_unique {g : SL(2, ℤ)} {c c₁ c₂ : Coset p} (h₁ : Coset.Rel (N := N) g c c₁)
    (h₂ : Coset.Rel (N := N) g c c₂) : c₁ = c₂ := by
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  apply Coset.eq_of_mat_mul h (g'' := a⁻¹ * b)
  have haa : (a⁻¹).1 * a.1 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]; rfl
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc, hb, ← ha, ← Matrix.mul_assoc, haa, Matrix.one_mul]

lemma Coset.exists_rel (g : SL(2, ℤ)) (c : Coset p) : ∃ c', Coset.Rel (N := N) g c c' := by
  have hp := (Fact.out : p.Prime)
  by_cases hc : c = .twist 0
  · subst hc
    refine ⟨.twist 0, g, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Coset.mat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hdet : (Coset.mat p N c * g.1).det = (p : ℤ) ^ 2 := by
    rw [Matrix.det_mul, Coset.det_mat, g.2, mul_one]
  have hp0 : (0 : ℤ) < (p : ℤ) ^ 2 := by have := hp.pos; positivity
  obtain ⟨U, x, y, z, hx, hxz, hU⟩ := exists_hnf (Coset.mat p N c * g.1) (by rw [hdet]; exact hp0.ne')
  rw [hdet] at hxz
  have hz : 0 < z := by
    by_contra hz
    push Not at hz
    nlinarith
  lift x to ℕ using hx.le
  lift z to ℕ using hz.le
  have hxz' : x * z = p ^ 2 := by exact_mod_cast hxz
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp ⟨z, hxz'.symm⟩
  have hp1 : 0 < p := hp.pos
  interval_cases i
  · -- x = 1, z = p²
    have hz2 : z = p ^ 2 := by simpa using hxz'
    subst hz2
    obtain ⟨b, m, hm⟩ := exists_val_fourN_sq (p ^ 2) (Nat.Coprime.pow_left 2 h) y
    refine ⟨.shift b, rel_of_hnf U (Coset.tm m) _ ?_⟩
    rw [hU]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Coset.mat, Coset.tm, Matrix.mul_apply, Fin.sum_univ_two] <;>
      (push_cast at hm ⊢; simp only [ZMod.natCast_val] at hm ⊢; linarith)
  · -- x = p, z = p
    have hz2 : p = z := by
      have : p * z = p * p := by simpa [sq] using hxz'
      exact (Nat.eq_of_mul_eq_mul_left hp.pos this).symm
    subst hz2
    obtain ⟨k, m, hm⟩ := exists_val_fourN_sq p h y
    refine ⟨.twist k, rel_of_hnf U (Coset.tm m) _ ?_⟩
    rw [hU]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Coset.mat, Coset.tm, Matrix.mul_apply, Fin.sum_univ_two] <;>
      (push_cast at hm ⊢; simp only [ZMod.natCast_val] at hm ⊢; linarith)
  · -- x = p², z = 1
    have hz2 : z = 1 := by
      have : p ^ 2 * z = p ^ 2 * 1 := by simpa using hxz'
      exact Nat.eq_of_mul_eq_mul_left (by positivity) this
    subst hz2
    refine ⟨.dil, rel_of_hnf U (Coset.tm y) _ ?_⟩
    rw [hU]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Coset.mat, Coset.tm, Matrix.mul_apply, Fin.sum_univ_two]

end Rel

section Smith

variable {p N : ℕ} [Fact p.Prime] [NeZero N] (h : p.Coprime (2 * N))
include h

/-- Every non-scalar coset is `Γ`-equivalent, after right multiplication, to `dil`:
`g'' M_c = M_dil g`. -/
lemma Coset.exists_rel_dil (c : Coset p) (hc : c ≠ .twist 0) :
    ∃ g : SL(2, ℤ), Coset.Rel (N := N) g .dil c := by
  have hp := (Fact.out : p.Prime)
  rcases c with _ | b | k
  · exact ⟨1, Coset.rel_one _⟩
  · let g'' : SL(2, ℤ) := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩
    let g : SL(2, ℤ) :=
      ⟨!![0, -1; 1, (4 * (N : ℤ)) ^ 2 * (b.val : ℤ)], by simp [Matrix.det_fin_two]⟩
    refine ⟨g, g'', ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [g'', g, Coset.mat, Matrix.mul_apply, Fin.sum_univ_two]
  · have hk : k ≠ 0 := fun hk => hc (by rw [hk])
    have hnd : ¬ (p : ℤ) ∣ (4 * (N : ℤ)) ^ 2 * (k.val : ℤ) := by
      intro hd
      apply hk
      refine eq_of_dvd_fourN_sq p h k 0 ?_
      simpa using hd
    have hcop : IsCoprime (p : ℤ) ((4 * (N : ℤ)) ^ 2 * (k.val : ℤ)) :=
      (Nat.prime_iff_prime_int.mp hp).irreducible.coprime_iff_not_dvd.mpr hnd
    obtain ⟨u, v, huv⟩ := hcop
    set κ : ℤ := (4 * (N : ℤ)) ^ 2 * (k.val : ℤ) with hκ
    let g'' : SL(2, ℤ) := ⟨!![(p : ℤ) * v, -1; 1, 0], by simp [Matrix.det_fin_two]⟩
    let g : SL(2, ℤ) := ⟨!![v, -u; (p : ℤ), κ], by simp [Matrix.det_fin_two]; linarith⟩
    refine ⟨g, g'', ?_⟩
    have hm : Coset.mat p N (.twist k) = !![(p : ℤ), κ; 0, p] := rfl
    rw [hm]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [g'', g, Coset.mat, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | ring1 | linear_combination (p : ℤ) * huv | linear_combination (-(p : ℤ)) * huv

end Smith

section RealBridge

variable {p N : ℕ} [Fact p.Prime] [NeZero N]

lemma det_map_intCast (M : Matrix (Fin 2) (Fin 2) ℤ) :
    (M.map (Int.cast : ℤ → ℝ)).det = ((M.det : ℤ) : ℝ) := by
  simp [Matrix.det_fin_two]

/-- The real `GL₂` element of the coset `c`. -/
def Coset.gl (p N : ℕ) [Fact p.Prime] (c : Coset p) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero ((Coset.mat p N c).map (Int.cast : ℤ → ℝ)) (by
    rw [det_map_intCast, Coset.det_mat]
    have := (Fact.out : p.Prime).pos
    positivity)

lemma Coset.gl_val (c : Coset p) : (Coset.gl p N c : Matrix (Fin 2) (Fin 2) ℝ) =
    (Coset.mat p N c).map (Int.cast : ℤ → ℝ) := rfl

lemma Coset.det_gl_pos (c : Coset p) : 0 < (Coset.gl p N c).det.val := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, Coset.gl_val, det_map_intCast, Coset.det_mat]
  have := (Fact.out : p.Prime).pos
  push_cast
  positivity

lemma Coset.point_eq (c : Coset p) (τ : ℍ) : Coset.point p N c τ = Coset.gl p N c • τ := by
  have hp := (Fact.out : p.Prime).pos
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  ext
  rw [UpperHalfPlane.coe_smul_of_det_pos (Coset.det_gl_pos c)]
  simp only [UpperHalfPlane.num, UpperHalfPlane.denom, Coset.gl_val]
  cases c with
  | dil =>
    simp [Coset.point, Coset.mat, AffinePrimeKernelReindex.up, ThetaPrimeRealScaling.point]
  | shift b =>
    simp [Coset.point, Coset.mat, FullThetaPrimeFilter.target, ThetaPrimeRealScaling.point]
    have : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    field_simp
  | twist k =>
    simp [Coset.point, Coset.mat, shiftBy, twistShift]
    have : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    field_simp

lemma Coset.sl_smul_eq (g : SL(2, ℤ)) (τ : ℍ) : g • τ = Matrix.SpecialLinearGroup.mapGL ℝ g • τ := rfl

open UpperHalfPlane in
lemma Coset.gl_mul_mapGL {g g'' : SL(2, ℤ)} {c c' : Coset p}
    (e : g''.1 * Coset.mat p N c' = Coset.mat p N c * g.1) :
    Coset.gl p N c * Matrix.SpecialLinearGroup.mapGL ℝ g =
      Matrix.SpecialLinearGroup.mapGL ℝ g'' * Coset.gl p N c' := by
  apply Units.ext
  simp only [Units.val_mul, Matrix.SpecialLinearGroup.mapGL_coe_matrix, Coset.gl_val]
  have h1 : ∀ A B : Matrix (Fin 2) (Fin 2) ℤ, (A * B).map (Int.cast : ℤ → ℝ) =
      A.map (Int.cast : ℤ → ℝ) * B.map (Int.cast : ℤ → ℝ) := fun A B => Matrix.map_mul (f := Int.castRingHom ℝ)
  have h2 : ∀ A : SL(2, ℤ), A.map (algebraMap ℤ ℝ) = A.1.map (Int.cast : ℤ → ℝ) := fun A => rfl
  rw [h2, h2, ← h1, ← h1, e]

open UpperHalfPlane in
/-- Right multiplication on the point: from `g'' M_{c'} = M_c g` one gets `M_c (g τ) = g'' (M_{c'} τ)`. -/
lemma Coset.point_smul_of_rel {g g'' : SL(2, ℤ)} {c c' : Coset p}
    (e : g''.1 * Coset.mat p N c' = Coset.mat p N c * g.1) (τ : ℍ) :
    Coset.point p N c (g • τ) = g'' • Coset.point p N c' τ := by
  rw [Coset.point_eq, Coset.point_eq, Coset.sl_smul_eq, Coset.sl_smul_eq, ← mul_smul, ← mul_smul]
  rw [Coset.gl_mul_mapGL e]

open UpperHalfPlane in
/-- Faithfulness: equal Möbius actions force equal matrices up to `Γ`. -/
lemma Coset.exists_sl_of_point {c c' : Coset p} (g' : SL(2, ℤ))
    (hg : ∀ τ, Coset.point p N c τ = g' • Coset.point p N c' τ) :
    ∃ g'' : SL(2, ℤ), g''.1 * Coset.mat p N c' = Coset.mat p N c := by
  set A := Coset.gl p N c
  set G := Matrix.SpecialLinearGroup.mapGL ℝ g' * Coset.gl p N c' with hG
  have h1 : ∀ τ : ℍ, (A⁻¹ * G) • τ = τ := by
    intro τ
    have hGτ : G • τ = A • τ := by
      rw [hG, mul_smul, ← Coset.sl_smul_eq, ← Coset.point_eq, ← hg, Coset.point_eq]
    rw [mul_smul, hGτ, inv_smul_smul]
  have h2 := forall_smul_eq_self_iff_mem_center.mp h1
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at h2
  obtain ⟨u, hu⟩ := h2
  have h3 : G = A * Matrix.GeneralLinearGroup.scalar (Fin 2) u := by
    rw [hu]; simp
  have hGv : (G : Matrix (Fin 2) (Fin 2) ℝ) = (g'.1 * Coset.mat p N c').map (Int.cast : ℤ → ℝ) := by
    rw [hG]
    simp only [Units.val_mul, Matrix.SpecialLinearGroup.mapGL_coe_matrix, Coset.gl_val]
    exact (Matrix.map_mul (f := Int.castRingHom ℝ)).symm
  have hent : ∀ i j, (((g'.1 * Coset.mat p N c') i j : ℤ) : ℝ) = (Coset.mat p N c i j : ℝ) * (u : ℝ) := by
    intro i j
    have := congrArg (fun X : GL (Fin 2) ℝ => (X : Matrix (Fin 2) (Fin 2) ℝ) i j) h3
    simp only [hGv, Units.val_mul, Matrix.map_apply, A, Coset.gl_val] at this
    rw [this]
    simp [Matrix.mul_apply, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply]
  have hp := (Fact.out : p.Prime).pos
  have a1 : (((g'.1 * Coset.mat p N c').det : ℤ) : ℝ) = (p : ℝ) ^ 2 := by
    rw [Matrix.det_mul, g'.2, one_mul, Coset.det_mat]; push_cast; ring
  have a2 : ((Coset.mat p N c).det : ℝ) = (p : ℝ) ^ 2 := by
    rw [Coset.det_mat]; push_cast; ring
  rw [Matrix.det_fin_two] at a1 a2
  push_cast at a1 a2
  rw [hent, hent, hent, hent] at a1
  have hp' : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
  have hu2 : ((u : ℝ) - 1) * ((u : ℝ) + 1) = 0 := by
    have : ((u : ℝ) ^ 2 - 1) * (p : ℝ) ^ 2 = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h0 | h0
    · nlinarith
    · exact absurd h0 hp'.ne'
  rcases mul_eq_zero.mp hu2 with h0 | h0
  · have hu1 : (u : ℝ) = 1 := by linarith
    refine ⟨g', ?_⟩
    ext i j
    have := hent i j
    rw [hu1, mul_one] at this
    exact_mod_cast this
  · have hu1 : (u : ℝ) = -1 := by linarith
    refine ⟨⟨-g'.1, by simp [Matrix.det_neg]⟩, ?_⟩
    ext i j
    have := hent i j
    rw [hu1, mul_neg_one] at this
    have h5 : (g'.1 * Coset.mat p N c') i j = - Coset.mat p N c i j := by exact_mod_cast this
    simp only [Matrix.neg_mul, Matrix.neg_apply, h5, neg_neg]

end RealBridge

variable (p N : ℕ) [Fact p.Prime] [NeZero N] (h : p.Coprime (2 * N))
include h

/-- **(D1) Right action on left cosets.**  `M_c g = g' M_{act g c}` as maps on `ℍ`. -/
theorem exists_cosetAct :
    ∃ act : SL(2, ℤ) → Coset p → Coset p,
      (∀ c, act 1 c = c) ∧ (∀ g₁ g₂ c, act (g₁ * g₂) c = act g₂ (act g₁ c)) ∧
      ∀ g c, ∃ g' : SL(2, ℤ), ∀ τ, Coset.point p N c (g • τ) = g' • Coset.point p N (act g c) τ := by
  classical
  have hspec : ∀ g c, Coset.Rel (N := N) g c (Coset.exists_rel (N := N) h g c).choose :=
    fun g c => (Coset.exists_rel (N := N) h g c).choose_spec
  refine ⟨fun g c => (Coset.exists_rel (N := N) h g c).choose, ?_, ?_, ?_⟩
  · intro c
    exact Coset.rel_unique h (hspec 1 c) (Coset.rel_one c)
  · intro g₁ g₂ c
    exact Coset.rel_unique h (hspec (g₁ * g₂) c) (Coset.rel_mul (hspec g₁ c) (hspec g₂ _))
  · intro g c
    obtain ⟨g'', e⟩ := hspec g c
    exact ⟨g'', fun τ => Coset.point_smul_of_rel e τ⟩

/-- **(D0) The `M_c` are pairwise `Γ`-inequivalent** (needs `p ∤ 2N`: `(4N)²` is a unit mod `p²`):
if `M_c = g' M_{c'}` on `ℍ` then `c = c'`. -/
theorem coset_eq_of_point (c c' : Coset p) (g' : SL(2, ℤ))
    (hg : ∀ τ, Coset.point p N c τ = g' • Coset.point p N c' τ) : c = c' := by
  obtain ⟨g'', e⟩ := Coset.exists_sl_of_point g' hg
  exact Coset.eq_of_mat_mul h e

/-- The (chosen, hence canonical by `coset_eq_of_point`) right action of `SL₂(ℤ)` on the cosets. -/
def Coset.act (g : SL(2, ℤ)) (c : Coset p) : Coset p := (exists_cosetAct p N h).choose g c

lemma Coset.act_one (c : Coset p) : Coset.act p N h 1 c = c := (exists_cosetAct p N h).choose_spec.1 c

lemma Coset.act_mul (g₁ g₂ : SL(2, ℤ)) (c : Coset p) :
    Coset.act p N h (g₁ * g₂) c = Coset.act p N h g₂ (Coset.act p N h g₁ c) :=
  (exists_cosetAct p N h).choose_spec.2.1 g₁ g₂ c

lemma Coset.act_spec (g : SL(2, ℤ)) (c : Coset p) :
    ∃ g' : SL(2, ℤ), ∀ τ, Coset.point p N c (g • τ) = g' • Coset.point p N (Coset.act p N h g c) τ :=
  (exists_cosetAct p N h).choose_spec.2.2 g c

/-- The stabiliser of a coset under the right action. -/
def Coset.stab (c : Coset p) : Subgroup SL(2, ℤ) where
  carrier := {g | Coset.act p N h g c = c}
  one_mem' := Coset.act_one p N h c
  mul_mem' {g₁ g₂} h₁ h₂ := by
    show Coset.act p N h (g₁ * g₂) c = c
    rw [Coset.act_mul]; simp only [Set.mem_setOf_eq] at h₁ h₂; rw [h₁, h₂]
  inv_mem' {g} hg := by
    show Coset.act p N h g⁻¹ c = c
    have h1 : Coset.act p N h (g * g⁻¹) c = c := by rw [mul_inv_cancel, Coset.act_one]
    rw [Coset.act_mul] at h1
    simp only [Set.mem_setOf_eq] at hg
    rwa [hg] at h1

/-- The stabiliser, as a subgroup of the effective modular group (centre removed). -/
def Coset.stabEff (c : Coset p) : Subgroup EffectiveModular :=
  (Coset.stab p N h c).map effectiveProjection

/-- **(D2a)** `twist 0` (the scalar matrix `pI`, acting trivially) is fixed by the action. -/
theorem Coset.act_twist_zero (g : SL(2, ℤ)) : Coset.act p N h g (.twist 0) = .twist 0 := by
  obtain ⟨g', hg'⟩ := Coset.act_spec p N h g (.twist 0)
  refine coset_eq_of_point p N h _ _ (g'⁻¹ * g) fun τ => ?_
  have h0 : ∀ τ, Coset.point p N (.twist 0 : Coset p) τ = τ := by
    intro τ
    ext
    simp [Coset.point, shiftBy, twistShift]
  have := hg' τ
  rw [h0] at this
  rw [h0 τ, mul_smul, this, inv_smul_smul]

/-- **(D2b)** Every non-scalar coset is in the orbit of `dil` (primitive det-`p²` matrices form one
`Γ`-orbit: `Γ_0(p²)\Γ ↔ ℙ¹(ℤ/p²)` has `p² + p` elements). -/
theorem Coset.exists_act_dil (c : Coset p) (hc : c ≠ .twist 0) : ∃ g : SL(2, ℤ), Coset.act p N h g .dil = c := by
  obtain ⟨g, g2, e⟩ := Coset.exists_rel_dil h c hc
  obtain ⟨g1, h1⟩ := Coset.act_spec p N h g .dil
  refine ⟨g, coset_eq_of_point p N h _ _ (g1⁻¹ * g2) fun τ => ?_⟩
  have h2 := Coset.point_smul_of_rel e τ
  rw [mul_smul, ← h2, h1 τ, inv_smul_smul]

omit h in
lemma coe_up (τ : ℍ) : ((AffinePrimeKernelReindex.up p τ : ℍ) : ℂ) = (p : ℂ) ^ 2 * τ := by
  simp [AffinePrimeKernelReindex.up, ThetaPrimeRealScaling.point]

omit h in
lemma coe_point_shift_zero (τ : ℍ) : ((Coset.point p N (.shift 0) τ : ℍ) : ℂ) = τ / (p : ℂ) ^ 2 := by
  have := FullThetaPrimeFilter.target_coe (N := N) (p ^ 2) 0 τ
  simpa [Coset.point] using this

/-- `adj(dil) = shift 0`: `M_{shift 0} (p² τ) = τ`. -/
theorem Coset.point_shift_zero_up (τ : ℍ) :
    Coset.point p N (.shift 0) (AffinePrimeKernelReindex.up p τ) = τ := by
  ext
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [coe_point_shift_zero, coe_up]; field_simp

omit h in
lemma up_point_shift_zero (σ : ℍ) :
    AffinePrimeKernelReindex.up p (Coset.point p N (.shift 0) σ) = σ := by
  ext
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [coe_up, coe_point_shift_zero]; field_simp

omit h in
/-- Two `GL₂(ℝ)` elements acting identically on `ℍ` are proportional. -/
lemma exists_scalar_of_smul_eq (A B : GL (Fin 2) ℝ) (hAB : ∀ z : ℍ, A • z = B • z) :
    ∃ u : ℝ, ∀ i j, (A : Matrix (Fin 2) (Fin 2) ℝ) i j = u * (B : Matrix (Fin 2) (Fin 2) ℝ) i j := by
  have h1 : ∀ z : ℍ, (B⁻¹ * A) • z = z := fun z => by
    rw [mul_smul, hAB, inv_smul_smul]
  have h2 := (UpperHalfPlane.forall_smul_eq_self_iff_mem_center.mp h1)
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at h2
  obtain ⟨u, hu⟩ := h2
  refine ⟨u, fun i j => ?_⟩
  have : (A : Matrix (Fin 2) (Fin 2) ℝ) = (B : Matrix (Fin 2) (Fin 2) ℝ) * ((B⁻¹ * A : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [← Units.val_mul]; simp
  rw [this, ← hu]
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.scalar, Matrix.diagonal_apply]
  fin_cases i <;> fin_cases j <;> simp <;> ring

omit h in
/-- The matrix `diag(p², 1)` in `GL₂(ℝ)`. -/
def dilGL : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(p : ℝ) ^ 2, 0; 0, 1] (by
    have : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    simp [Matrix.det_fin_two, this])

omit h in
lemma dilGL_apply : (dilGL p : Matrix (Fin 2) (Fin 2) ℝ) = !![(p : ℝ) ^ 2, 0; 0, 1] := by
  simp [dilGL, Matrix.GeneralLinearGroup.mkOfDetNeZero]

omit h in
lemma dilGL_smul (τ : ℍ) : dilGL p • τ = AffinePrimeKernelReindex.up p τ := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hd : 0 < (dilGL p).det.val := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, dilGL_apply, Matrix.det_fin_two]
    simpa using pow_pos (lt_of_le_of_ne (Nat.cast_nonneg p) (Ne.symm hp)) 2
  ext
  rw [UpperHalfPlane.coe_smul_of_det_pos hd, coe_up]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom, dilGL_apply]

omit h in
/-- **(A)** `up (g τ) = g' (up τ)` forces `p² ∣ c`. -/
lemma dvd_of_up_smul (g g' : SL(2, ℤ)) (hg : ∀ τ : ℍ, AffinePrimeKernelReindex.up p (g • τ) = g' • AffinePrimeKernelReindex.up p τ) :
    ((p : ℤ) ^ 2) ∣ g 1 0 := by
  obtain ⟨u, hu⟩ := exists_scalar_of_smul_eq (dilGL p * (g : GL (Fin 2) ℝ)) ((g' : GL (Fin 2) ℝ) * dilGL p) (fun z => by
    have : AffinePrimeKernelReindex.up p ((g : GL (Fin 2) ℝ) • z) = (g' : GL (Fin 2) ℝ) • AffinePrimeKernelReindex.up p z := hg z
    rw [mul_smul, mul_smul, dilGL_smul, dilGL_smul]
    exact this)
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have e00 := hu 0 0
  have e01 := hu 0 1
  have e10 := hu 1 0
  have e11 := hu 1 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, dilGL_apply] at e00 e01 e10 e11
  have d1 : (g 0 0 : ℝ) * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.det_coe; rw [Matrix.det_fin_two] at this; exact_mod_cast this
  have d2 : (g' 0 0 : ℝ) * g' 1 1 - g' 0 1 * g' 1 0 = 1 := by
    have := g'.det_coe; rw [Matrix.det_fin_two] at this; exact_mod_cast this
  have hu2 : u ^ 2 = 1 := by
    have h3 : (p : ℝ) ^ 2 * 1 = (p : ℝ) ^ 2 * u ^ 2 := by
      calc (p : ℝ) ^ 2 * 1 = (p : ℝ) ^ 2 * ((g 0 0 : ℝ) * g 1 1 - g 0 1 * g 1 0) := by rw [d1]
        _ = (p : ℝ) ^ 2 * u ^ 2 * (g' 0 0 * g' 1 1 - g' 0 1 * g' 1 0) := by
            have a1 : (g 0 0 : ℝ) = u * g' 0 0 := by
              apply mul_left_cancel₀ (pow_ne_zero 2 hp); linear_combination e00
            have a2 : (p : ℝ) ^ 2 * g 0 1 = u * g' 0 1 := by linear_combination e01
            have a3 : (g 1 0 : ℝ) = u * g' 1 0 * (p : ℝ) ^ 2 := by linear_combination e10
            have a4 : (g 1 1 : ℝ) = u * g' 1 1 := by linear_combination e11
            rw [a1, a3, a4]; linear_combination (-(u * g' 1 0 * (p : ℝ) ^ 2)) * a2
        _ = (p : ℝ) ^ 2 * u ^ 2 := by rw [d2]; ring
    have := mul_left_cancel₀ (pow_ne_zero 2 hp) h3
    exact this.symm
  have hc : (g 1 0 : ℝ) = u * g' 1 0 * (p : ℝ) ^ 2 := by linear_combination e10
  have hu3 : (u - 1) * (u + 1) = 0 := by linear_combination hu2
  rcases mul_eq_zero.mp hu3 with h4 | h4
  · obtain rfl : u = 1 := by linarith
    exact ⟨g' 1 0, by have : (g 1 0 : ℝ) = (p : ℝ) ^ 2 * g' 1 0 := by rw [hc]; ring
                      exact_mod_cast this⟩
  · obtain rfl : u = -1 := by linarith
    exact ⟨-g' 1 0, by have : (g 1 0 : ℝ) = (p : ℝ) ^ 2 * -g' 1 0 := by rw [hc]; ring
                       exact_mod_cast this⟩

omit h in
/-- **(B)** `g (up τ) = up (g' τ)` forces `p² ∣ c'`. -/
lemma dvd_of_smul_up (g g' : SL(2, ℤ)) (hg : ∀ τ : ℍ, g • AffinePrimeKernelReindex.up p τ = AffinePrimeKernelReindex.up p (g' • τ)) :
    ((p : ℤ) ^ 2) ∣ g' 1 0 := by
  obtain ⟨u, hu⟩ := exists_scalar_of_smul_eq ((g : GL (Fin 2) ℝ) * dilGL p) (dilGL p * (g' : GL (Fin 2) ℝ)) (fun z => by
    have : ((g : GL (Fin 2) ℝ)) • AffinePrimeKernelReindex.up p z = AffinePrimeKernelReindex.up p ((g' : GL (Fin 2) ℝ) • z) := hg z
    rw [mul_smul, mul_smul, dilGL_smul, dilGL_smul]
    exact this)
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have e00 := hu 0 0
  have e01 := hu 0 1
  have e10 := hu 1 0
  have e11 := hu 1 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, dilGL_apply] at e00 e01 e10 e11
  have d1 : (g 0 0 : ℝ) * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.det_coe; rw [Matrix.det_fin_two] at this; exact_mod_cast this
  have d2 : (g' 0 0 : ℝ) * g' 1 1 - g' 0 1 * g' 1 0 = 1 := by
    have := g'.det_coe; rw [Matrix.det_fin_two] at this; exact_mod_cast this
  have a1 : (g 0 0 : ℝ) = u * g' 0 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hp); linear_combination e00
  have a2 : (g 0 1 : ℝ) = u * (p : ℝ) ^ 2 * g' 0 1 := by linear_combination e01
  have a3 : (g 1 0 : ℝ) * (p : ℝ) ^ 2 = u * g' 1 0 := by linear_combination e10
  have a4 : (g 1 1 : ℝ) = u * g' 1 1 := by linear_combination e11
  have hu2 : u ^ 2 = 1 := by
    have : (1 : ℝ) = u ^ 2 := by
      calc (1 : ℝ) = (g 0 0 : ℝ) * g 1 1 - g 0 1 * g 1 0 := d1.symm
        _ = u ^ 2 * (g' 0 0 * g' 1 1) - u * (p : ℝ) ^ 2 * g' 0 1 * g 1 0 := by rw [a1, a4, a2]; ring
        _ = u ^ 2 * (g' 0 0 * g' 1 1) - u * g' 0 1 * (u * g' 1 0) := by
            rw [← a3]; ring
        _ = u ^ 2 * (g' 0 0 * g' 1 1 - g' 0 1 * g' 1 0) := by ring
        _ = u ^ 2 := by rw [d2]; ring
    exact this.symm
  have hu3 : (u - 1) * (u + 1) = 0 := by linear_combination hu2
  rcases mul_eq_zero.mp hu3 with h4 | h4
  · obtain rfl : u = 1 := by linarith
    exact ⟨g 1 0, by have : (g' 1 0 : ℝ) = (p : ℝ) ^ 2 * g 1 0 := by linear_combination -a3
                     exact_mod_cast this⟩
  · obtain rfl : u = -1 := by linarith
    exact ⟨-g 1 0, by have : (g' 1 0 : ℝ) = (p : ℝ) ^ 2 * -g 1 0 := by linear_combination a3
                      exact_mod_cast this⟩

omit h in
/-- Converse of (A): for `g ∈ Γ₀(p²)` there is `g'` with `up (g τ) = g' (up τ)`. -/
lemma exists_up_smul (g : SL(2, ℤ)) (hg : g ∈ CongruenceSubgroup.Gamma0 (p ^ 2)) :
    ∃ g' : SL(2, ℤ), ∀ τ : ℍ, AffinePrimeKernelReindex.up p (g • τ) = g' • AffinePrimeKernelReindex.up p τ := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hg
  obtain ⟨k, hk⟩ := hg
  have hdet : (!![g 0 0, (p : ℤ) ^ 2 * g 0 1; k, g 1 1] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
    have := g.det_coe; rw [Matrix.det_fin_two] at this
    simp only [Matrix.det_fin_two_of]
    push_cast at hk
    rw [hk] at this
    push_cast at this ⊢
    linear_combination this
  have e : ∀ (g' : SL(2, ℤ)) (z : ℍ), ((g' • z : ℍ) : ℂ) = ((g' 0 0 : ℂ) * z + g' 0 1) / ((g' 1 0 : ℂ) * z + g' 1 1) := fun g' z => by
    have := UpperHalfPlane.coe_specialLinearGroup_apply g' z
    simpa using this
  let g' : SL(2, ℤ) := ⟨!![g 0 0, (p : ℤ) ^ 2 * g 0 1; k, g 1 1], hdet⟩
  have g00 : (g' 0 0 : ℤ) = g 0 0 := rfl
  have g01 : (g' 0 1 : ℤ) = (p : ℤ) ^ 2 * g 0 1 := rfl
  have g10 : (g' 1 0 : ℤ) = k := rfl
  have g11 : (g' 1 1 : ℤ) = g 1 1 := rfl
  refine ⟨g', fun τ => ?_⟩
  ext
  have hden := UpperHalfPlane.denom_ne_zero (g : GL (Fin 2) ℝ) τ
  have hden' : (g 1 0 : ℂ) * τ + g 1 1 ≠ 0 := by simpa [UpperHalfPlane.denom] using hden
  have hden2 : (k : ℂ) * ((p : ℂ) ^ 2 * τ) + g 1 1 ≠ 0 := by
    have : (g 1 0 : ℂ) = (p : ℂ) ^ 2 * k := by exact_mod_cast hk
    rw [this] at hden'; intro h0; apply hden'; linear_combination h0
  rw [coe_up, e g τ, e _ (AffinePrimeKernelReindex.up p τ), coe_up]
  rw [g00, g01, g10, g11]
  push_cast
  have : (g 1 0 : ℂ) = (p : ℂ) ^ 2 * k := by exact_mod_cast hk
  rw [this] at hden' ⊢
  field_simp

/-- **(D3a)** `Stab(dil) = Γ₀(p²)`. -/
theorem Coset.stab_dil :
    Coset.stab p N h .dil = CongruenceSubgroup.Gamma0 (p ^ 2) := by
  ext g
  rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
  show Coset.act p N h g .dil = .dil ↔ _
  constructor
  · intro hg
    obtain ⟨g', hg'⟩ := Coset.act_spec p N h g .dil
    rw [hg] at hg'
    have := dvd_of_up_smul p g g' hg'
    exact_mod_cast this
  · intro hg
    obtain ⟨g', hg'⟩ := exists_up_smul p g (by
      rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hg)
    obtain ⟨g'', hg''⟩ := Coset.act_spec p N h g .dil
    refine coset_eq_of_point p N h _ _ (g''⁻¹ * g') fun τ => ?_
    rw [mul_smul, eq_inv_smul_iff, ← hg'' τ]
    exact hg' τ

/-- **(D3b)** `Stab(shift 0) = diag(p²,1) Stab(dil) diag(p²,1)⁻¹`  (`Γ⁰(p²)`): `g` stabilises `shift 0`
iff `g · (p² τ) = p² · (g' τ)` for some `g' ∈ Γ₀(p²)`. -/
theorem Coset.mem_stab_shift_zero_iff (g : SL(2, ℤ)) :
    g ∈ Coset.stab p N h (.shift 0) ↔
      ∃ g' ∈ Coset.stab p N h .dil, ∀ τ, g • AffinePrimeKernelReindex.up p τ = AffinePrimeKernelReindex.up p (g' • τ) := by
  constructor
  · intro hg
    obtain ⟨g', hg'⟩ := Coset.act_spec p N h g (.shift 0)
    have hg0 : Coset.act p N h g (.shift 0) = .shift 0 := hg
    rw [hg0] at hg'
    have key : ∀ τ, g • AffinePrimeKernelReindex.up p τ = AffinePrimeKernelReindex.up p (g' • τ) := fun τ => by
      have := hg' (AffinePrimeKernelReindex.up p τ)
      rw [Coset.point_shift_zero_up p N h] at this
      rw [← this, up_point_shift_zero]
    refine ⟨g', ?_, key⟩
    rw [Coset.stab_dil p N h, CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast dvd_of_smul_up p g g' key
  · rintro ⟨g', -, hg'⟩
    obtain ⟨g'', hg''⟩ := Coset.act_spec p N h g (.shift 0)
    refine coset_eq_of_point p N h _ _ (g''⁻¹ * g') fun σ => ?_
    obtain ⟨τ, rfl⟩ : ∃ τ, σ = AffinePrimeKernelReindex.up p τ := ⟨_, (up_point_shift_zero p N σ).symm⟩
    have h1 := hg'' (AffinePrimeKernelReindex.up p τ)
    rw [hg' τ] at h1
    have h2 : Coset.point p N (.shift 0) (AffinePrimeKernelReindex.up p (g' • τ)) = g' • τ :=
      Coset.point_shift_zero_up p N h _
    rw [h2] at h1
    rw [mul_smul, Coset.point_shift_zero_up p N h, h1, inv_smul_smul]

/-- The coset stabilisers have finite index (orbit–stabiliser; the coset set is finite). -/
theorem Coset.stabEff_finiteIndex (c : Coset p) : (Coset.stabEff p N h c).FiniteIndex := by
  letI : MulAction SL(2, ℤ) (Coset p) :=
    { smul := fun g c => Coset.act p N h g⁻¹ c
      one_smul := fun c => by
        show Coset.act p N h (1 : SL(2, ℤ))⁻¹ c = c
        rw [inv_one, Coset.act_one]
      mul_smul := fun g₁ g₂ c => by
        show Coset.act p N h (g₁ * g₂)⁻¹ c = Coset.act p N h g₁⁻¹ (Coset.act p N h g₂⁻¹ c)
        rw [mul_inv_rev, Coset.act_mul] }
  have hst : MulAction.stabilizer SL(2, ℤ) c = Coset.stab p N h c := by
    ext g
    refine ⟨fun hg => ?_, fun hg => ?_⟩
    · have : Coset.act p N h g⁻¹ c = c := hg
      exact (Coset.stab p N h c).inv_mem_iff.mp this
    · exact (Coset.stab p N h c).inv_mem hg
  have hfin : (Coset.stab p N h c).FiniteIndex := by
    rw [← hst]
    haveI : Finite (SL(2, ℤ) ⧸ MulAction.stabilizer SL(2, ℤ) c) :=
      Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer SL(2, ℤ) c)
    exact Subgroup.finiteIndex_of_finite_quotient
  exact Subgroup.finiteIndex_iff.mpr fun h0 =>
    (Subgroup.FiniteIndex.index_ne_zero (H := Coset.stab p N h c)) <|
      Nat.eq_zero_of_zero_dvd (h0 ▸ Subgroup.index_map_dvd (Coset.stab p N h c) effectiveProjection_surjective)

/-- Reverse of (D3b): every `g' ∈ Stab(dil)` is the `diag(p²,1)`-conjugate of some `g ∈ Stab(shift 0)`
(`g = (a, p²b; c/p², d)` for `g' = (a, b; c, d) ∈ Γ₀(p²)`). -/
theorem Coset.exists_stab_shift_zero_of_stab_dil (g' : SL(2, ℤ)) (hg' : g' ∈ Coset.stab p N h .dil) :
    ∃ g ∈ Coset.stab p N h (.shift 0),
      ∀ τ, g • AffinePrimeKernelReindex.up p τ = AffinePrimeKernelReindex.up p (g' • τ) := by
  have hg0 : g' ∈ CongruenceSubgroup.Gamma0 (p ^ 2) := by
    rwa [Coset.stab_dil p N h] at hg'
  rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hg0
  obtain ⟨c, hc⟩ := hg0
  push_cast at hc
  have hdet : (!![g' 0 0, (p : ℤ) ^ 2 * g' 0 1; c, g' 1 1] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
    have := g'.det_coe
    rw [Matrix.det_fin_two] at this ⊢
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons] at this ⊢
    rw [hc] at this
    linarith
  set g : SL(2, ℤ) := ⟨!![g' 0 0, (p : ℤ) ^ 2 * g' 0 1; c, g' 1 1], hdet⟩ with hgdef
  have key : ∀ τ, g • AffinePrimeKernelReindex.up p τ = AffinePrimeKernelReindex.up p (g' • τ) := by
    intro τ
    apply UpperHalfPlane.ext
    have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have hX := UpperHalfPlane.coe_specialLinearGroup_apply g' τ
    have hd : ((algebraMap ℤ ℝ (g' 1 0) : ℂ) * (τ : ℂ) + (algebraMap ℤ ℝ (g' 1 1) : ℂ)) ≠ 0 := by
      intro h0
      rw [h0, div_zero] at hX
      have := (g' • τ).im_pos
      rw [UpperHalfPlane.im, hX] at this
      simp at this
    simp only [AffinePrimeKernelReindex.up, ThetaPrimeRealScaling.point]
    rw [UpperHalfPlane.coe_specialLinearGroup_apply g, hX]
    simp only [hgdef, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons, eq_intCast, Int.cast_mul,
      Int.cast_pow, Int.cast_natCast, algebraMap_int_eq, Complex.ofReal_intCast, Complex.ofReal_pow,
      Complex.ofReal_natCast, add_zero] at hd ⊢
    have hc' : ((g' 1 0 : ℤ) : ℂ) = (p : ℂ) ^ 2 * (c : ℂ) := by exact_mod_cast hc
    rw [hc'] at hd ⊢
    have hd2 : (c : ℂ) * ((p : ℂ) ^ 2 * (τ : ℂ)) + (g' 1 1 : ℤ) ≠ 0 := by
      intro h0; apply hd; linear_combination h0
    simp only [Complex.ofReal_zero, zero_mul, add_zero, mul_zero, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_natCast, Complex.ofReal_intCast, Int.cast_mul, Int.cast_pow, Int.cast_natCast] at hd hd2 ⊢
    field_simp
  exact ⟨g, (Coset.mem_stab_shift_zero_iff p N h g).mpr ⟨g', hg', key⟩, key⟩

/-- **(D4)** The dilate `p² · subgroupDomain(Stab dil)` is a fundamental domain for `Stab(shift 0)`
(conjugation by `diag(p²,1)`, `Coset.mem_stab_shift_zero_iff`; the dilation commutes with the group actions
up to the isomorphism of the two stabilisers). -/
theorem isFundamentalDomain_up_image :
    haveI := Coset.stabEff_finiteIndex p N h (.dil : Coset p)
    MeasureTheory.IsFundamentalDomain (Coset.stabEff p N h (.shift 0))
      (AffinePrimeKernelReindex.up p '' subgroupDomain (Coset.stabEff p N h (.dil : Coset p))) volume := by
  classical
  set f : UpperHalfPlane ≃ UpperHalfPlane := MulAction.toPerm (upMatrix p) with hfdef
  have hf : ∀ x, f x = AffinePrimeKernelReindex.up p x := fun x => upMatrix_smul p x
  have hset : AffinePrimeKernelReindex.up p '' subgroupDomain (Coset.stabEff p N h (.dil : Coset p)) =
      f '' subgroupDomain (Coset.stabEff p N h (.dil : Coset p)) := by
    congr 1; exact (funext hf).symm
  rw [hset]
  have hσ : ∀ k : Coset.stabEff p N h (.shift 0), ∃ k' : Coset.stabEff p N h (.dil : Coset p),
      k'.1.1 = f.symm * k.1.1 * f := by
    rintro ⟨k, hk⟩
    obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hk
    obtain ⟨g', hg', hgg⟩ := (Coset.mem_stab_shift_zero_iff p N h g).mp hg
    refine ⟨⟨effectiveProjection g', Subgroup.mem_map.mpr ⟨g', hg', rfl⟩⟩, ?_⟩
    apply Equiv.ext
    intro τ
    show g' • τ = f.symm (g • f τ)
    rw [hf, hgg, ← hf]
    simp
  have hσ' : ∀ k : Coset.stabEff p N h (.dil : Coset p), ∃ k' : Coset.stabEff p N h (.shift 0),
      k'.1.1 = f * k.1.1 * f.symm := by
    rintro ⟨k, hk⟩
    obtain ⟨g', hg', rfl⟩ := Subgroup.mem_map.mp hk
    obtain ⟨g, hg, hgg⟩ := Coset.exists_stab_shift_zero_of_stab_dil p N h g' hg'
    refine ⟨⟨effectiveProjection g, Subgroup.mem_map.mpr ⟨g, hg, rfl⟩⟩, ?_⟩
    apply Equiv.ext
    intro τ
    show g • τ = f (g' • f.symm τ)
    obtain ⟨y, rfl⟩ := f.surjective τ
    rw [f.symm_apply_apply, hf, hf, hgg]
  let e : Coset.stabEff p N h (.shift 0) ≃ Coset.stabEff p N h (.dil : Coset p) :=
    { toFun := fun k => (hσ k).choose
      invFun := fun k => (hσ' k).choose
      left_inv := fun k => by
        apply Subtype.ext; apply Subtype.ext
        rw [(hσ' _).choose_spec, (hσ k).choose_spec]; ext x; simp
      right_inv := fun k => by
        apply Subtype.ext; apply Subtype.ext
        rw [(hσ _).choose_spec, (hσ' k).choose_spec]; ext x; simp }
  haveI := Coset.stabEff_finiteIndex p N h (.dil : Coset p)
  refine (subgroupDomain_fundamental _).image_of_equiv f ?_ e ?_
  · have : (f.symm : UpperHalfPlane → UpperHalfPlane) = fun x => (upMatrix p)⁻¹ • x := by
      funext x; simp [hfdef, MulAction.toPerm_symm_apply]
    rw [this]
    exact (measurePreserving_smul (upMatrix p)⁻¹ (volume : Measure UpperHalfPlane)).quasiMeasurePreserving
  · intro k x
    show f (((hσ k).choose).1.1 x) = k.1.1 (f x)
    rw [(hσ k).choose_spec]
    simp

end DirichletWeylBound.POS.Equiv
