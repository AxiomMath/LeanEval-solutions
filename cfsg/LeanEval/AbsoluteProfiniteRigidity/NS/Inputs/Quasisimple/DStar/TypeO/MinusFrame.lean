module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.TypeO.MinusRefl
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.TypeO.Minus
public import CFSG.ClassicalGroups.Orthogonal.Models
public import CFSG.LieType.Universal.Spin.Forms
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# `δ*`, type ²D, `n` odd: an orthonormal frame of `quadMinus` (node `qs-dstar-typeO-minus-z4`)
-/

public section

namespace NikolovSegal.Quasisimple.DStar.TypeO.MinusFrame

open CFSG.ClassicalGroups.Orthogonal CFSG.LieType.Universal.Spin QuadraticMap

section Quad4

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}

/-- four mutually orthogonal vectors of norm `1` in two orthogonal hyperbolic planes -/
@[expose] def quad4 (P P' : HypPair Q) (α β : K) : Fin 4 → V
  | 0 => P.e + P.f
  | 1 => P'.e + P'.f
  | 2 => α • (P.e - P.f) + β • (P'.e - P'.f)
  | 3 => β • (P.e - P.f) - α • (P'.e - P'.f)

theorem Q_sub_hyp (P : HypPair Q) : Q (P.e - P.f) = -1 := by
  rw [sub_eq_add_neg, QuadraticMap.map_add Q, QuadraticMap.map_neg Q, polar_neg_right, P.Q_e,
    P.Q_f, P.polar_ef]
  ring

theorem Q_add_hyp (P : HypPair Q) : Q (P.e + P.f) = 1 := by
  rw [QuadraticMap.map_add Q, P.Q_e, P.Q_f, P.polar_ef]
  ring

theorem polar_sub_hyp {P P' : HypPair Q} (h : P.Orth P') :
    polar Q (P.e - P.f) (P'.e - P'.f) = 0 := by
  simp [polar_sub_left, polar_sub_right, h.ee, h.ef, h.fe, h.ff]

theorem Q_quad4 {P P' : HypPair Q} (h : P.Orth P') {α β : K} (hαβ : α ^ 2 + β ^ 2 = -1)
    (i : Fin 4) : Q (quad4 P P' α β i) = 1 := by
  fin_cases i
  · exact Q_add_hyp P
  · exact Q_add_hyp P'
  · simp only [quad4, Fin.reduceFinMk, Fin.isValue]
    rw [QuadraticMap.map_add Q, map_smul_eq_sq, map_smul_eq_sq, polar_smul_left_eq,
      polar_smul_right_eq, polar_sub_hyp h, Q_sub_hyp, Q_sub_hyp]
    linear_combination (-1 : K) * hαβ
  · simp only [quad4, Fin.reduceFinMk, Fin.isValue]
    rw [sub_eq_add_neg, QuadraticMap.map_add Q, QuadraticMap.map_neg Q, map_smul_eq_sq,
      map_smul_eq_sq, polar_neg_right, polar_smul_left_eq, polar_smul_right_eq, polar_sub_hyp h,
      Q_sub_hyp, Q_sub_hyp]
    linear_combination (-1 : K) * hαβ

theorem polar_quad4 {P P' : HypPair Q} (h : P.Orth P') {α β : K} (hαβ : α ^ 2 + β ^ 2 = -1)
    (i j : Fin 4) : polar Q (quad4 P P' α β i) (quad4 P P' α β j) = if i = j then 2 else 0 := by
  have h1 : polar Q P'.e P.e = 0 := by rw [polar_comm]; exact h.ee
  have h2 : polar Q P'.f P.e = 0 := by rw [polar_comm]; exact h.ef
  have h3 : polar Q P'.e P.f = 0 := by rw [polar_comm]; exact h.fe
  have h4 : polar Q P'.f P.f = 0 := by rw [polar_comm]; exact h.ff
  by_cases hij : i = j
  · subst hij
    rw [polar_self_eq_two_mul, Q_quad4 h hαβ, if_pos rfl, mul_one]
  · rw [if_neg hij]
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | (simp [quad4, polar_add_left, polar_add_right, polar_sub_left, polar_sub_right,
          polar_smul_left_eq, polar_smul_right_eq, P.polar_ee, P.polar_ef, P.polar_fe, P.polar_ff,
          P'.polar_ee, P'.polar_ef, P'.polar_fe, P'.polar_ff, h.ee, h.ef, h.fe, h.ff, h1, h2, h3,
          h4]; try ring)

/-- vectors of two hyperbolic pairs orthogonal to those of two other pairs -/
theorem polar_quad4_quad4 {Pa Pb Pc Pd : HypPair Q} (hac : Pa.Orth Pc) (had : Pa.Orth Pd)
    (hbc : Pb.Orth Pc) (hbd : Pb.Orth Pd) (α β : K) (i j : Fin 4) :
    polar Q (quad4 Pa Pb α β i) (quad4 Pc Pd α β j) = 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [quad4, polar_add_left, polar_add_right, polar_sub_left, polar_sub_right,
      polar_smul_left_eq, polar_smul_right_eq, hac.ee, hac.ef, hac.fe, hac.ff, had.ee, had.ef,
      had.fe, had.ff, hbc.ee, hbc.ef, hbc.fe, hbc.ff, hbd.ee, hbd.ef, hbd.fe, hbd.ff]

theorem polar_quad4_of_orth {P P' : HypPair Q} {p : V} (he : polar Q P.e p = 0)
    (hf : polar Q P.f p = 0) (he' : polar Q P'.e p = 0) (hf' : polar Q P'.f p = 0) (α β : K)
    (i : Fin 4) : polar Q (quad4 P P' α β i) p = 0 := by
  fin_cases i <;>
    simp [quad4, polar_add_left, polar_sub_left, polar_smul_left_eq, he, hf, he', hf']

end Quad4

section Concrete

variable {K : Type} [Field K] {n h : ℕ} {b c s : K}

/-- the plane vector `(1, 0)` -/
@[expose] def pl1 (n : ℕ) (K : Type) [Field K] : Fin (n - 1) ⊕ Fin (n - 1) ⊕ Fin 2 → K :=
  Pi.single (Sum.inr (Sum.inr 0)) 1

/-- the plane vector orthogonal to `pl1` of norm `1` (given the scalar `s`) -/
@[expose] def pl2 (n : ℕ) (b : K) (s : K) : Fin (n - 1) ⊕ Fin (n - 1) ⊕ Fin 2 → K :=
  s • (Pi.single (Sum.inr (Sum.inr 1)) 1 - (b / 2) • pl1 n K)

theorem Q_pl1 : quadMinus n K b c (pl1 n K) = 1 := by
  rw [quadMinus_apply]; simp [pl1, Pi.single_apply]

theorem pl1_inl (i : Fin (n - 1)) : pl1 n K (Sum.inl i) = 0 := by simp [pl1, Pi.single_apply]
theorem pl1_inr_inl (i : Fin (n - 1)) : pl1 n K (Sum.inr (Sum.inl i)) = 0 := by
  simp [pl1, Pi.single_apply]
theorem pl2_inl (i : Fin (n - 1)) : pl2 n b s (Sum.inl i) = 0 := by
  simp [pl2, pl1, Pi.single_apply]
theorem pl2_inr_inl (i : Fin (n - 1)) : pl2 n b s (Sum.inr (Sum.inl i)) = 0 := by
  simp [pl2, pl1, Pi.single_apply]

theorem Q_pl2 (hs : s ^ 2 * (c - b ^ 2 / 4) = 1) (h2 : (2 : K) ≠ 0) :
    quadMinus n K b c (pl2 n b s) = 1 := by
  have h4 : (4 : K) ≠ 0 := by
    have := mul_ne_zero h2 h2
    rwa [show (2 : K) * 2 = 4 by norm_num] at this
  rw [quadMinus_apply]
  simp [pl2, pl1, Pi.single_apply]
  rw [← hs]; field_simp; ring

theorem polar_pl1_pl2 (h2 : (2 : K) ≠ 0) : polar (quadMinus n K b c) (pl2 n b s) (pl1 n K) = 0 := by
  have := polar_quadMinus_single_inr_inr_zero n K b c (pl2 n b s)
  rw [pl1]
  rw [this]
  simp [pl2, pl1, Pi.single_apply]
  field_simp
  ring

theorem polar_plane_e {p : Fin (n - 1) ⊕ Fin (n - 1) ⊕ Fin 2 → K}
    (h1 : ∀ i, p (Sum.inl i) = 0) (h2 : ∀ i, p (Sum.inr (Sum.inl i)) = 0) (i : Fin (n - 1)) :
    polar (quadMinus n K b c) p (minusPair K b c i).e = 0 := by
  rw [minusPair_e, polar_quadMinus_single_inl]; exact h2 i

theorem polar_plane_f {p : Fin (n - 1) ⊕ Fin (n - 1) ⊕ Fin 2 → K}
    (h1 : ∀ i, p (Sum.inl i) = 0) (h2 : ∀ i, p (Sum.inr (Sum.inl i)) = 0) (i : Fin (n - 1)) :
    polar (quadMinus n K b c) p (minusPair K b c i).f = 0 := by
  rw [minusPair_f, polar_quadMinus_single_inr_inl]; exact h1 i

end Concrete

section Fam

variable (K : Type) [Field K] (b c : K) {n h : ℕ} (hh : n - 1 = 2 * h)

/-- the hyperbolic pair `2j` -/
@[expose] def pA (j : Fin h) :
    HypPair (quadMinus n K b c) :=
  minusPair K b c ⟨2 * j, by have := j.isLt; omega⟩

/-- the hyperbolic pair `2j+1` -/
@[expose] def pB (j : Fin h) :
    HypPair (quadMinus n K b c) :=
  minusPair K b c ⟨2 * j + 1, by have := j.isLt; omega⟩

theorem orth_AB (j : Fin h) : (pA K b c hh j).Orth (pB K b c hh j) :=
  minusPair_orth fun e => by have := congrArg Fin.val e; simp at this

theorem orth_AA {j j' : Fin h} (hj : j ≠ j') : (pA K b c hh j).Orth (pA K b c hh j') :=
  minusPair_orth fun e => by
    have := congrArg Fin.val e; simp at this; exact hj (Fin.ext this)

theorem orth_AB' {j j' : Fin h} (hj : j ≠ j') : (pA K b c hh j).Orth (pB K b c hh j') :=
  minusPair_orth fun e => by
    have := congrArg Fin.val e; simp at this; omega

theorem orth_BA {j j' : Fin h} (hj : j ≠ j') : (pB K b c hh j).Orth (pA K b c hh j') :=
  minusPair_orth fun e => by
    have := congrArg Fin.val e; simp at this; omega

theorem orth_BB {j j' : Fin h} (hj : j ≠ j') : (pB K b c hh j).Orth (pB K b c hh j') :=
  minusPair_orth fun e => by
    have := congrArg Fin.val e; simp at this; exact hj (Fin.ext this)

/-- the orthonormal family -/
@[expose] noncomputable def uvec (α β s : K) :
    (Fin h × Fin 4) ⊕ Fin 2 → Fin (n - 1) ⊕ Fin (n - 1) ⊕ Fin 2 → K
  | Sum.inl (j, i) => quad4 (pA K b c hh j) (pB K b c hh j) α β i
  | Sum.inr i => ![pl1 n K, pl2 n b s] i

theorem Q_uvec {α β s : K} (hαβ : α ^ 2 + β ^ 2 = -1) (hs : s ^ 2 * (c - b ^ 2 / 4) = 1)
    (h2 : (2 : K) ≠ 0) (a : (Fin h × Fin 4) ⊕ Fin 2) :
    quadMinus n K b c (uvec K b c hh α β s a) = 1 := by
  rcases a with ⟨j, i⟩ | i
  · exact Q_quad4 (orth_AB K b c hh j) hαβ i
  · fin_cases i
    · exact Q_pl1
    · exact Q_pl2 hs h2

theorem polar_uvec {α β s : K} (hαβ : α ^ 2 + β ^ 2 = -1) (hs : s ^ 2 * (c - b ^ 2 / 4) = 1)
    (h2 : (2 : K) ≠ 0) (a a' : (Fin h × Fin 4) ⊕ Fin 2) :
    polar (quadMinus n K b c) (uvec K b c hh α β s a) (uvec K b c hh α β s a') =
      if a = a' then 2 else 0 := by
  have hplane : ∀ (p : Fin (n - 1) ⊕ Fin (n - 1) ⊕ Fin 2 → K), (∀ i, p (Sum.inl i) = 0) →
      (∀ i, p (Sum.inr (Sum.inl i)) = 0) → ∀ (j : Fin h) (i : Fin 4),
      polar (quadMinus n K b c) (quad4 (pA K b c hh j) (pB K b c hh j) α β i) p = 0 := by
    intro p h1 h2' j i
    refine polar_quad4_of_orth ?_ ?_ ?_ ?_ α β i <;> rw [polar_comm] <;>
      first | exact polar_plane_e h1 h2' _ | exact polar_plane_f h1 h2' _
  rcases a with ⟨j, i⟩ | i <;> rcases a' with ⟨j', i'⟩ | i'
  · by_cases hj : j = j'
    · subst hj
      rw [uvec, uvec, polar_quad4 (orth_AB K b c hh j) hαβ]
      simp
    · rw [uvec, uvec, polar_quad4_quad4 (orth_AA K b c hh hj) (orth_AB' K b c hh hj) (orth_BA K b c hh hj)
        (orth_BB K b c hh hj), if_neg]
      simp [hj]
  · rw [if_neg (by simp), uvec, uvec]
    fin_cases i'
    · exact hplane _ pl1_inl pl1_inr_inl j i
    · exact hplane _ pl2_inl pl2_inr_inl j i
  · rw [if_neg (by simp), uvec, uvec, polar_comm]
    fin_cases i
    · exact hplane _ pl1_inl pl1_inr_inl j' i'
    · exact hplane _ pl2_inl pl2_inr_inl j' i'
  · fin_cases i <;> fin_cases i'
    · simp only [uvec, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, if_true]
      rw [polar_self_eq_two_mul, Q_pl1, mul_one]
    · rw [if_neg (by simp)]
      simp only [uvec, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one,
        Matrix.cons_val_one, Matrix.head_cons]
      rw [polar_comm]; exact polar_pl1_pl2 h2
    · rw [if_neg (by simp)]
      simp only [uvec, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one,
        Matrix.cons_val_one, Matrix.head_cons]
      exact polar_pl1_pl2 h2
    · simp only [uvec, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero, if_true]
      rw [polar_self_eq_two_mul, Q_pl2 hs h2, mul_one]

end Fam

end NikolovSegal.Quasisimple.DStar.TypeO.MinusFrame
