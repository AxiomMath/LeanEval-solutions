module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7TraceNormalization
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Triangle235
public import Mathlib.Tactic.NoncommRing

@[expose] public section

namespace Submission.Section7ExceptionalFinite

open Matrix
open Submission.Section7TraceNormalization

universe u

noncomputable section

abbrev SL2 (K : Type u) [CommRing K] :=
  Matrix.SpecialLinearGroup (Fin 2) K

lemma sandwich_eq {R : Type u} [Ring R] (x y : R)
    (hy : y * y = -1) (hxy : (x * y) ^ 2 = -(x * y) - 1) :
    x * y * x = y - x := by
  calc
    x * y * x = -(x * y * x) * (y * y) := by rw [hy]; noncomm_ring
    _ = -((x * y) ^ 2) * y := by simp only [pow_two]; noncomm_ring
    _ = -(-(x * y) - 1) * y := by rw [hxy]
    _ = x * (y * y) + y := by noncomm_ring
    _ = y - x := by rw [hy]; noncomm_ring

lemma triple_sq_formula {R : Type u} [Ring R] (a b c : R)
    (ha : a * a = a - 1)
    (hb : b * b = -1) (hc : c * c = -1)
    (hab : (a * b) ^ 2 = -(a * b) - 1)
    (hac : (a * c) ^ 2 = -(a * c) - 1)
    (hbc : (b * c) ^ 2 = -(b * c) - 1) :
    (a * b * c) ^ 2 = 1 - a + a * b + b * c - a * b * c := by
  have haba : a * b * a = b - a := sandwich_eq a b hb hab
  have haca : a * c * a = c - a := sandwich_eq a c hc hac
  have hbcb : b * c * b = c - b := sandwich_eq b c hc hbc
  have hca : c * a = c - a * c - 1 := by
    calc
      c * a = (a - a * a) * c * a := by rw [ha]; noncomm_ring
      _ = (1 - a) * (a * c * a) := by noncomm_ring
      _ = (1 - a) * (c - a) := by rw [haca]
      _ = c - a * c - (a - a * a) := by noncomm_ring
      _ = c - a * c - 1 := by rw [ha]; noncomm_ring
  have hcb : c * b = -(b * c) - 1 := by
    calc
      c * b = -(b * b) * (c * b) := by rw [hb]; noncomm_ring
      _ = -b * (b * c * b) := by noncomm_ring
      _ = -b * (c - b) := by rw [hbcb]
      _ = -(b * c) + b * b := by noncomm_ring
      _ = -(b * c) - 1 := by rw [hb]; noncomm_ring
  have hcbc : c * b * c = b - c := by
    rw [hcb]
    calc
      (-(b * c) - 1) * c = -b * (c * c) - c := by noncomm_ring
      _ = b - c := by rw [hc]; noncomm_ring
  calc
    (a * b * c) ^ 2 = a * b * (c * a) * b * c := by
      simp only [pow_two]
      noncomm_ring
    _ = a * b * (c - a * c - 1) * b * c := by rw [hca]
    _ = a * (b * c * b) * c - (a * b * a) * c * b * c -
        a * (b * b) * c := by noncomm_ring
    _ = a * (c - b) * c - (b - a) * c * b * c -
        a * (-1) * c := by rw [hbcb, haba, hb]
    _ = (a * (c * c) - a * b * c) -
        ((b * c * b) * c - a * (c * b * c)) + a * c := by
      noncomm_ring
    _ = (a * (-1) - a * b * c) -
        ((c - b) * c - a * (b - c)) + a * c := by
      rw [hc, hbcb, hcbc]
    _ = -a - a * b * c -
        (c * c - b * c - a * b + a * c) + a * c := by noncomm_ring
    _ = 1 - a + a * b + b * c - a * b * c := by
      rw [hc]
      noncomm_ring

/-- Matrix form of the exceptional identity.  Its proof uses only the
Cayley--Hamilton relations of the six normalized short words. -/
theorem exceptional_key_identity
    {K : Type u} [Field K] [CharZero K]
    (A B C : SL2 K) (t : K)
    (htA : slTrace A = 1)
    (htB : slTrace B = 0)
    (htC : slTrace C = 0)
    (htAB : slTrace (A * B) = -1)
    (htAC : slTrace (A * C) = -1)
    (htBC : slTrace (B * C) = -1)
    (htABC : slTrace (A * B * C) = t)
    (hex : t ^ 2 + t - 1 = 0) :
    ((A * B * C : SL2 K) : Matrix (Fin 2) (Fin 2) K) =
      t • ((2 : K) • (1 : Matrix (Fin 2) (Fin 2) K) -
        (A : Matrix (Fin 2) (Fin 2) K) +
        ((A * B : SL2 K) : Matrix (Fin 2) (Fin 2) K) +
        ((B * C : SL2 K) : Matrix (Fin 2) (Fin 2) K)) := by
  let a : Matrix (Fin 2) (Fin 2) K := A
  let b : Matrix (Fin 2) (Fin 2) K := B
  let c : Matrix (Fin 2) (Fin 2) K := C
  let r : Matrix (Fin 2) (Fin 2) K := a * b * c
  have ha : a * a = a - 1 := by
    have h := Submission.FrickeTrace.sq_eq_trace_smul_sub_one a A.2
    change a.trace = 1 at htA
    rw [htA] at h
    simpa [pow_two] using h
  have hb : b * b = -1 := by
    have h := Submission.FrickeTrace.sq_eq_trace_smul_sub_one b B.2
    change b.trace = 0 at htB
    rw [htB] at h
    simpa [pow_two] using h
  have hc : c * c = -1 := by
    have h := Submission.FrickeTrace.sq_eq_trace_smul_sub_one c C.2
    change c.trace = 0 at htC
    rw [htC] at h
    simpa [pow_two] using h
  have hab : (a * b) ^ 2 = -(a * b) - 1 := by
    have h := Submission.FrickeTrace.sq_eq_trace_smul_sub_one
      (((A * B : SL2 K) : Matrix (Fin 2) (Fin 2) K)) (A * B).2
    change (a * b).trace = -1 at htAB
    change (a * b) ^ 2 = (a * b).trace • (a * b) - 1 at h
    rw [htAB] at h
    simpa using h
  have hac : (a * c) ^ 2 = -(a * c) - 1 := by
    have h := Submission.FrickeTrace.sq_eq_trace_smul_sub_one
      (((A * C : SL2 K) : Matrix (Fin 2) (Fin 2) K)) (A * C).2
    change (a * c).trace = -1 at htAC
    change (a * c) ^ 2 = (a * c).trace • (a * c) - 1 at h
    rw [htAC] at h
    simpa using h
  have hbc : (b * c) ^ 2 = -(b * c) - 1 := by
    have h := Submission.FrickeTrace.sq_eq_trace_smul_sub_one
      (((B * C : SL2 K) : Matrix (Fin 2) (Fin 2) K)) (B * C).2
    change (b * c).trace = -1 at htBC
    change (b * c) ^ 2 = (b * c).trace • (b * c) - 1 at h
    rw [htBC] at h
    simpa using h
  have hrFormula : r ^ 2 = 1 - a + a * b + b * c - r := by
    simpa [r] using triple_sq_formula a b c ha hb hc hab hac hbc
  have hrCH : r ^ 2 = t • r - 1 := by
    have h := Submission.FrickeTrace.sq_eq_trace_smul_sub_one
      (((A * B * C : SL2 K) : Matrix (Fin 2) (Fin 2) K)) (A * B * C).2
    change r.trace = t at htABC
    change r ^ 2 = r.trace • r - 1 at h
    rw [htABC] at h
    simpa using h
  have htunit : t * (t + 1) = 1 := by linear_combination hex
  change r = t • ((2 : K) • 1 - a + a * b + b * c)
  have hD : (t + 1) • r = (2 : K) • 1 - a + a * b + b * c := by
    rw [hrCH] at hrFormula
    calc
      (t + 1) • r = (t • r - 1) + 1 + r := by module
      _ = (1 - a + a * b + b * c - r) + 1 + r := by rw [hrFormula]
      _ = (2 : K) • 1 - a + a * b + b * c := by module
  calc
    r = (1 : K) • r := by rw [one_smul]
    _ = (t * (t + 1)) • r := by rw [htunit]
    _ = t • ((t + 1) • r) := by rw [smul_smul]
    _ = t • ((2 : K) • 1 - a + a * b + b * c) := by rw [hD]

/-- In the exceptional Fricke branch, the triple product is an explicit
linear combination of four short words. -/
theorem exceptional_triple_product_identity
    {K : Type u} [Field K] [CharZero K]
    (A B C : SL2 K)
    (htA : slTrace A = 1)
    (htB : slTrace B = 0)
    (htC : slTrace C = 0)
    (htAB : slTrace (A * B) = -1)
    (htAC : slTrace (A * C) = -1)
    (htBC : slTrace (B * C) = -1)
    (ht : let t := slTrace (A * B * C); t ^ 2 + t - 1 = 0) :
    let t := slTrace (A * B * C)
    (((A * B * C : SL2 K) : Matrix (Fin 2) (Fin 2) K)) =
      t • (((2 : K) • (1 : Matrix (Fin 2) (Fin 2) K)) -
        (A : Matrix (Fin 2) (Fin 2) K) +
        (((A * B : SL2 K) : Matrix (Fin 2) (Fin 2) K)) +
        (((B * C : SL2 K) : Matrix (Fin 2) (Fin 2) K))) := by
  dsimp only at ht ⊢
  exact exceptional_key_identity A B C (slTrace (A * B * C))
    htA htB htC htAB htAC htBC rfl ht

/-- Polarized Cayley--Hamilton for two-by-two matrices. -/
lemma fin_two_anticommutator {K : Type u} [CommRing K]
    (X Y : Matrix (Fin 2) (Fin 2) K) :
    X * Y + Y * X = X.trace • Y + Y.trace • X +
      ((X * Y).trace - X.trace * Y.trace) •
        (1 : Matrix (Fin 2) (Fin 2) K) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace_fin_two, Matrix.mul_apply] <;> ring

/-- The exceptional normalized triple admits the word expression which
recovers its first generator from `C` and the triple product. -/
theorem exceptional_word_identity
    {K : Type u} [Field K] [CharZero K]
    (A B C : SL2 K) (t : K)
    (htA : slTrace A = 1)
    (htB : slTrace B = 0)
    (htC : slTrace C = 0)
    (htAB : slTrace (A * B) = -1)
    (htAC : slTrace (A * C) = -1)
    (htBC : slTrace (B * C) = -1)
    (htABC : slTrace (A * B * C) = t)
    (hex : t ^ 2 + t - 1 = 0) :
    let R := A * B * C
    R⁻¹ * C * R ^ 2 * C = A := by
  dsimp only
  let a : Matrix (Fin 2) (Fin 2) K := A
  let b : Matrix (Fin 2) (Fin 2) K := B
  let c : Matrix (Fin 2) (Fin 2) K := C
  let r : Matrix (Fin 2) (Fin 2) K := a * b * c
  let d : Matrix (Fin 2) (Fin 2) K :=
    (2 : K) • 1 - a + a * b + b * c
  have hkey := exceptional_key_identity A B C t htA htB htC
    htAB htAC htBC htABC hex
  change r = t • d at hkey
  have htunit : t * (t + 1) = 1 := by linear_combination hex
  have hd : (t + 1) • r = d := by
    calc
      (t + 1) • r = (t + 1) • (t • d) := by rw [hkey]
      _ = ((t + 1) * t) • d := by rw [smul_smul]
      _ = d := by rw [mul_comm, htunit, one_smul]
  have ha : a * a = a - 1 := by
    have h := Submission.FrickeTrace.sq_eq_trace_smul_sub_one a A.2
    have htA' := htA
    change a.trace = 1 at htA'
    rw [htA'] at h
    simpa [pow_two] using h
  have hb : b * b = -1 := by
    have h := Submission.FrickeTrace.sq_eq_trace_smul_sub_one b B.2
    have htB' := htB
    change b.trace = 0 at htB'
    rw [htB'] at h
    simpa [pow_two] using h
  have hc : c * c = -1 := by
    have h := Submission.FrickeTrace.sq_eq_trace_smul_sub_one c C.2
    have htC' := htC
    change c.trace = 0 at htC'
    rw [htC'] at h
    simpa [pow_two] using h
  have hab : (a * b) ^ 2 = -(a * b) - 1 := by
    have h := Submission.FrickeTrace.sq_eq_trace_smul_sub_one
      (((A * B : SL2 K) : Matrix (Fin 2) (Fin 2) K)) (A * B).2
    have htAB' := htAB
    change (a * b).trace = -1 at htAB'
    change (a * b) ^ 2 = (a * b).trace • (a * b) - 1 at h
    rw [htAB'] at h
    simpa using h
  have haba : a * b * a = b - a := sandwich_eq a b hb hab
  have htCA : (c * a).trace = -1 := by
    rw [Matrix.trace_mul_comm]
    have htAC' := htAC
    change (a * c).trace = -1 at htAC'
    exact htAC'
  have htBCA : (b * c * a).trace = t := by
    calc
      (b * c * a).trace = (a * b * c).trace := Matrix.trace_mul_cycle b c a
      _ = t := by
        have htABC' := htABC
        change r.trace = t at htABC'
        exact htABC'
  have hanti : b * c * a + c * a * b = -b + t •
      (1 : Matrix (Fin 2) (Fin 2) K) := by
    have h := fin_two_anticommutator b (c * a)
    have htB' := htB
    change b.trace = 0 at htB'
    rw [htB', htCA] at h
    have htrace : (b * (c * a)).trace = t := by
      simpa only [mul_assoc] using htBCA
    rw [htrace] at h
    simpa only [zero_smul, neg_smul, one_smul, zero_mul, sub_zero,
      zero_add, mul_assoc] using h
  have hda : d * a = 1 + b + b * c * a := by
    calc
      d * a = (2 : K) • a - a * a + a * b * a + b * c * a := by
        dsimp only [d]
        simp only [add_mul, sub_mul, Matrix.smul_mul, one_mul]
      _ = 1 + b + b * c * a := by rw [ha, haba]; module
  have hdac : d * a + c * a * b =
      (t + 1) • (1 : Matrix (Fin 2) (Fin 2) K) := by
    calc
      d * a + c * a * b = 1 + b + (b * c * a + c * a * b) := by
        rw [hda]
        abel
      _ = 1 + b + (-b + t • (1 : Matrix (Fin 2) (Fin 2) K)) := by
        rw [hanti]
      _ = (t + 1) • (1 : Matrix (Fin 2) (Fin 2) K) := by module
  have hra : r * a + t • (c * a * b) = 1 := by
    calc
      r * a + t • (c * a * b) =
          t • (((t + 1) • r) * a + c * a * b) := by
        rw [Matrix.smul_mul, smul_add, smul_smul, htunit, one_smul]
      _ = t • (d * a + c * a * b) := by rw [hd]
      _ = t • ((t + 1) • (1 : Matrix (Fin 2) (Fin 2) K)) := by rw [hdac]
      _ = 1 := by rw [smul_smul, htunit, one_smul]
  have hr2 : r ^ 2 = t • r - 1 := by
    have h := Submission.FrickeTrace.sq_eq_trace_smul_sub_one
      (((A * B * C : SL2 K) : Matrix (Fin 2) (Fin 2) K)) (A * B * C).2
    have htABC' := htABC
    change r.trace = t at htABC'
    change r ^ 2 = r.trace • r - 1 at h
    rw [htABC'] at h
    simpa using h
  have hcrc : c * r * c = -(c * a * b) := by
    calc
      c * r * c = c * a * b * (c * c) := by
        dsimp only [r]
        noncomm_ring
      _ = -(c * a * b) := by rw [hc]; noncomm_ring
  have hcra : c * r ^ 2 * c = r * a := by
    calc
      c * r ^ 2 * c = c * (t • r - 1) * c := by rw [hr2]
      _ = t • (c * r * c) - c * c := by
        simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          mul_one]
      _ = 1 - t • (c * a * b) := by rw [hcrc, hc]; module
      _ = r * a := by rw [← hra]; module
  have hcraSL : C * (A * B * C) ^ 2 * C = (A * B * C) * A := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    change (c * r ^ 2 * c) i j = (r * a) i j
    rw [hcra]
  calc
    (A * B * C)⁻¹ * C * (A * B * C) ^ 2 * C =
        (A * B * C)⁻¹ * (C * (A * B * C) ^ 2 * C) := by group
    _ = (A * B * C)⁻¹ * ((A * B * C) * A) := by rw [hcraSL]
    _ = A := by group

abbrev PSL2 (K : Type u) [CommRing K] :=
  Matrix.ProjectiveSpecialLinearGroup (Fin 2) K

def projectivizationHom (K : Type u) [CommRing K] : SL2 K →* PSL2 K :=
  QuotientGroup.mk' (Subgroup.center (SL2 K))

lemma neg_one_mem_sl2_center {K : Type u} [CommRing K] :
    (-1 : SL2 K) ∈ Subgroup.center (SL2 K) := by
  rw [Subgroup.mem_center_iff]
  intro X
  simp

@[simp] lemma projectivization_neg_one {K : Type u} [CommRing K] :
    projectivizationHom K (-1 : SL2 K) = 1 := by
  exact (QuotientGroup.eq_one_iff (-1 : SL2 K)).2 neg_one_mem_sl2_center

@[simp] lemma projectivization_neg {K : Type u} [CommRing K]
    (A : SL2 K) : projectivizationHom K (-A) = projectivizationHom K A := by
  calc
    projectivizationHom K (-A) =
        projectivizationHom K ((-1 : SL2 K) * A) := by simp
    _ = projectivizationHom K (-1 : SL2 K) * projectivizationHom K A :=
      map_mul _ _ _
    _ = projectivizationHom K A := by simp

lemma projectivization_eq_of_sameProjectiveLift
    {K : Type u} [Field K] {A A' : SL2 K}
    (h : SameProjectiveLift A A') :
    projectivizationHom K A' = projectivizationHom K A := by
  rcases h with rfl | rfl
  · rfl
  · exact projectivization_neg A

lemma sl2_sq_eq_neg_one_of_trace_zero
    {K : Type u} [Field K] (X : SL2 K) (ht : slTrace X = 0) :
    X ^ 2 = -1 := by
  have h := Submission.FrickeTrace.sq_eq_trace_smul_sub_one
    (X : Matrix (Fin 2) (Fin 2) K) X.2
  change ((X : Matrix (Fin 2) (Fin 2) K).trace) = 0 at ht
  rw [ht] at h
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  have h' : ((X : Matrix (Fin 2) (Fin 2) K) ^ 2) =
      (-1 : Matrix (Fin 2) (Fin 2) K) := by simpa using h
  exact congrFun (congrFun h' i) j

lemma sl2_cube_eq_one_of_trace_neg_one
    {K : Type u} [Field K] (X : SL2 K) (ht : slTrace X = -1) :
    X ^ 3 = 1 := by
  let x : Matrix (Fin 2) (Fin 2) K := X
  have h2 := Submission.FrickeTrace.sq_eq_trace_smul_sub_one x X.2
  change x.trace = -1 at ht
  rw [ht] at h2
  have h2' : x ^ 2 = -x - 1 := by simpa using h2
  have h3 : x ^ 3 = 1 := by
    calc
      x ^ 3 = x ^ 2 * x := by rw [pow_succ]
      _ = (-x - 1) * x := by rw [h2']
      _ = -(x ^ 2) - x := by simp only [pow_two]; noncomm_ring
      _ = 1 := by rw [h2']; noncomm_ring
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  exact congrFun (congrFun h3 i) j

lemma sl2_pow_five_eq_one_of_exceptional_trace
    {K : Type u} [Field K] (X : SL2 K)
    (ht : slTrace X ^ 2 + slTrace X - 1 = 0) : X ^ 5 = 1 := by
  have h := Submission.FrickeTrace.pow_five_eq_one_of_trace_sq_add_trace_sub_one_eq_zero
    (X : Matrix (Fin 2) (Fin 2) K) X.2 ht
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  exact congrFun (congrFun h i) j

lemma cube_conjugate_of_sq_eq_one
    {G : Type u} [Group G] (p x : G)
    (hp : p ^ 2 = 1) (hx : x ^ 3 = 1) :
    (p * x * p) ^ 3 = 1 := by
  have hpp : p * p = 1 := by simpa only [pow_two] using hp
  have hpInv : p⁻¹ = p := inv_eq_of_mul_eq_one_right hpp
  calc
    (p * x * p) ^ 3 = (p * x * p⁻¹) ^ 3 := by rw [hpInv]
    _ = p * x ^ 3 * p⁻¹ := conj_pow
    _ = p * p⁻¹ := by rw [hx]; simp
    _ = 1 := mul_inv_cancel p

/-- Every exceptional normalized lift has finite generated projective
image.  More precisely, the subgroup generated by its three projective
classes is a quotient of the spherical `(2,3,5)` triangle group. -/
theorem finite_projective_closure_of_exceptional_normalized
    {K : Type u} [Field K] [CharZero K]
    (A B C : SL2 K) (t : K)
    (htA : slTrace A = 1)
    (htB : slTrace B = 0)
    (htC : slTrace C = 0)
    (htAB : slTrace (A * B) = -1)
    (htAC : slTrace (A * C) = -1)
    (htBC : slTrace (B * C) = -1)
    (htABC : slTrace (A * B * C) = t)
    (hex : t ^ 2 + t - 1 = 0) :
    Finite (Subgroup.closure
      ({projectivizationHom K A, projectivizationHom K B,
        projectivizationHom K C} : Set (PSL2 K))) := by
  let q : SL2 K →* PSL2 K := projectivizationHom K
  let x : PSL2 K := q A
  let y : PSL2 K := q B
  let z : PSL2 K := q C
  let S : Set (PSL2 K) := {x, y, z}
  let H : Subgroup (PSL2 K) := Subgroup.closure S
  have hxH : x ∈ H := Subgroup.subset_closure (by simp [S])
  have hyH : y ∈ H := Subgroup.subset_closure (by simp [S])
  have hzH : z ∈ H := Subgroup.subset_closure (by simp [S])
  let xH : H := ⟨x, hxH⟩
  let yH : H := ⟨y, hyH⟩
  let p : H := ⟨z, hzH⟩
  let r : H := xH * yH * p
  have hB2 : B ^ 2 = -1 := sl2_sq_eq_neg_one_of_trace_zero B htB
  have hC2 : C ^ 2 = -1 := sl2_sq_eq_neg_one_of_trace_zero C htC
  have hAB3 : (A * B) ^ 3 = 1 :=
    sl2_cube_eq_one_of_trace_neg_one (A * B) htAB
  have hR5 : (A * B * C) ^ 5 = 1 := by
    apply sl2_pow_five_eq_one_of_exceptional_trace
    simpa only [htABC] using hex
  have hz2 : z ^ 2 = 1 := by
    calc
      z ^ 2 = q (C ^ 2) := by rw [map_pow]
      _ = q (-1 : SL2 K) := by rw [hC2]
      _ = 1 := projectivization_neg_one
  have hxy3 : (x * y) ^ 3 = 1 := by
    calc
      (x * y) ^ 3 = q ((A * B) ^ 3) := by
        rw [map_pow, map_mul]
      _ = 1 := by rw [hAB3, map_one]
  have hr5ambient : (x * y * z) ^ 5 = 1 := by
    calc
      (x * y * z) ^ 5 = q ((A * B * C) ^ 5) := by
        rw [map_pow, map_mul, map_mul]
      _ = 1 := by rw [hR5, map_one]
  have hp : p ^ 2 = 1 := by
    apply Subtype.ext
    exact hz2
  have hr : r ^ 5 = 1 := by
    apply Subtype.ext
    exact hr5ambient
  have hpr : (p * r) ^ 3 = 1 := by
    apply Subtype.ext
    change (z * (x * y * z)) ^ 3 = 1
    calc
      (z * (x * y * z)) ^ 3 = (z * (x * y) * z) ^ 3 := by group
      _ = 1 := cube_conjugate_of_sq_eq_one z (x * y) hz2 hxy3
  let L : Subgroup H := Subgroup.closure ({p, r} : Set H)
  have hpL : p ∈ L := Subgroup.subset_closure (by simp [L])
  have hrL : r ∈ L := Subgroup.subset_closure (by simp [L])
  have hwordSL := exceptional_word_identity A B C t htA htB htC
    htAB htAC htBC htABC hex
  have hwordAmbient := congrArg q hwordSL
  have hxword : xH = r⁻¹ * p * r ^ 2 * p := by
    apply Subtype.ext
    change x = (x * y * z)⁻¹ * z * (x * y * z) ^ 2 * z
    simpa only [x, y, z, q, map_mul, map_inv, map_pow] using hwordAmbient.symm
  have hxL : xH ∈ L := by
    rw [hxword]
    exact L.mul_mem (L.mul_mem (L.mul_mem (L.inv_mem hrL) hpL)
      (L.pow_mem hrL 2)) hpL
  have hyword : yH = xH⁻¹ * r * p⁻¹ := by
    dsimp only [r]
    group
  have hyL : yH ∈ L := by
    rw [hyword]
    exact L.mul_mem (L.mul_mem (L.inv_mem hxL) hrL) (L.inv_mem hpL)
  have hgen : Subgroup.closure ({p, r} : Set H) = ⊤ := by
    change L = ⊤
    apply top_unique
    intro g hg
    refine Subgroup.closure_induction (p := fun w hw ↦
      (⟨w, hw⟩ : H) ∈ L) ?_ L.one_mem ?_ ?_ g.property
    · intro w hw
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl
      · simpa only [xH] using hxL
      · simpa only [yH] using hyL
      · simpa only [p] using hpL
    · intro w v hw hv hwL hvL
      exact L.mul_mem hwL hvL
    · intro w hw hwL
      exact L.inv_mem hwL
  change Finite H
  exact Submission.Triangle235.finite_of_pair_generates_of_orders_two_three_five
    hp hr hpr hgen

/-- An infinite projective image cannot lie on the exceptional Fricke
component. -/
theorem exceptional_polynomial_ne_zero_of_infinite_projective_closure
    {K : Type u} [Field K] [CharZero K]
    (A B C : SL2 K) (t : K)
    (htA : slTrace A = 1)
    (htB : slTrace B = 0)
    (htC : slTrace C = 0)
    (htAB : slTrace (A * B) = -1)
    (htAC : slTrace (A * C) = -1)
    (htBC : slTrace (B * C) = -1)
    (htABC : slTrace (A * B * C) = t)
    [Infinite (Subgroup.closure
      ({projectivizationHom K A, projectivizationHom K B,
        projectivizationHom K C} : Set (PSL2 K)))] :
    t ^ 2 + t - 1 ≠ 0 := by
  intro hex
  letI : Finite (Subgroup.closure
      ({projectivizationHom K A, projectivizationHom K B,
        projectivizationHom K C} : Set (PSL2 K))) :=
    finite_projective_closure_of_exceptional_normalized A B C t
      htA htB htC htAB htAC htBC htABC hex
  exact @not_finite
    (Subgroup.closure
      ({projectivizationHom K A, projectivizationHom K B,
        projectivizationHom K C} : Set (PSL2 K))) inferInstance inferInstance

lemma normalized_exceptional_fricke
    {K : Type u} [Field K]
    (A B C : SL2 K)
    (htA : slTrace A = 1)
    (htB : slTrace B = 0)
    (htC : slTrace C = 0)
    (htAB : slTrace (A * B) = -1)
    (htAC : slTrace (A * C) = -1)
    (htBC : slTrace (B * C) = -1) :
    let t := slTrace (A * B * C)
    t ^ 2 + t - 1 = 0 := by
  dsimp only
  have h := Submission.FrickeTrace.fricke_trace
    (A : Matrix (Fin 2) (Fin 2) K)
    (B : Matrix (Fin 2) (Fin 2) K)
    (C : Matrix (Fin 2) (Fin 2) K) A.2 B.2 C.2
  dsimp only at h
  have htAB' : (((A : Matrix (Fin 2) (Fin 2) K) * B).trace) = -1 := by
    simpa only [slTrace, Matrix.SpecialLinearGroup.coe_mul] using htAB
  have htAC' : (((A : Matrix (Fin 2) (Fin 2) K) * C).trace) = -1 := by
    simpa only [slTrace, Matrix.SpecialLinearGroup.coe_mul] using htAC
  have htBC' : (((B : Matrix (Fin 2) (Fin 2) K) * C).trace) = -1 := by
    simpa only [slTrace, Matrix.SpecialLinearGroup.coe_mul] using htBC
  change ((A : Matrix (Fin 2) (Fin 2) K).trace) = 1 at htA
  change ((B : Matrix (Fin 2) (Fin 2) K).trace) = 0 at htB
  change ((C : Matrix (Fin 2) (Fin 2) K).trace) = 0 at htC
  rw [htA, htB, htC, htAB', htAC', htBC'] at h
  ring_nf at h
  have h' :
      (((A : Matrix (Fin 2) (Fin 2) K) * B * C).trace) ^ 2 +
        (((A : Matrix (Fin 2) (Fin 2) K) * B * C).trace) - 1 = 0 := by
    linear_combination h
  simpa only [slTrace, Matrix.SpecialLinearGroup.coe_mul] using h'

/-- For an infinite projective image, normalization preserves the three
projective classes and leaves only the Eisenstein component of Fricke's
quadratic. -/
theorem exists_normalized_lifts_with_eisenstein_of_infinite_projective_closure
    {K : Type u} [Field K] [CharZero K]
    (A B C : SL2 K)
    (h : ProjectiveRelatorCertificate A B C)
    [Infinite (Subgroup.closure
      ({projectivizationHom K A, projectivizationHom K B,
        projectivizationHom K C} : Set (PSL2 K)))] :
    ∃ A' B' C' : SL2 K,
      SameProjectiveLift A A' ∧ SameProjectiveLift B B' ∧
      SameProjectiveLift C C' ∧
      slTrace A' = 1 ∧ slTrace B' = 0 ∧ slTrace C' = 0 ∧
      slTrace (A' * B') = -1 ∧ slTrace (A' * C') = -1 ∧
      slTrace (B' * C') = 1 ∧
      let t := slTrace (A' * B' * C')
      t ^ 2 - t + 1 = 0 := by
  obtain ⟨A', B', C', hsameA, hsameB, hsameC, htA, htB, htC,
    htAB, htAC, htBC⟩ :=
    exists_normalized_lifts_of_projectiveRelators A B C h
  have hprojA : projectivizationHom K A' = projectivizationHom K A :=
    projectivization_eq_of_sameProjectiveLift hsameA
  have hprojB : projectivizationHom K B' = projectivizationHom K B :=
    projectivization_eq_of_sameProjectiveLift hsameB
  have hprojC : projectivizationHom K C' = projectivizationHom K C :=
    projectivization_eq_of_sameProjectiveLift hsameC
  have hclosure :
      Subgroup.closure
        ({projectivizationHom K A', projectivizationHom K B',
          projectivizationHom K C'} : Set (PSL2 K)) =
      Subgroup.closure
        ({projectivizationHom K A, projectivizationHom K B,
          projectivizationHom K C} : Set (PSL2 K)) := by
    rw [hprojA, hprojB, hprojC]
  letI : Infinite (Subgroup.closure
      ({projectivizationHom K A', projectivizationHom K B',
        projectivizationHom K C'} : Set (PSL2 K))) := by
    rw [hclosure]
    infer_instance
  rcases htBC with htBC | htBC
  · refine ⟨A', B', C', hsameA, hsameB, hsameC, htA, htB, htC,
      htAB, htAC, htBC, ?_⟩
    exact Submission.FrickeTrace.fricke_trace_section7
      (A' : Matrix (Fin 2) (Fin 2) K)
      (B' : Matrix (Fin 2) (Fin 2) K)
      (C' : Matrix (Fin 2) (Fin 2) K)
      A'.2 B'.2 C'.2 htA htB htC
      (by simpa only [slTrace, Matrix.SpecialLinearGroup.coe_mul] using htAB)
      (by simpa only [slTrace, Matrix.SpecialLinearGroup.coe_mul] using htAC)
      (by simpa only [slTrace, Matrix.SpecialLinearGroup.coe_mul] using htBC)
  · have hex := normalized_exceptional_fricke A' B' C'
      htA htB htC htAB htAC htBC
    have hne := exceptional_polynomial_ne_zero_of_infinite_projective_closure
      A' B' C' (slTrace (A' * B' * C')) htA htB htC htAB htAC htBC rfl
    exact (hne hex).elim

end

end Submission.Section7ExceptionalFinite
