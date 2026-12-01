module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Mul

public section

namespace CFSG.Applications.LeanEval.FiveTransitive.Siegel

open Finset

section Fibers

variable {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Fintype V]
  [DecidableEq K]

/-- All fibres of a surjective linear functional have the same size `|V|/|K|`. -/
theorem card_fiber_mul (ℓ : V →ₗ[K] K) (hℓ : Function.Surjective ℓ) (c : K) :
    Fintype.card {y // ℓ y = c} * Fintype.card K = Fintype.card V := by
  classical
  have hfib : ∀ c c' : K, Fintype.card {y // ℓ y = c} = Fintype.card {y // ℓ y = c'} := by
    intro c c'
    obtain ⟨z, hz⟩ := hℓ c
    obtain ⟨z', hz'⟩ := hℓ c'
    refine Fintype.card_congr
      { toFun := fun y => ⟨y.1 + (z' - z), by simp [map_add, map_sub, y.2, hz, hz']⟩
        invFun := fun y => ⟨y.1 - (z' - z), by simp [map_sub, y.2, hz, hz']⟩
        left_inv := fun y => by ext; simp
        right_inv := fun y => by ext; simp }
  have h1 : Fintype.card V = ∑ c' : K, Fintype.card {y // ℓ y = c'} := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv ℓ).symm
  rw [h1, Finset.sum_congr rfl (fun c' _ => hfib c' c)]
  simp [mul_comm]

end Fibers

section Zeros

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
  {J R : Type*} [Fintype J] [DecidableEq J] [Fintype R]

/-- The dot-product functional `y ↦ x ⬝ y` as a linear map. -/
@[expose] def dotL (x : J → K) : (J → K) →ₗ[K] K where
  toFun y := x ⬝ᵥ y
  map_add' y z := dotProduct_add x y z
  map_smul' c y := by simp [dotProduct_smul]

theorem dotL_surj {x : J → K} (hx : x ≠ 0) : Function.Surjective (dotL x) := by
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
    by_contra h; push Not at h; exact hx (funext h)
  intro c
  refine ⟨Pi.single j (c / x j), ?_⟩
  simp only [dotL, LinearMap.coe_mk, AddHom.coe_mk, dotProduct_single]
  field_simp

theorem card_dot_fiber {x : J → K} (hx : x ≠ 0) (c : K) :
    Fintype.card {y : J → K // x ⬝ᵥ y = c} * Fintype.card K = Fintype.card K ^ Fintype.card J := by
  have := card_fiber_mul (dotL x) (dotL_surj hx) c
  rw [Fintype.card_fun] at this
  convert this
  rfl

theorem card_dot_fiber_zero (c : K) :
    Fintype.card {y : J → K // (0 : J → K) ⬝ᵥ y = c} =
      if c = 0 then Fintype.card K ^ Fintype.card J else 0 := by
  by_cases hc : c = 0
  · subst hc; simp [Fintype.card_fun]
  · have : IsEmpty {y : J → K // (0 : J → K) ⬝ᵥ y = c} :=
      ⟨fun y => hc (by simpa using y.2.symm)⟩
    rw [if_neg hc]; exact Fintype.card_eq_zero

/-- Number of zeros of `x ⬝ y + N w` on `(J → K) × (J → K) × R`, multiplied by `|K|`. -/
theorem card_zeros_hyp (N : R → K) :
    Fintype.card {v : (J → K) × (J → K) × R // v.1 ⬝ᵥ v.2.1 + N v.2.2 = 0} * Fintype.card K =
      Fintype.card {w // N w = 0} * Fintype.card K ^ (Fintype.card J + 1) +
        Fintype.card R * (Fintype.card K ^ Fintype.card J - 1) * Fintype.card K ^ Fintype.card J := by
  classical
  have h1 : Fintype.card {v : (J → K) × (J → K) × R // v.1 ⬝ᵥ v.2.1 + N v.2.2 = 0} =
      ∑ x : J → K, ∑ w : R, Fintype.card {y : J → K // x ⬝ᵥ y = - N w} := by
    rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Fintype.card_subtype, Finset.card_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp [add_eq_zero_iff_eq_neg]
  rw [h1, Finset.sum_mul]
  have h2 : ∀ x : J → K, (∑ w : R, Fintype.card {y : J → K // x ⬝ᵥ y = - N w}) * Fintype.card K =
      if x = 0 then Fintype.card {w // N w = 0} * Fintype.card K ^ (Fintype.card J + 1)
      else Fintype.card R * Fintype.card K ^ Fintype.card J := by
    intro x
    by_cases hx : x = 0
    · subst hx
      simp only [if_true, card_dot_fiber_zero, neg_eq_zero]
      have e1 : (∑ w : R, if N w = 0 then Fintype.card K ^ Fintype.card J else 0) =
          Fintype.card {w // N w = 0} * Fintype.card K ^ Fintype.card J := by
        rw [Fintype.card_subtype, Finset.card_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun w _ => ?_
        split_ifs <;> simp
      rw [e1]; ring
    · simp only [hx, if_false]
      have e2 : ∀ w : R, Fintype.card {y : J → K // x ⬝ᵥ y = - N w} * Fintype.card K =
          Fintype.card K ^ Fintype.card J := fun w => card_dot_fiber hx _
      rw [Finset.sum_mul, Finset.sum_congr rfl fun w _ => e2 w]
      simp
  rw [Finset.sum_congr rfl fun x _ => h2 x]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
  have c0 : (Finset.univ.filter fun x : J → K => x = 0).card = 1 := by
    rw [Finset.filter_eq' Finset.univ (0 : J → K)]; simp
  have c1 : (Finset.univ.filter fun x : J → K => ¬ x = 0).card =
      Fintype.card K ^ Fintype.card J - 1 := by
    rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_univ,
      c0, Fintype.card_fun]
  rw [c0, c1, smul_eq_mul, smul_eq_mul]; ring

end Zeros

section Pairs

open QuadraticMap in
theorem polar_self_aux {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} {u : V} (h : Q u = 0) : polar Q u u = 0 := by
  rw [QuadraticMap.polar_self, h, smul_zero]

variable {K V : Type*} [Field K] [Fintype K] [DecidableEq K] [AddCommGroup V] [Module K V]
  [Fintype V]

/-- `|V| ≤ |T| · |ker f|`. -/
theorem card_le_card_ker_mul {T : Type*} [Fintype T] [DecidableEq T] [AddCommGroup T] [Module K T]
    (f : V →ₗ[K] T) :
    Fintype.card V ≤ Fintype.card T * Fintype.card {u // f u = 0} := by
  classical
  have h1 : Fintype.card V = ∑ t : T, Fintype.card {y // f y = t} := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv f).symm
  rw [h1]
  calc ∑ t : T, Fintype.card {y // f y = t} ≤ ∑ _t : T, Fintype.card {u // f u = 0} := by
        refine Finset.sum_le_sum fun t _ => ?_
        by_cases hne : Nonempty {y // f y = t}
        · obtain ⟨⟨y0, hy0⟩⟩ := hne
          refine Fintype.card_le_of_injective
            (fun y => (⟨y.1 - y0, by simp [map_sub, y.2, hy0]⟩ : {u // f u = 0})) ?_
          intro y z h
          ext; simpa using congrArg Subtype.val h
        · rw [not_nonempty_iff] at hne
          simp [Fintype.card_eq_zero]
    _ = _ := by simp

open QuadraticMap in
/-- A hyperbolic partner of a singular vector. -/
theorem exists_partner (Q : QuadraticForm K V) (hnd : ∀ a : V, a ≠ 0 → ∃ x, polar Q a x ≠ 0)
    {a : V} (ha : a ≠ 0) (hQa : Q a = 0) :
    ∃ d : V, Q d = 0 ∧ polar Q a d = 1 := by
  obtain ⟨x, hx⟩ := hnd a ha
  obtain ⟨a1, h1⟩ : ∃ a1 : V, polar Q a a1 = 1 :=
    ⟨(polar Q a x)⁻¹ • x, by rw [QuadraticMap.polar_smul_right, smul_eq_mul, inv_mul_cancel₀ hx]⟩
  refine ⟨a1 - Q a1 • a, ?_, ?_⟩
  · rw [sub_eq_add_neg, ← neg_smul, QuadraticMap.map_add Q, QuadraticMap.map_smul, hQa,
      QuadraticMap.polar_smul_right, QuadraticMap.polar_comm Q a1, h1]
    simp
  · rw [QuadraticMap.polar_sub_right, QuadraticMap.polar_smul_right, polar_self_aux hQa, h1]
    simp

open QuadraticMap in
/-- For a singular `a ≠ 0`, the singular vectors orthogonal to `a`, together with `(q-1)·w0`
further singular vectors, fit inside the zero set of `Q` (when `|V| = w0 q²`). -/
theorem card_orth_sing_add_le [DecidableEq V] (Q : QuadraticForm K V)
    (hnd : ∀ a : V, a ≠ 0 → ∃ x, polar Q a x ≠ 0)
    {a : V} (ha : a ≠ 0) (hQa : Q a = 0) (w0 : ℕ)
    (hw : Fintype.card V = w0 * Fintype.card K ^ 2) :
    Fintype.card {b // Q b = 0 ∧ polar Q a b = 0} + (Fintype.card K - 1) * w0 ≤
      Fintype.card {v // Q v = 0} := by
  classical
  obtain ⟨d, hQd, had⟩ := exists_partner Q hnd ha hQa
  have hda : polar Q d a = 1 := by rw [QuadraticMap.polar_comm]; exact had
  have haa : polar Q a a = 0 := polar_self_aux hQa
  -- the subspace W
  let f : V →ₗ[K] K × K := (polarBilin Q a).prod (polarBilin Q d)
  have hf : ∀ u, f u = (polar Q a u, polar Q d u) := fun u => rfl
  have hWV : w0 ≤ Fintype.card {u // f u = 0} := by
    have h := card_le_card_ker_mul f
    rw [Fintype.card_prod, hw, _root_.sq] at h
    have hq : 0 < Fintype.card K * Fintype.card K := Nat.mul_pos Fintype.card_pos Fintype.card_pos
    nlinarith
  have hdd : polar Q d d = 0 := polar_self_aux hQd
  have hfu : ∀ u, f u = 0 → polar Q a u = 0 ∧ polar Q d u = 0 := fun u hu => by
    have := congrArg Prod.fst hu; have h2 := congrArg Prod.snd hu
    exact ⟨this, h2⟩
  have key : ∀ u, f u = 0 → Q (d - Q u • a + u) = 0 ∧ polar Q a (d - Q u • a + u) = 1 := by
    intro u hu
    obtain ⟨h1, h2⟩ := hfu u hu
    constructor
    · rw [sub_eq_add_neg, ← neg_smul, QuadraticMap.map_add Q, QuadraticMap.map_add Q,
        QuadraticMap.map_smul, hQa, QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left,
        QuadraticMap.polar_smul_right, hQd, hda, h2, h1]
      simp
    · rw [QuadraticMap.polar_add_right, QuadraticMap.polar_sub_right, QuadraticMap.polar_smul_right,
        haa, had, h1]; simp
  have hinj : ∀ y : K, y ≠ 0 → w0 ≤ Fintype.card {b // Q b = 0 ∧ polar Q a b = y} := by
    intro y hy
    refine hWV.trans (Fintype.card_le_of_injective
      (fun u => (⟨y • (d - Q u.1 • a + u.1), ?_, ?_⟩ :
        {b // Q b = 0 ∧ polar Q a b = y})) ?_)
    · rw [QuadraticMap.map_smul, (key u.1 u.2).1]; simp
    · rw [QuadraticMap.polar_smul_right, (key u.1 u.2).2]; simp
    · intro u u' h
      have h1 := smul_right_injective V hy (congrArg Subtype.val h)
      have h2 : polar Q d (d - Q u.1 • a + u.1) = - Q u.1 := by
        rw [QuadraticMap.polar_add_right, QuadraticMap.polar_sub_right, QuadraticMap.polar_smul_right,
          hdd, hda, (hfu u.1 u.2).2]; simp
      have h3 : polar Q d (d - Q u'.1 • a + u'.1) = - Q u'.1 := by
        rw [QuadraticMap.polar_add_right, QuadraticMap.polar_sub_right, QuadraticMap.polar_smul_right,
          hdd, hda, (hfu u'.1 u'.2).2]; simp
      have h4 : Q u.1 = Q u'.1 := by
        have := h2.symm.trans ((congrArg (polar Q d) h1).trans h3); exact neg_inj.mp this
      apply Subtype.ext
      rw [h4] at h1
      simpa using h1
  have hZ : Fintype.card {v // Q v = 0} =
      ∑ y : K, Fintype.card {b // Q b = 0 ∧ polar Q a b = y} := by
    simp only [Fintype.card_subtype]
    rw [Finset.card_eq_sum_card_fiberwise (f := fun b => polar Q a b) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.filter_filter]
  rw [hZ, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))]
  have hsum : (Fintype.card K - 1) * w0 ≤
      ∑ y ∈ Finset.univ.erase (0 : K), Fintype.card {b // Q b = 0 ∧ polar Q a b = y} := by
    calc (Fintype.card K - 1) * w0 = ∑ _y ∈ Finset.univ.erase (0 : K), w0 := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun y hy => hinj y (Finset.ne_of_mem_erase hy)
  omega

open QuadraticMap in
/-- Counting pairs of orthogonal singular vectors with `a ≠ 0`. -/
theorem card_pairs_add_le [DecidableEq V] (Q : QuadraticForm K V)
    (hnd : ∀ a : V, a ≠ 0 → ∃ x, polar Q a x ≠ 0) (w0 : ℕ)
    (hw : Fintype.card V = w0 * Fintype.card K ^ 2) :
    Fintype.card {p : V × V // p.1 ≠ 0 ∧ Q p.1 = 0 ∧ Q p.2 = 0 ∧ polar Q p.1 p.2 = 0} +
      (Fintype.card {v // Q v = 0} - 1) * ((Fintype.card K - 1) * w0) ≤
      (Fintype.card {v // Q v = 0} - 1) * Fintype.card {v // Q v = 0} := by
  classical
  set S : Finset V := Finset.univ.filter fun a => a ≠ 0 ∧ Q a = 0 with hS
  have hSc : S.card + 1 = Fintype.card {v // Q v = 0} := by
    rw [Fintype.card_subtype]
    have : Finset.univ.filter (fun v : V => Q v = 0) =
        insert 0 S := by
      ext v; simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hv : v = 0
      · subst hv; simp
      · simp [hv]
    rw [this, Finset.card_insert_of_notMem (by simp [hS])]
  have hP : Fintype.card {p : V × V // p.1 ≠ 0 ∧ Q p.1 = 0 ∧ Q p.2 = 0 ∧ polar Q p.1 p.2 = 0} =
      ∑ a ∈ S, Fintype.card {b // Q b = 0 ∧ polar Q a b = 0} := by
    rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : V => a ≠ 0 ∧ Q a = 0)]
    have h0 : ∑ a ∈ Finset.univ.filter (fun a : V => ¬ (a ≠ 0 ∧ Q a = 0)),
        ∑ b : V, (if a ≠ 0 ∧ Q a = 0 ∧ Q b = 0 ∧ polar Q a b = 0 then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b _ => ?_
      have := (Finset.mem_filter.mp ha).2
      rw [if_neg]; tauto
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun a ha => ?_
    have haS := (Finset.mem_filter.mp ha).2
    rw [Fintype.card_subtype, Finset.card_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [haS.1, haS.2, and_assoc]
  have hbound : ∀ a ∈ S, Fintype.card {b // Q b = 0 ∧ polar Q a b = 0} + (Fintype.card K - 1) * w0 ≤
      Fintype.card {v // Q v = 0} := fun a ha => by
    have := (Finset.mem_filter.mp ha).2
    exact card_orth_sing_add_le Q hnd this.1 this.2 w0 hw
  have hsum : ∑ a ∈ S, (Fintype.card {b // Q b = 0 ∧ polar Q a b = 0} +
      (Fintype.card K - 1) * w0) ≤ ∑ _a ∈ S, Fintype.card {v // Q v = 0} :=
    Finset.sum_le_sum hbound
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul] at hsum
  rw [hP, ← hSc]
  simp only [Nat.add_sub_cancel]
  rw [← hSc] at hsum
  nlinarith

end Pairs

end CFSG.Applications.LeanEval.FiveTransitive.Siegel
