module

public import CFSG.LieType.Universal.SpinOmega.Reflections
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# `δ*`, type ²D, `n` odd: reflection words (node `qs-dstar-typeO-minus-z4`)

Abstract lemmas: products of reflections in pairwise orthogonal vectors.
-/

public section

namespace NikolovSegal.Quasisimple.DStar.TypeO.MinusRefl

open CFSG.ClassicalGroups.Orthogonal CFSG.LieType.Universal.Spin QuadraticMap
open scoped commutatorElement

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}

theorem polar_sum_eq_zero {u : V} (L : List V) (c : V → K) (h : ∀ w ∈ L, polar Q u w = 0) :
    polar Q u (L.map fun w => c w • w).sum = 0 := by
  induction L with
  | nil => simp
  | cons w L ih =>
    rw [List.map_cons, List.sum_cons, polar_add_right, polar_smul_right_eq,
      h w (by simp), ih fun w' hw' => h w' (List.mem_cons_of_mem _ hw')]
    ring

theorem prod_reflect_apply (L : List V) (hL : ∀ u ∈ L, Q u ≠ 0)
    (hp : L.Pairwise fun u w => polar Q u w = 0) (v : V) :
    (L.map (reflect Q)).prod v = v - (L.map fun u => (polar Q u v / Q u) • u).sum := by
  induction L generalizing v with
  | nil => simp
  | cons u L ih =>
    rw [List.pairwise_cons] at hp
    have hL' : ∀ w ∈ L, Q w ≠ 0 := fun w hw => hL w (List.mem_cons_of_mem _ hw)
    have hs := polar_sum_eq_zero (Q := Q) (u := u) L (fun w => polar Q w v / Q w) hp.1
    rw [List.map_cons, List.prod_cons, LinearEquiv.mul_apply, ih hL' hp.2,
      reflect_apply (hL u (by simp)), List.map_cons, List.sum_cons, polar_sub_right, hs,
      sub_zero]
    simp only [sub_sub, smul_sub]
    abel_nf

theorem commute_reflect_of_polar_eq_zero {u w : V} (h : polar Q u w = 0) :
    Commute (reflect Q u) (reflect Q w) := by
  have hg := reflect_mem_orthogonalGroup Q w
  have h1 := reflect_conj hg u
  rw [reflect_apply_of_polar_eq_zero (by rw [polar_comm]; exact h)] at h1
  exact (mul_inv_eq_iff_eq_mul.1 h1).symm

theorem prod_reflect_mul_self (L : List V) (hp : L.Pairwise fun u w => polar Q u w = 0) :
    (L.map (reflect Q)).prod * (L.map (reflect Q)).prod = 1 := by
  induction L with
  | nil => simp
  | cons u L ih =>
    rw [List.pairwise_cons] at hp
    have hc : Commute (reflect Q u) (L.map (reflect Q)).prod := by
      apply Commute.list_prod_right
      intro g hg
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hg
      exact commute_reflect_of_polar_eq_zero (hp.1 w hw)
    rw [List.map_cons, List.prod_cons, mul_assoc, ← mul_assoc (L.map (reflect Q)).prod,
      ← hc.eq, mul_assoc, ← mul_assoc (reflect Q u), reflect_mul_self, one_mul, ih hp.2]

variable [FiniteDimensional K V]

theorem two_smul_eq_sum {κ : Type*} [Fintype κ] [DecidableEq κ] (h2 : (2 : K) ≠ 0)
    (hdim : Module.finrank K V = 2 * Fintype.card κ) (x y : κ → V)
    (hx : ∀ k, Q (x k) = 1) (hy : ∀ k, Q (y k) = 1)
    (hxx : ∀ k l, k ≠ l → polar Q (x k) (x l) = 0)
    (hyy : ∀ k l, k ≠ l → polar Q (y k) (y l) = 0) (hxy : ∀ k l, polar Q (x k) (y l) = 0)
    (v : V) : (2 : K) • v = ∑ k, (polar Q (x k) v • x k + polar Q (y k) v • y k) := by
  set u : κ ⊕ κ → V := Sum.elim x y with hu_def
  have hu : ∀ i j, polar Q (u i) (u j) = if i = j then 2 else 0 := by
    rintro (k | k) (l | l)
    · by_cases h : k = l
      · subst h; simp [hu_def, polar_self_eq_two_mul, hx]
      · simp [hu_def, hxx k l h, h]
    · simp [hu_def, hxy]
    · simp [hu_def, polar_comm Q (y k), hxy]
    · by_cases h : k = l
      · subst h; simp [hu_def, polar_self_eq_two_mul, hy]
      · simp [hu_def, hyy k l h, h]
  have hli : LinearIndependent K u := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have := congrArg (polar Q (u i)) hg
    have h' : polar Q (u i) (∑ j, g j • u j) = ∑ j, g j * polar Q (u i) (u j) := by
      have := map_sum (polarBilin Q (u i)) (fun j => g j • u j) Finset.univ
      simpa [polar_smul_right_eq] using this
    rw [h'] at this
    simp only [hu, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
    rw [show polar Q (u i) 0 = 0 by simp] at this
    exact (mul_eq_zero.1 (by simpa using this)).resolve_right h2
  have hcard : Fintype.card (κ ⊕ κ) = Module.finrank K V := by
    rw [hdim, Fintype.card_sum]; ring
  have hspan := hli.span_eq_top_of_card_eq_finrank' hcard
  have hv : v ∈ Submodule.span K (Set.range u) := by rw [hspan]; trivial
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hv
  have hpg : ∀ j, polar Q (u j) v = 2 * g j := by
    intro j
    rw [← hg]
    have := map_sum (polarBilin Q (u j)) (fun i => g i • u i) Finset.univ
    have h' : polar Q (u j) (∑ i, g i • u i) = ∑ i, g i * polar Q (u j) (u i) := by
      simpa [polar_smul_right_eq] using this
    rw [h']
    simp [hu, mul_comm]
  have : (2 : K) • v = ∑ i, polar Q (u i) v • u i := by
    calc (2 : K) • v = ∑ i, ((2 : K) * g i) • u i := by
          conv_lhs => rw [← hg]
          rw [Finset.smul_sum]
          simp only [smul_smul]
      _ = ∑ i, polar Q (u i) v • u i := by simp only [hpg]
  rw [this, Fintype.sum_sum_type]
  simp [hu_def, Finset.sum_add_distrib]

section Fam

variable {κ : Type*} [Fintype κ]

/-- product of the reflections in a family -/
@[expose] noncomputable def rprod (Q : QuadraticForm K V) (z : κ → V) : V ≃ₗ[K] V :=
  (((Finset.univ : Finset κ).toList.map z).map (reflect Q)).prod

variable [DecidableEq κ]

theorem pairwise_toList_map {z : κ → V} (hzz : ∀ k l, k ≠ l → polar Q (z k) (z l) = 0) :
    ((Finset.univ : Finset κ).toList.map z).Pairwise fun u w => polar Q u w = 0 :=
  List.Pairwise.map z (fun a b h => hzz a b h) (Finset.nodup_toList _)

theorem rprod_apply {z : κ → V} (hz : ∀ k, Q (z k) ≠ 0)
    (hzz : ∀ k l, k ≠ l → polar Q (z k) (z l) = 0) (v : V) :
    rprod Q z v = v - ∑ k, (polar Q (z k) v / Q (z k)) • z k := by
  unfold rprod
  rw [prod_reflect_apply _ (fun u hu => by
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hu
    exact hz k) (pairwise_toList_map hzz), List.map_map,
    Finset.sum_map_toList Finset.univ ((fun u => (polar Q u v / Q u) • u) ∘ z)]
  rfl

theorem rprod_mul_self {z : κ → V} (hzz : ∀ k l, k ≠ l → polar Q (z k) (z l) = 0) :
    rprod Q z * rprod Q z = 1 :=
  prod_reflect_mul_self _ (pairwise_toList_map hzz)

theorem rprod_mem_orthogonalGroup (z : κ → V) :
    rprod Q z ∈ TauCeti.QuadraticMap.orthogonalGroup Q := by
  unfold rprod
  apply Subgroup.list_prod_mem
  intro g hg
  obtain ⟨w, -, rfl⟩ := List.mem_map.1 hg
  exact reflect_mem_orthogonalGroup Q w

theorem polar_sum_right (u : V) (z : κ → V) (c : κ → K) :
    polar Q u (∑ k, c k • z k) = ∑ k, c k * polar Q u (z k) := by
  have h := map_sum (polarBilin Q u) (fun k => c k • z k) Finset.univ
  refine h.trans (Finset.sum_congr rfl fun k _ => ?_)
  exact polar_smul_right_eq (Q := Q) (c k) u (z k)

end Fam

theorem comm_aux {G : Type*} [Group G] (a0 b0 s s' : G) (h1 : Commute s b0)
    (h2 : Commute s' (a0 * s)) : ⁅a0 * s, b0 * s'⁆ = ⁅a0, b0⁆ := by
  have e1 : s' * (a0 * s)⁻¹ * s'⁻¹ = (a0 * s)⁻¹ := by
    rw [h2.inv_right.eq, mul_assoc, mul_inv_cancel, mul_one]
  have e2 : s * b0 * s⁻¹ = b0 := by rw [h1.eq, mul_assoc, mul_inv_cancel, mul_one]
  calc ⁅a0 * s, b0 * s'⁆ = (a0 * s) * b0 * (s' * (a0 * s)⁻¹ * s'⁻¹) * b0⁻¹ := by
        simp [commutatorElement_def, mul_assoc]
    _ = (a0 * s) * b0 * (a0 * s)⁻¹ * b0⁻¹ := by rw [e1]
    _ = a0 * (s * b0 * s⁻¹) * a0⁻¹ * b0⁻¹ := by simp [mul_assoc, mul_inv_rev]
    _ = ⁅a0, b0⁆ := by rw [e2]; simp [commutatorElement_def, mul_assoc]

theorem rprod_conj {κ : Type*} [Fintype κ] {g : V ≃ₗ[K] V}
    (hg : g ∈ TauCeti.QuadraticMap.orthogonalGroup Q) (z : κ → V) :
    g * rprod Q z * g⁻¹ = rprod Q (fun k => g (z k)) := by
  unfold rprod
  generalize (Finset.univ : Finset κ).toList = L
  induction L with
  | nil => simp
  | cons k L ih =>
    simp only [List.map_cons, List.prod_cons] at ih ⊢
    calc g * (reflect Q (z k) * (List.map (reflect Q) (List.map z L)).prod) * g⁻¹
        = (g * reflect Q (z k) * g⁻¹) *
          (g * (List.map (reflect Q) (List.map z L)).prod * g⁻¹) := by group
      _ = _ := by rw [reflect_conj hg, ih]

section Main

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem exists_comm_neg_one (h2 : (2 : K) ≠ 0) (hodd : Odd (Fintype.card κ))
    (hdim : Module.finrank K V = 2 * Fintype.card κ) (x y : κ → V)
    (hx : ∀ k, Q (x k) = 1) (hy : ∀ k, Q (y k) = 1)
    (hxx : ∀ k l, k ≠ l → polar Q (x k) (x l) = 0)
    (hyy : ∀ k l, k ≠ l → polar Q (y k) (y l) = 0) (hxy : ∀ k l, polar Q (x k) (y l) = 0)
    (i0 i1 : κ) (hi : i0 ≠ i1) (a b : K) (hab : 2 * (a ^ 2 + b ^ 2) = 1)
    (hQ : (polarBilin Q).Nondegenerate) {P P' : HypPair Q} (hP : P.Orth P') :
    ∃ A ∈ elementaryGroup Q, ∃ B ∈ elementaryGroup Q, ∀ v, ⁅A, B⁆ v = -v := by
  have hyx : ∀ k l, polar Q (y k) (x l) = 0 := fun k l => by rw [polar_comm]; exact hxy l k
  have hxx2 : ∀ k, polar Q (x k) (x k) = 2 := fun k => by
    rw [polar_self_eq_two_mul, hx, mul_one]
  have hyy2 : ∀ k, polar Q (y k) (y k) = 2 := fun k => by
    rw [polar_self_eq_two_mul, hy, mul_one]
  have hspan := two_smul_eq_sum h2 hdim x y hx hy hxx hyy hxy
  -- the families
  set d : κ → V := fun k => x k - y k with hd
  have hQd : ∀ k, Q (d k) = 2 := fun k => by
    simp only [hd, sub_eq_add_neg, QuadraticMap.map_add Q, QuadraticMap.map_neg Q, polar_neg_right,
      hx, hy, hxy]
    norm_num
  have hdd : ∀ k l, k ≠ l → polar Q (d k) (d l) = 0 := fun k l hkl => by
    simp only [hd, polar_sub_left, polar_sub_right, hxx k l hkl, hyy k l hkl, hxy, hyx]
    ring
  have hd0 : ∀ k, Q (d k) ≠ 0 := fun k => by rw [hQd]; exact h2
  have hx0 : ∀ k, Q (x k) ≠ 0 := fun k => by rw [hx]; exact one_ne_zero
  have hy0 : ∀ k, Q (y k) ≠ 0 := fun k => by rw [hy]; exact one_ne_zero
  have hAv := rprod_apply (Q := Q) (z := y) hy0 hyy
  have hBv := rprod_apply (Q := Q) (z := d) hd0 hdd
  have hXv := rprod_apply (Q := Q) (z := x) hx0 hxx
  have hAy : ∀ k, rprod Q y (y k) = -y k := by
    intro k
    rw [hAv]
    have : ∑ j, (polar Q (y j) (y k) / Q (y j)) • y j = (2 : K) • y k := by
      rw [Finset.sum_eq_single k]
      · simp [hyy2, hy]
      · intro j _ hj; simp [hyy j k hj]
      · simp
    rw [this, two_smul]; abel
  have hdy : ∀ j k, polar Q (d j) (y k) = if j = k then -2 else 0 := by
    intro j k
    by_cases h : j = k
    · subst h; simp [hd, polar_sub_left, hxy, hyy2]
    · simp [hd, polar_sub_left, hxy, hyy j k h, h]
  have hBy : ∀ k, rprod Q d (y k) = x k := by
    intro k
    rw [hBv]
    have : ∑ j, (polar Q (d j) (y k) / Q (d j)) • d j = -d k := by
      rw [Finset.sum_eq_single k]
      · rw [hdy, hQd]; simp only [if_true]
        have : (-2 : K) / 2 = -1 := by field_simp
        rw [this]; simp
      · intro j _ hj; simp [hdy, hj]
      · simp
    rw [this]; simp [hd]
  have hdxy : ∀ j i, polar Q (d j) (x i + y i) = 0 := by
    intro j i
    by_cases h : j = i
    · subst h; simp [hd, polar_sub_left, polar_add_right, hxx2, hyy2, hxy, hyx]
    · simp [hd, polar_sub_left, polar_add_right, hxx j i h, hyy j i h, hxy, hyx]
  have hBxy : ∀ i, rprod Q d (x i + y i) = x i + y i := by
    intro i; rw [hBv]; simp [hdxy]
  -- the correction vectors
  set t : V := a • (x i0 + y i0) + b • (x i1 + y i1) with ht
  set t' : V := b • y i0 - a • y i1 with ht'
  have hBt : rprod Q d t = t := by
    rw [ht, map_add, map_smul, map_smul, hBxy, hBxy]
  have hp0 : Q (x i0 + y i0) = 2 := by
    rw [QuadraticMap.map_add Q, hx, hy, hxy]; norm_num
  have hp1 : Q (x i1 + y i1) = 2 := by
    rw [QuadraticMap.map_add Q, hx, hy, hxy]; norm_num
  have hpp : polar Q (x i0 + y i0) (x i1 + y i1) = 0 := by
    simp [polar_add_left, polar_add_right, hxx i0 i1 hi, hyy i0 i1 hi, hxy, hyx]
  have hQt : Q t = 1 := by
    rw [ht, QuadraticMap.map_add Q, map_smul_eq_sq, map_smul_eq_sq, polar_smul_left_eq,
      polar_smul_right_eq, hpp, hp0, hp1]
    linear_combination hab
  have hQt' : Q t' = a ^ 2 + b ^ 2 := by
    rw [ht', sub_eq_add_neg, QuadraticMap.map_add Q, QuadraticMap.map_neg Q, map_smul_eq_sq,
      map_smul_eq_sq, polar_neg_right, polar_smul_left_eq, polar_smul_right_eq, hyy i0 i1 hi, hy,
      hy]
    ring
  have hQt'0 : Q t' ≠ 0 := by
    rw [hQt']; intro h0; rw [h0, mul_zero] at hab; exact zero_ne_one hab
  have hQt0 : Q t ≠ 0 := by rw [hQt]; exact one_ne_zero
  have htt' : polar Q t t' = 0 := by
    have e1 : polar Q (x i0 + y i0) (y i0) = 2 := by
      simp [polar_add_left, hxy, hyy2]
    have e2 : polar Q (x i0 + y i0) (y i1) = 0 := by
      simp [polar_add_left, hxy, hyy i0 i1 hi]
    have e3 : polar Q (x i1 + y i1) (y i0) = 0 := by
      simp [polar_add_left, hxy, hyy i1 i0 hi.symm]
    have e4 : polar Q (x i1 + y i1) (y i1) = 2 := by
      simp [polar_add_left, hxy, hyy2]
    rw [ht, ht', polar_add_left, polar_smul_left_eq, polar_smul_left_eq, polar_sub_right,
      polar_sub_right, polar_smul_right_eq, polar_smul_right_eq, polar_smul_right_eq,
      polar_smul_right_eq, e1, e2, e3, e4]
    ring
  have hAt' : rprod Q y t' = -t' := by
    rw [ht', map_sub, map_smul, map_smul, hAy, hAy]; module
  -- group elements
  have hBO := rprod_mem_orthogonalGroup (Q := Q) d
  have hAO := rprod_mem_orthogonalGroup (Q := Q) y
  have hc1 : Commute (reflect Q t) (rprod Q d) := by
    have h := reflect_conj hBO t
    rw [hBt] at h
    exact (mul_inv_eq_iff_eq_mul.1 h).symm
  have hAtO : rprod Q y * reflect Q t ∈ TauCeti.QuadraticMap.orthogonalGroup Q :=
    mul_mem hAO (reflect_mem_orthogonalGroup Q t)
  have hc2 : Commute (reflect Q t') (rprod Q y * reflect Q t) := by
    have h := reflect_conj hAtO t'
    have e : (rprod Q y * reflect Q t) t' = -t' := by
      rw [LinearEquiv.mul_apply, reflect_apply_of_polar_eq_zero htt',
        hAt']
    rw [e, show -t' = (-1 : K) • t' by simp,
      reflect_smul_of_ne_zero (by simp : (-1 : K) ≠ 0)] at h
    exact (mul_inv_eq_iff_eq_mul.1 h).symm
  have hcomm := comm_aux (rprod Q y) (rprod Q d) (reflect Q t) (reflect Q t') hc1 hc2
  -- the key commutator
  have hAinv : (rprod Q y)⁻¹ = rprod Q y := inv_eq_of_mul_eq_one_right (rprod_mul_self hyy)
  have hBinv : (rprod Q d)⁻¹ = rprod Q d := inv_eq_of_mul_eq_one_right (rprod_mul_self hdd)
  have hconj : rprod Q d * rprod Q y * (rprod Q d)⁻¹ = rprod Q x := by
    rw [rprod_conj hBO]; congr 1; funext k; exact hBy k
  have hkey : ∀ v, ⁅rprod Q y, rprod Q d⁆ v = -v := by
    intro v
    have e : ⁅rprod Q y, rprod Q d⁆ = rprod Q y * rprod Q x := by
      rw [← hconj, commutatorElement_def, hAinv, mul_assoc, mul_assoc]
      simp [hAinv, mul_assoc]
    rw [e, LinearEquiv.mul_apply, hAv, hXv]
    have hpy : ∀ k, polar Q (y k) (v - ∑ j, (polar Q (x j) v / Q (x j)) • x j) = polar Q (y k) v :=
      by
      intro k
      rw [polar_sub_right, polar_sum_right]
      simp [hyx]
    simp only [hpy]
    simp only [hy, hx, div_one]
    have h2v := hspan v
    rw [Finset.sum_add_distrib] at h2v
    generalize (∑ k, polar Q (x k) v • x k) = Sx at h2v ⊢
    generalize (∑ k, polar Q (y k) v • y k) = Sy at h2v ⊢
    rw [sub_sub, ← h2v, two_smul K]; abel
  have hlen : ((Finset.univ : Finset κ).toList.map y).length = Fintype.card κ := by simp
  obtain ⟨r, hr⟩ := hodd
  refine ⟨rprod Q y * reflect Q t, ?_, rprod Q d * reflect Q t', ?_, fun v => ?_⟩
  · have := prod_map_reflect_mem_elementaryGroup hQ hP
      (l := (Finset.univ : Finset κ).toList.map y ++ [t]) (fun w hw => by
        rcases List.mem_append.1 hw with hw | hw
        · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hw; exact hy0 k
        · rw [List.mem_singleton.1 hw]; exact hQt0)
      (by rw [List.length_append, hlen, hr]; exact ⟨r + 1, by simp; ring⟩)
      (by
        rw [List.map_append, List.prod_append,
          List.prod_eq_one (fun z hz => by
            obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
            obtain ⟨k, -, rfl⟩ := List.mem_map.1 hw
            exact hy k)]
        simp [hQt])
    simpa [rprod, List.map_append, List.prod_append] using this
  · have := prod_map_reflect_mem_elementaryGroup hQ hP
      (l := (Finset.univ : Finset κ).toList.map d ++ [t']) (fun w hw => by
        rcases List.mem_append.1 hw with hw | hw
        · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hw; exact hd0 k
        · rw [List.mem_singleton.1 hw]; exact hQt'0)
      (by
        rw [List.length_append, List.length_map, Finset.length_toList, Finset.card_univ, hr]
        exact ⟨r + 1, by simp; ring⟩)
      (by
        rw [List.map_append, List.prod_append,
          List.prod_eq_pow_card _ (2 : K) (fun z hz => by
            obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
            obtain ⟨k, -, rfl⟩ := List.mem_map.1 hw
            exact hQd k)]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          List.length_map, Finset.length_toList, Finset.card_univ, hr, hQt']
        exact ⟨2 ^ r, by linear_combination (2 ^ (2 * r)) * hab⟩)
    simpa [rprod, List.map_append, List.prod_append] using this
  · rw [hcomm]; exact hkey v

end Main

end NikolovSegal.Quasisimple.DStar.TypeO.MinusRefl
