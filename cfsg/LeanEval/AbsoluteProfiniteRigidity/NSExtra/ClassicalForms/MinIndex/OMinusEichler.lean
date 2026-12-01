module

public import Mathlib
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.MinIndex.CharTransitive
public import CFSG.Open.StatedDefs
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.MinIndex.EichlerGL

/-!
# The minus-type quadratic form as Eichler data

For `m` and `b c : K` the quadratic function `minusQuadCore m K b c` on
`Fin m ⊕ Fin m ⊕ Fin 2 → K` has hyperbolic coordinate vectors `hv p`
(`p : Fin m ⊕ Fin m`, `hv (inl i) = e_i`, `hv (inr i) = f_i`) with `B v (hv p) = v (coord p.swap)`.
We package it as `EichData` (with `H` = vectors with vanishing anisotropic coordinates).
-/

@[expose] public section

namespace RandomGeneration

open Matrix CFSG.MatrixModel

namespace OMinus

variable {K : Type} [Field K] {m : ℕ}

/-- Hyperbolic coordinates. -/
abbrev P (m : ℕ) := Fin m ⊕ Fin m

/-- The pair index of a hyperbolic coordinate. -/
def idx {m : ℕ} : P m → Fin m := Sum.elim id id

/-- Embedding of the hyperbolic coordinates into the index type. -/
def coord {m : ℕ} : P m → Fin m ⊕ Fin m ⊕ Fin 2
  | Sum.inl i => Sum.inl i
  | Sum.inr i => Sum.inr (Sum.inl i)

lemma coord_injective {m : ℕ} : Function.Injective (coord (m := m)) := by
  rintro (a | a) (b | b) h <;> simp_all [coord]

@[simp] lemma idx_swap {m : ℕ} (p : P m) : idx p.swap = idx p := by
  rcases p with a | a <;> rfl

/-- The bilinear form (the polar form of the hyperbolic part). -/
def Bf (K : Type) [Field K] (m : ℕ) : (Fin m ⊕ Fin m ⊕ Fin 2 → K) →ₗ[K]
    (Fin m ⊕ Fin m ⊕ Fin 2 → K) →ₗ[K] K :=
  LinearMap.mk₂ K (fun v w => ∑ i : Fin m, (v (Sum.inl i) * w (Sum.inr (Sum.inl i)) +
      v (Sum.inr (Sum.inl i)) * w (Sum.inl i)))
    (by intros; simp [← Finset.sum_add_distrib, add_mul]; apply Finset.sum_congr rfl; intros; ring)
    (by intros; simp [Finset.mul_sum, ← Finset.sum_add_distrib]; apply Finset.sum_congr rfl;
        intros; ring)
    (by intros; simp [← Finset.sum_add_distrib, mul_add]; apply Finset.sum_congr rfl; intros; ring)
    (by intros; simp [Finset.mul_sum, ← Finset.sum_add_distrib]; apply Finset.sum_congr rfl;
        intros; ring)

lemma Bf_apply (m : ℕ) (v w : Fin m ⊕ Fin m ⊕ Fin 2 → K) : Bf K m v w =
    ∑ i : Fin m, (v (Sum.inl i) * w (Sum.inr (Sum.inl i)) +
      v (Sum.inr (Sum.inl i)) * w (Sum.inl i)) := rfl

/-- Vectors with vanishing anisotropic coordinates. -/
def Hsub (K : Type) [Field K] (m : ℕ) : Submodule K (Fin m ⊕ Fin m ⊕ Fin 2 → K) where
  carrier := {w | w (Sum.inr (Sum.inr 0)) = 0 ∧ w (Sum.inr (Sum.inr 1)) = 0}
  add_mem' := by rintro a b ⟨a1, a2⟩ ⟨b1, b2⟩; simp [a1, a2, b1, b2]
  zero_mem' := by simp
  smul_mem' := by rintro c a ⟨a1, a2⟩; simp [a1, a2]

lemma mem_Hsub {w : Fin m ⊕ Fin m ⊕ Fin 2 → K} :
    w ∈ Hsub K m ↔ w (Sum.inr (Sum.inr 0)) = 0 ∧ w (Sum.inr (Sum.inr 1)) = 0 := Iff.rfl

/-- The Eichler data of the minus-type form. -/
def eichData (K : Type) [Field K] (m : ℕ) (b c : K) :
    EichData K (Fin m ⊕ Fin m ⊕ Fin 2) where
  Q := minusQuadCore m K b c
  B := Bf K m
  H := Hsub K m
  hQadd := by
    intro v y hy
    obtain ⟨h0, h1⟩ := hy
    simp only [minusQuadCore, Bf_apply, Pi.add_apply, h0, h1, add_zero]
    simp only [add_mul, mul_add, Finset.sum_add_distrib]
    have e : ∑ x, y (Sum.inl x) * v (Sum.inr (Sum.inl x)) =
        ∑ x, v (Sum.inr (Sum.inl x)) * y (Sum.inl x) :=
      Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    rw [e]
    ring
  hQsmul := by
    intro c' y hy
    obtain ⟨h0, h1⟩ := hy
    simp [minusQuadCore, h0, h1, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros; ring
  hsymm := by
    intro u _ v _
    simp only [Bf_apply]
    apply Finset.sum_congr rfl
    intros; ring

/-- The hyperbolic coordinate vectors. -/
def hv (K : Type) [Field K] (m : ℕ) (p : P m) : Fin m ⊕ Fin m ⊕ Fin 2 → K :=
  Pi.single (coord p) 1

lemma hv_coord_self (p : P m) : hv K m p (coord p) = 1 := by simp [hv]

lemma hv_coord_ne {p q : P m} (h : q ≠ p) : hv K m p (coord q) = 0 := by
  simp [hv, Pi.single_apply, coord_injective.eq_iff, h]

lemma hv_mem (p : P m) : hv K m p ∈ Hsub K m := by
  rw [mem_Hsub]
  rcases p with a | a <;> simp [hv, coord, Pi.single_apply]

lemma Bf_hv_right (v : Fin m ⊕ Fin m ⊕ Fin 2 → K) (p : P m) :
    Bf K m v (hv K m p) = v (coord p.swap) := by
  rcases p with a | a <;> simp [Bf_apply, hv, coord, Pi.single_apply]

lemma Bf_hv_left (v : Fin m ⊕ Fin m ⊕ Fin 2 → K) (p : P m) :
    Bf K m (hv K m p) v = v (coord p.swap) := by
  rcases p with a | a <;> simp [Bf_apply, hv, coord, Pi.single_apply]

lemma Q_hv (b c : K) (p : P m) : minusQuadCore m K b c (hv K m p) = 0 := by
  rcases p with a | a <;> simp [minusQuadCore, hv, coord, Pi.single_apply]

lemma Bf_hv_hv {a d : P m} (h : idx a ≠ idx d) : Bf K m (hv K m a) (hv K m d) = 0 := by
  rw [Bf_hv_left]
  apply hv_coord_ne
  intro e
  apply h
  rw [← idx_swap a, e]

lemma Q_smul_hv (b c : K) (t : K) (p : P m) :
    minusQuadCore m K b c (t • hv K m p) = 0 := by
  have := (eichData K m b c).hQsmul t (hv K m p) (hv_mem p)
  simpa [eichData, Q_hv] using this

lemma adm_hv_smul_hv (b c : K) {a d : P m} (t : K) (h : idx a ≠ idx d) :
    (eichData K m b c).Adm (hv K m a) (t • hv K m d) :=
  ⟨hv_mem a, (Hsub K m).smul_mem _ (hv_mem d), Q_hv b c a, by
    show Bf K m (hv K m a) (t • hv K m d) = 0
    rw [map_smul, Bf_hv_hv h]; simp⟩

@[simp] lemma eichData_B (b c : K) : (eichData K m b c).B = Bf K m := rfl

@[simp] lemma eichData_Q (b c : K) : (eichData K m b c).Q = minusQuadCore m K b c := rfl

@[simp] lemma eichData_H (b c : K) : (eichData K m b c).H = Hsub K m := rfl

lemma adm_hv_hv (b c : K) {a d : P m} (h : idx a ≠ idx d) :
    (eichData K m b c).Adm (hv K m a) (hv K m d) := by
  simpa using adm_hv_smul_hv b c 1 h

open scoped commutatorElement in
/-- A root element `E(e_a, t e_c)` lies in `Ω` as soon as there is a third pair of coordinates. -/
lemma eich_smul_mem (b c : K) {a d : P m} (t : K) (h : idx a ≠ idx d) (k : Fin m)
    (hka : k ≠ idx a) (hkd : k ≠ idx d) :
    (eichData K m b c).eichGL (adm_hv_smul_hv b c t h) ∈
      ⁅(eichData K m b c).Isom, (eichData K m b c).Isom⁆ := by
  set D := eichData K m b c with hD
  let d' : P m := Sum.inl k
  have hd' : idx d' = k := rfl
  have hadm_g : D.Adm (hv K m d') (t • hv K m d) :=
    adm_hv_smul_hv b c t (by rw [hd']; exact hkd)
  have hE0 : D.Adm (hv K m a) (hv K m d'.swap) :=
    adm_hv_hv b c (by rw [idx_swap, hd']; exact hka.symm)
  have hg : D.eichGL hadm_g ∈ D.Isom := D.eichGL_mem_Isom hadm_g
  have had' : Bf K m (hv K m a) (hv K m d') = 0 := Bf_hv_hv (by rw [hd']; exact hka.symm)
  have hgx : gact (D.eichGL hadm_g) (hv K m a) = hv K m a := by
    rw [EichData.gact_eichGL]
    simp [hD, EichData.eichFun, had', Bf_hv_hv h, Q_smul_hv]
  have hne : d.swap ≠ d'.swap := by
    intro e
    have := congrArg idx e
    simp only [idx_swap, hd'] at this
    exact hkd this.symm
  have hgy : gact (D.eichGL hadm_g) (hv K m d'.swap) = hv K m d'.swap + t • hv K m d := by
    rw [EichData.gact_eichGL]
    simp [hD, EichData.eichFun, Bf_hv_right, hv_coord_self, hv_coord_ne hne, Q_smul_hv]
  have hgyH : gact (D.eichGL hadm_g) (hv K m d'.swap) ∈ D.H := by
    rw [EichData.gact_eichGL]
    exact EichData.eichFun_mem hadm_g.hx hadm_g.hy (hv_mem _)
  have e : gact (D.eichGL hadm_g) (hv K m d'.swap) - hv K m d'.swap = t • hv K m d := by
    rw [hgy]; abel
  have hadm' : D.Adm (hv K m a) (gact (D.eichGL hadm_g) (hv K m d'.swap) - hv K m d'.swap) := by
    rw [e]; exact adm_hv_smul_hv b c t h
  have key := Subgroup.commutator_mem_commutator hg (D.eichGL_mem_Isom hE0)
  rw [commutatorElement_def, D.commutator_eichGL hg hE0 hgx hgyH hadm'] at key
  rwa [D.eichGL_congr hadm' (adm_hv_smul_hv b c t h) e] at key

lemma vec_eq_sum {w : Fin m ⊕ Fin m ⊕ Fin 2 → K} (hw : w ∈ Hsub K m) :
    w = ∑ p : P m, w (coord p) • hv K m p := by
  obtain ⟨h0, h1⟩ := hw
  funext i
  rcases i with j | j | j
  · simp [hv, coord, Pi.single_apply, Fintype.sum_sum_type]
  · simp [hv, coord, Pi.single_apply, Fintype.sum_sum_type]
  · fin_cases j
    · simp [hv, coord, Pi.single_apply, Fintype.sum_sum_type, h0]
    · simp [hv, coord, Pi.single_apply, Fintype.sum_sum_type, h1]

lemma exists_third (hm : 3 ≤ m) (i j : Fin m) : ∃ k : Fin m, k ≠ i ∧ k ≠ j := by
  by_contra hcon
  push Not at hcon
  have : (Finset.univ : Finset (Fin m)) ⊆ {i, j} := by
    intro k _
    by_cases hk : k = i
    · simp [hk]
    · simp [hcon k hk]
  have h2 := Finset.card_le_card this
  have h3 : ({i, j} : Finset (Fin m)).card ≤ 2 := Finset.card_le_two
  simp at h2
  omega

open scoped commutatorElement in
lemma eich_sum_mem (b c : K) (hm : 3 ≤ m) (a : P m) {κ : Type*} (s : Finset κ) (cf : κ → P m)
    (t : κ → K) (hs : ∀ i ∈ s, idx (cf i) ≠ idx a) :
    ∃ h : (eichData K m b c).Adm (hv K m a) (∑ i ∈ s, t i • hv K m (cf i)),
      (eichData K m b c).eichGL h ∈ ⁅(eichData K m b c).Isom, (eichData K m b c).Isom⁆ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (eichData K m b c).Adm (hv K m a) (∑ i ∈ (∅ : Finset κ), t i • hv K m (cf i)) := by
      exact ⟨hv_mem a, by simp, Q_hv b c a, by simp⟩
    refine ⟨h0, ?_⟩
    have : (eichData K m b c).eichGL h0 = 1 := by
      apply GL_ext
      intro v
      simp [EichData.eichFun_zero]
    rw [this]; exact Subgroup.one_mem _
  | insert i s hi ih =>
    obtain ⟨h1, h1m⟩ := ih (fun i' hi' => hs i' (Finset.mem_insert_of_mem hi'))
    have hda : idx (cf i) ≠ idx a := hs i (Finset.mem_insert_self _ _)
    obtain ⟨k, hka, hkd⟩ := exists_third hm (idx a) (idx (cf i))
    have h2 := adm_hv_smul_hv b c (t i) hda.symm
    have h2m := eich_smul_mem b c (t i) hda.symm k hka hkd
    refine ⟨by rw [Finset.sum_insert hi]; exact h2.add h1, ?_⟩
    have := Subgroup.mul_mem _ h2m h1m
    rw [(eichData K m b c).eichGL_mul h2 h1] at this
    simpa [Finset.sum_insert hi] using this

section Eps

variable {d : ℕ}

/-- The base isotropic vector `e₀`. -/
abbrev e0 : P (d + 1) := Sum.inl 0

/-- The isotropic basis vectors `e_{j+1}`. -/
abbrev jP (j : Fin d) : P (d + 1) := Sum.inl j.succ

/-- The vector `∑ w_j e_{j+1}`. -/
def vec (K : Type) [Field K] {d : ℕ} (w : Fin d → K) : Fin (d + 1) ⊕ Fin (d + 1) ⊕ Fin 2 → K :=
  ∑ j, w j • hv K (d + 1) (jP j)

lemma vec_inl_succ (w : Fin d → K) (j : Fin d) : vec K w (Sum.inl j.succ) = w j := by
  simp [vec, hv, coord, Pi.single_apply, Finset.sum_apply]

lemma vec_inl_zero (w : Fin d → K) : vec K w (Sum.inl 0) = 0 := by
  simp [vec, hv, coord, Pi.single_apply, Finset.sum_apply, Fin.succ_ne_zero]

lemma vec_inr (w : Fin d → K) (i : Fin (d + 1) ⊕ Fin 2) : vec K w (Sum.inr i) = 0 := by
  rcases i with i | i <;> simp [vec, hv, coord, Pi.single_apply, Finset.sum_apply]

lemma vec_add (w w' : Fin d → K) : vec K (w + w') = vec K w + vec K w' := by
  simp [vec, add_smul, Finset.sum_add_distrib]

lemma vec_zero : vec K (0 : Fin d → K) = 0 := by simp [vec]

lemma vec_mem (w : Fin d → K) : vec K w ∈ Hsub K (d + 1) :=
  ⟨vec_inr _ _, vec_inr _ _⟩

lemma admEps (b c : K) (w : Fin d → K) :
    (eichData K (d + 1) b c).Adm (hv K (d + 1) e0) (vec K w) :=
  ⟨hv_mem _, vec_mem w, Q_hv b c _, by
    show Bf K (d + 1) _ _ = 0
    rw [Bf_hv_left]
    exact vec_inr _ _⟩

/-- The Eichler group element for `w`. -/
def epsGL (b c : K) (w : Fin d → K) : GL (Fin (d + 1) ⊕ Fin (d + 1) ⊕ Fin 2) K :=
  (eichData K (d + 1) b c).eichGL (admEps b c w)

lemma epsGL_mul (b c : K) (w w' : Fin d → K) : epsGL b c w * epsGL b c w' = epsGL b c (w + w') := by
  unfold epsGL
  rw [(eichData K (d + 1) b c).eichGL_mul]
  exact (eichData K (d + 1) b c).eichGL_congr _ _ (vec_add w w').symm

lemma epsGL_zero (b c : K) : epsGL b c (0 : Fin d → K) = 1 := by
  apply GL_ext
  intro v
  simp [epsGL, EichData.eichFun_zero, vec_zero]

open scoped commutatorElement in
lemma epsGL_mem (b c : K) (hd : 2 ≤ d) (w : Fin d → K) :
    epsGL b c w ∈ ⁅(eichData K (d + 1) b c).Isom, (eichData K (d + 1) b c).Isom⁆ := by
  obtain ⟨h, hm⟩ := eich_sum_mem b c (by omega) (e0 : P (d + 1)) (Finset.univ : Finset (Fin d))
    jP w (fun j _ => by simp [idx, Fin.succ_ne_zero])
  exact hm

lemma act_scalar {ι : Type*} [Fintype ι] [DecidableEq ι] (s : Kˣ) (v : ι → K) :
    gact (Matrix.GeneralLinearGroup.scalar ι s) v = (s : K) • v := by
  simp [gact, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]

lemma eq_zero_of_scalar_eq (b c : K) (w : Fin d → K) (s : Kˣ)
    (h : Matrix.GeneralLinearGroup.scalar (Fin (d + 1) ⊕ Fin (d + 1) ⊕ Fin 2) s = epsGL b c w) :
    w = 0 := by
  have h1 := congrArg (fun A => gact A (hv K (d + 1) (Sum.inr 0))) h
  simp only [act_scalar, epsGL, EichData.gact_eichGL, EichData.eichFun] at h1
  have hb1 : (eichData K (d + 1) b c).B (hv K (d + 1) (Sum.inr 0)) (hv K (d + 1) e0) = 1 := by
    show Bf K (d + 1) _ _ = 1
    rw [Bf_hv_right]
    exact hv_coord_self (Sum.inr 0)
  have hb2 : (eichData K (d + 1) b c).B (hv K (d + 1) (Sum.inr 0)) (vec K w) = 0 := by
    simp [Bf_hv_left, vec_inl_zero, coord]
  have hq : (eichData K (d + 1) b c).Q (vec K w) = 0 := by
    simp [minusQuadCore, vec_inr, vec_inl_zero]
  rw [hb1, hb2, hq] at h1
  funext j
  have h3 := congrFun h1 (Sum.inl j.succ)
  simp [vec_inl_succ, hv, coord, Pi.single_apply, e0] at h3
  simpa using h3.symm

lemma vec_single (k : Fin d) (a : K) : vec K (Pi.single k a) = a • hv K (d + 1) (jP k) := by
  simp [vec, Pi.single_apply, ite_smul]

lemma gact_e0_of_adm (b c : K) {x y : P (d + 1)} (hy : idx y ≠ idx (e0 : P (d + 1))) (hx : idx x ≠ idx (e0 : P (d + 1))) (t : K)
    (h : (eichData K (d + 1) b c).Adm (hv K (d + 1) x) (t • hv K (d + 1) y)) :
    gact ((eichData K (d + 1) b c).eichGL h) (hv K (d + 1) e0) = hv K (d + 1) e0 := by
  have h1 : Bf K (d + 1) (hv K (d + 1) e0) (hv K (d + 1) x) = 0 :=
    Bf_hv_hv hx.symm
  have h2 : Bf K (d + 1) (hv K (d + 1) e0) (hv K (d + 1) y) = 0 :=
    Bf_hv_hv hy.symm
  rw [EichData.gact_eichGL]
  simp [EichData.eichFun, h1, h2, Q_smul_hv]

/-- The elementary Levi element `E(f_{j+1}, s e_{k+1})`. -/
lemma levi_adm (b c : K) {j k : Fin d} (hjk : j ≠ k) (s : K) :
    (eichData K (d + 1) b c).Adm (hv K (d + 1) (Sum.inr j.succ)) (s • hv K (d + 1) (jP k)) :=
  adm_hv_smul_hv b c s (by simp [idx, hjk])

lemma levi_conj (b c : K) {j k : Fin d} (hjk : j ≠ k) (s : K) (w : Fin d → K) :
    (eichData K (d + 1) b c).eichGL (levi_adm b c hjk s) * epsGL b c w *
        ((eichData K (d + 1) b c).eichGL (levi_adm b c hjk s))⁻¹ =
      epsGL b c (w + (s * w j) • Pi.single k 1) := by
  have hg := (eichData K (d + 1) b c).eichGL_mem_Isom (levi_adm b c hjk s)
  have hx : gact ((eichData K (d + 1) b c).eichGL (levi_adm b c hjk s)) (hv K (d + 1) e0) =
      hv K (d + 1) e0 :=
    gact_e0_of_adm b c (by simp [idx, Fin.succ_ne_zero]) (by simp [idx, Fin.succ_ne_zero]) _ _
  have hy : gact ((eichData K (d + 1) b c).eichGL (levi_adm b c hjk s)) (vec K w) =
      vec K (w + (s * w j) • Pi.single k 1) := by
    rw [EichData.gact_eichGL, vec_add]
    have : (s * w j) • Pi.single k (1 : K) = Pi.single k (s * w j) := by
      funext i
      by_cases h : i = k <;> simp [Pi.single_apply, h]
    rw [this, vec_single]
    simp [EichData.eichFun, Bf_hv_right, vec_inl_succ, vec_inr, Q_smul_hv, coord, mul_comm, mul_smul, smul_comm s (w j)]
  exact (eichData K (d + 1) b c).conj_eichGL hg (admEps b c w) (admEps b c _) hx hy

end Eps

open CFSG.Open in
lemma omega_eq (b c : K) (m : ℕ) : StatedOmega (minusQuadCore m K b c) =
    ⁅(eichData K m b c).Isom, (eichData K m b c).Isom⁆ := by
  have h : Subgroup.closure ((eichData K m b c).Isom : Set (GL (Fin m ⊕ Fin m ⊕ Fin 2) K)) =
      (eichData K m b c).Isom := Subgroup.closure_eq _
  unfold StatedOmega
  exact congrArg₂ (fun a b => ⁅a, b⁆) h h

section Proj

variable {d : ℕ}

open CFSG.Open CharTransitive

/-- The projective group `PΩ⁻` in the coordinates used here. -/
abbrev GP (K : Type) [Field K] (d : ℕ) (b c : K) :=
  StatedProj (StatedOmega (minusQuadCore (d + 1) K b c))

/-- The image in the projective group of an element of `Ω`. -/
noncomputable def toG (b c : K) (g : GL (Fin (d + 1) ⊕ Fin (d + 1) ⊕ Fin 2) K)
    (hg : g ∈ ⁅(eichData K (d + 1) b c).Isom, (eichData K (d + 1) b c).Isom⁆) : GP K d b c :=
  QuotientGroup.mk (⟨g, by rw [omega_eq]; exact hg⟩ : StatedOmega (minusQuadCore (d + 1) K b c))

/-- The Eichler group `Z`, as a homomorphism from `K^d` to the projective group. -/
noncomputable def epsHom (b c : K) (hd : 2 ≤ d) :
    Multiplicative (Fin d → K) →* GP K d b c :=
  (QuotientGroup.mk' ((StatedScalars (Fin (d + 1) ⊕ Fin (d + 1) ⊕ Fin 2) K).subgroupOf
      (StatedOmega (minusQuadCore (d + 1) K b c)))).comp
    (MonoidHom.codRestrict
      ({ toFun := fun w => epsGL b c (Multiplicative.toAdd w)
         map_one' := epsGL_zero b c
         map_mul' := fun x y => (epsGL_mul b c _ _).symm } :
        Multiplicative (Fin d → K) →* GL (Fin (d + 1) ⊕ Fin (d + 1) ⊕ Fin 2) K)
      (StatedOmega (minusQuadCore (d + 1) K b c))
      (fun w => by rw [omega_eq]; exact epsGL_mem b c hd _))

lemma epsHom_apply (b c : K) (hd : 2 ≤ d) (w : Fin d → K) :
    epsHom b c hd (Multiplicative.ofAdd w) = toG b c (epsGL b c w) (epsGL_mem b c hd w) := rfl

lemma epsHom_injective (b c : K) (hd : 2 ≤ d) : Function.Injective (epsHom b c hd) := by
  rw [injective_iff_map_eq_one]
  intro w hw
  induction w using Multiplicative.rec with
  | ofAdd w =>
    rw [epsHom_apply, toG, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at hw
    obtain ⟨s, hs⟩ := hw
    have := eq_zero_of_scalar_eq b c w s hs
    rw [this]; rfl

lemma toG_conj (b c : K) (hd : 2 ≤ d) {g : GL (Fin (d + 1) ⊕ Fin (d + 1) ⊕ Fin 2) K}
    (hg : g ∈ ⁅(eichData K (d + 1) b c).Isom, (eichData K (d + 1) b c).Isom⁆) (w w' : Fin d → K)
    (h : g * epsGL b c w * g⁻¹ = epsGL b c w') :
    toG b c g hg * epsHom b c hd (Multiplicative.ofAdd w) * (toG b c g hg)⁻¹ =
      epsHom b c hd (Multiplicative.ofAdd w') := by
  rw [epsHom_apply, epsHom_apply, toG, toG, toG, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul,
    ← QuotientGroup.mk_mul]
  congr 1
  exact Subtype.ext h

/-- A shear `k, c` is realised by an element of the projective group. -/
def Real (b c : K) (hd : 2 ≤ d) (k : Fin d) (a : Fin d → K) : Prop :=
  ∃ g : GP K d b c, ∀ w : Multiplicative (Fin d → K),
    g * epsHom b c hd w * g⁻¹ = epsHom b c hd (shearHom k a w)

lemma real_zero (b c : K) (hd : 2 ≤ d) (k : Fin d) : Real b c hd k (0 : Fin d → K) := by
  refine ⟨1, fun w => ?_⟩
  have : shearHom k (0 : Fin d → K) w = w := by
    apply Multiplicative.toAdd.injective
    simp [shearHom, shear]
  simp [this]

lemma real_single (b c : K) (hd : 2 ≤ d) {k j : Fin d} (hjk : j ≠ k) (a : K) :
    Real b c hd k (Pi.single j a) := by
  have hmem := eich_smul_mem b c (-a) (a := (Sum.inr j.succ : P (d + 1))) (d := jP k)
    (by simp [idx, hjk]) 0 (by simp [idx, (Fin.succ_ne_zero _).symm]) (by simp [idx, (Fin.succ_ne_zero _).symm])
  refine ⟨toG b c _ hmem, fun w => ?_⟩
  induction w using Multiplicative.rec with
  | ofAdd w =>
    have key := levi_conj b c hjk (-a) w
    have := toG_conj b c hd hmem w _ key
    rw [this]
    have e : shearHom k (Pi.single j a : Fin d → K) (Multiplicative.ofAdd w) =
        Multiplicative.ofAdd (w + ((-a) * w j) • Pi.single k 1) := by
      apply Multiplicative.toAdd.injective
      funext i
      simp [shearHom, shear, Pi.single_apply]
      by_cases h : i = k <;> simp [h, sub_eq_add_neg]
    rw [e]

lemma shearHom_comp {k : Fin d} {a a' : Fin d → K} (ha : a k = 0) (w : Multiplicative (Fin d → K)) :
    shearHom k a (shearHom k a' w) = shearHom k (a + a') w := by
  apply Multiplicative.toAdd.injective
  funext i
  simp [shearHom, shear, Pi.single_apply, Finset.sum_sub_distrib, sub_mul, mul_sub, ha,
    add_mul, Finset.sum_add_distrib]
  by_cases h : i = k <;> simp [h, ha]
  ring

lemma real_add (b c : K) (hd : 2 ≤ d) {k : Fin d} {a a' : Fin d → K} (ha : a k = 0)
    (h : Real b c hd k a) (h' : Real b c hd k a') : Real b c hd k (a + a') := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨g', hg'⟩ := h'
  refine ⟨g * g', fun w => ?_⟩
  rw [_root_.mul_inv_rev, ← shearHom_comp ha, ← hg, ← hg']
  group

lemma real_all (b c : K) (hd : 2 ≤ d) (k : Fin d) (a : Fin d → K) (ha : a k = 0) :
    Real b c hd k a := by
  classical
  have key : ∀ s : Finset (Fin d), Real b c hd k (∑ j ∈ s, (Pi.single j (a j) : Fin d → K)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using real_zero b c hd k
    | insert j s hj ih =>
      rw [Finset.sum_insert hj]
      by_cases hjk : j = k
      · subst hjk
        rw [ha]
        simpa using ih
      · refine real_add b c hd ?_ (real_single b c hd hjk (a j)) ih
        simp [Pi.single_apply, Ne.symm hjk]
  have := key Finset.univ
  rwa [Finset.univ_sum_single] at this

end Proj

end OMinus

end RandomGeneration
