module

public import LeanEval.Ore.Sporadic.B3B.H5Psi
public import LeanEval.Ore.Sporadic.B3B.HeisInj
public import LeanEval.Ore.Sporadic.B3B.H5Basis
import Mathlib.Tactic.Group

/-!
# Building `ConjData G` from explicit relations among 10 elements

Given `t, x_0..x_7, m_0, m_1 ∈ G` with `t³ = 1 ≠ t`, `x_j³ = 1`, `x_j` commuting with `t`,
`x_i x_j = x_j x_i t^{frm i j}` (`i < j`), `m_i` commuting with `t` and the conjugation formulas
`m_i x_j m_i⁻¹ = ∏_k x_k^{(A_i e_j)_k} · t^{c_ij}`, there is a `ConjData G`.
-/

public section

namespace CFSG.LeanEval.Ore.B3B

open scoped commutatorElement Matrix

/-- the `𝔽₃`-valued weights of the alternating form (only the upper triangle is used) -/
@[expose] def frmW (i j : ℕ) : F3 := if h : i < 8 ∧ j < 8 then frm ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

/-- exponent of `x_k` in the image of `x_j` under `genS i` -/
@[expose] def expA (i : Fin 2) (j k : Fin 8) : ℕ := (act (genS i) (Pi.single j 1) k).val

/-- the quadratic correction -/
@[expose] def qC (w : V) : ZMod 3 := w 4 * w 0 + w 5 * w 1 + w 6 * w 2 + w 7 * w 3

/-- exponent of `t` in the image of `x_j` under `⟨v i, genS i⟩` -/
@[expose] def expC (v : Fin 2 → V) (i : Fin 2) (j : Fin 8) : ℕ :=
  (0 + Om (v i) (act (genS i) (Pi.single j 1)) + qC (act (genS i) (Pi.single j 1))).val

section mk

variable {G : Type*} [Group G]

theorem mem_cent_t {G : Type*} [Group G] {t g : G} (h : g * t = t * g) :
    g ∈ Subgroup.centralizer ({t} : Set G) := by
  rw [Subgroup.mem_centralizer_iff]; intro h' hh; rw [Set.mem_singleton_iff] at hh; subst hh
  exact h.symm

/-- the Heisenberg presentation on the centraliser of `t` -/
@[expose] def mkHPres (t : G) (x : Fin 8 → G) (ht3 : t ^ 3 = 1) (hxt : ∀ j, x j * t = t * x j)
    (hx3 : ∀ j, x j ^ 3 = 1)
    (hxx : ∀ i j : Fin 8, i < j → x i * x j = x j * x i * t ^ (frmW i j).val) :
    HPres (Subgroup.centralizer ({t} : Set G)) where
  r i := if h : i < 8 then ⟨x ⟨i, h⟩, mem_cent_t (hxt ⟨i, h⟩)⟩ else 1
  z := ⟨t, mem_cent_t rfl⟩
  ω := frmW
  z3 := Subtype.ext ht3
  zc g := by
    apply Subtype.ext
    have := g.2
    rw [Subgroup.mem_centralizer_iff] at this
    exact (this t (Set.mem_singleton t)).symm
  r3 i := by
    by_cases h : i < 8
    · simp only [h, dite_true]; exact Subtype.ext (hx3 ⟨i, h⟩)
    · simp [h]
  comm i j hij := by
    by_cases hj : j < 8
    · have hi : i < 8 := lt_trans hij hj
      simp only [hi, hj, dite_true]
      apply Subtype.ext
      have h1 := hxx ⟨i, hi⟩ ⟨j, hj⟩ hij
      set a := x ⟨i, hi⟩
      set b := x ⟨j, hj⟩
      set c := t ^ (frmW i j).val
      have hca : c * a = a * c := by
        exact (Commute.pow_left (show Commute t a from (hxt ⟨i, hi⟩).symm) (frmW i j).val).eq
      have hcb : c * b⁻¹ = b⁻¹ * c := by
        exact (Commute.pow_left (show Commute t b from (hxt ⟨j, hj⟩).symm) (frmW i j).val).inv_right.eq
      show a * b * a⁻¹ * b⁻¹ = c
      rw [h1]
      calc b * a * c * a⁻¹ * b⁻¹ = b * (a * c * a⁻¹) * b⁻¹ := by group
        _ = b * c * b⁻¹ := by rw [← hca]; group
        _ = c := by rw [mul_assoc, hcb]; group
    · have : ¬ j < 8 := hj
      simp [this, frmW]


theorem mkHPres_r (t : G) (x : Fin 8 → G) (ht3 : t ^ 3 = 1) (hxt : ∀ j, x j * t = t * x j)
    (hx3 : ∀ j, x j ^ 3 = 1)
    (hxx : ∀ i j : Fin 8, i < j → x i * x j = x j * x i * t ^ (frmW i j).val) (j : Fin 8) :
    (((mkHPres t x ht3 hxt hx3 hxx).r j.val : Subgroup.centralizer ({t} : Set G)) : G) = x j := by
  simp [mkHPres, j.2]

theorem mkHPres_z (t : G) (x : Fin 8 → G) (ht3 : t ^ 3 = 1) (hxt : ∀ j, x j * t = t * x j)
    (hx3 : ∀ j, x j ^ 3 = 1)
    (hxx : ∀ i j : Fin 8, i < j → x i * x j = x j * x i * t ^ (frmW i j).val) :
    (((mkHPres t x ht3 hxt hx3 hxx).z : Subgroup.centralizer ({t} : Set G)) : G) = t := rfl

theorem coe_phi (t : G) (x : Fin 8 → G) (ht3 : t ^ 3 = 1) (hxt : ∀ j, x j * t = t * x j)
    (hx3 : ∀ j, x j ^ 3 = 1)
    (hxx : ∀ i j : Fin 8, i < j → x i * x j = x j * x i * t ^ (frmW i j).val) (w : V) (a : F3) :
    ((((mkHPres t x ht3 hxt hx3 hxx).P 8 (HPres.ext 8 w) * (mkHPres t x ht3 hxt hx3 hxx).zp a :
      Subgroup.centralizer ({t} : Set G))) : G) =
      x 0 ^ (w 0).val * x 1 ^ (w 1).val * x 2 ^ (w 2).val * x 3 ^ (w 3).val * x 4 ^ (w 4).val *
        x 5 ^ (w 5).val * x 6 ^ (w 6).val * x 7 ^ (w 7).val * t ^ a.val := by
  have h0 := mkHPres_r t x ht3 hxt hx3 hxx
  simp only [Subgroup.coe_mul]
  simp only [HPres.P, List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
    List.nil_append, List.prod_append, List.prod_cons, List.prod_nil, HPres.rp, HPres.zp,
    Subgroup.coe_mul, Subgroup.coe_pow, Subgroup.coe_one, mul_one, one_mul, zero_add]
  have e : ∀ k : Fin 8, (((mkHPres t x ht3 hxt hx3 hxx).r k.val : Subgroup.centralizer ({t} : Set G)) : G) = x k :=
    h0
  simp only [HPres.ext]
  have := e 0; have := e 1; have := e 2; have := e 3; have := e 4; have := e 5; have := e 6; have := e 7
  simp_all [mkHPres]


/-- the homomorphism `Heis A → K` of a Heisenberg presentation, transported along `altForm H 8 = A` -/
@[expose, irreducible] def homOf {K : Type*} [Group K] (H : HPres K) (A : AltForm V) (hA : HPres.altForm H 8 = A) :
    Heis A →* K := hA ▸ HPres.heisHom H 8

theorem homOf_apply {K : Type*} [Group K] (H : HPres K) (A : AltForm V) (hA : HPres.altForm H 8 = A)
    (y : Heis A) : homOf H A hA y = H.P 8 (HPres.ext 8 y.v) * H.zp (y.a + HPres.qv H 8 y.v) := by
  subst hA; with_unfolding_all rfl

theorem homOf_injective {K : Type*} [Group K] (H : HPres K) (A : AltForm V)
    (hA : HPres.altForm H 8 = A) (hz1 : H.z ≠ 1) (hnd : A.B.Nondegenerate) :
    Function.Injective (homOf H A hA) := by
  subst hA; unfold homOf; exact HPres.heisHom_injective H 8 hz1 hnd

theorem homOf_cen {K : Type*} [Group K] (H : HPres K) (A : AltForm V) (hA : HPres.altForm H 8 = A)
    (c : F3) : homOf H A hA (Heis.cen c) = H.zp c := by
  subst hA; unfold homOf; exact HPres.heisHom_cen H 8 c

theorem homOf_single {K : Type*} [Group K] (H : HPres K) (A : AltForm V) (hA : HPres.altForm H 8 = A)
    (i : Fin 8) : homOf H A hA ⟨Pi.single i 1, 0⟩ = H.r i.val := by
  subst hA; unfold homOf; exact HPres.heisHom_single H 8 i

theorem altForm_ext (A A' : AltForm V) (h : A.B = A'.B) : A = A' := by
  cases A; cases A'; simp_all

theorem altForm_frm (H : HPres G) (hω : H.ω = frmW) : HPres.altForm H 8 = frmA := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  have key : ∀ v w : V, HPres.Bv H 8 v w = Om v w := by
    intro v w
    simp [HPres.Bv, HPres.S, Finset.sum_range_succ, HPres.ext, hω, frmW, Om, frm, Matrix.mulVec,
      dotProduct, Fin.sum_univ_succ]
    linear_combination (-(v 4 * w 0 + v 5 * w 1 + v 6 * w 2 + v 7 * w 3)) * h3
  apply altForm_ext
  apply LinearMap.ext₂
  intro v w
  rw [HPres.altForm_B, frmA_B]
  exact key v w

theorem qv_frm (H : HPres G) (hω : H.ω = frmW) (w : V) : HPres.qv H 8 w = qC w := by
  simp [HPres.qv, HPres.S, Finset.sum_range_succ, HPres.ext, hω, frmW, qC, frm]

theorem mkHPres_alt (t : G) (x : Fin 8 → G) (ht3 : t ^ 3 = 1) (hxt : ∀ j, x j * t = t * x j)
    (hx3 : ∀ j, x j ^ 3 = 1)
    (hxx : ∀ i j : Fin 8, i < j → x i * x j = x j * x i * t ^ (frmW i j).val) :
    HPres.altForm (mkHPres t x ht3 hxt hx3 hxx) 8 = frmA :=
  altForm_frm (mkHPres t x ht3 hxt hx3 hxx) rfl

theorem mkHPres_qv (t : G) (x : Fin 8 → G) (ht3 : t ^ 3 = 1) (hxt : ∀ j, x j * t = t * x j)
    (hx3 : ∀ j, x j ^ 3 = 1)
    (hxx : ∀ i j : Fin 8, i < j → x i * x j = x j * x i * t ^ (frmW i j).val) (w : V) :
    HPres.qv (mkHPres t x ht3 hxt hx3 hxx) 8 w = qC w :=
  qv_frm (mkHPres t x ht3 hxt hx3 hxx) rfl w

theorem mkHPres_ne (t : G) (x : Fin 8 → G) (ht3 : t ^ 3 = 1) (hxt : ∀ j, x j * t = t * x j)
    (hx3 : ∀ j, x j ^ 3 = 1)
    (hxx : ∀ i j : Fin 8, i < j → x i * x j = x j * x i * t ^ (frmW i j).val) (ht1 : t ≠ 1) :
    (mkHPres t x ht3 hxt hx3 hxx).z ≠ 1 := fun h => ht1 (by
  have := congrArg Subtype.val h
  simpa [mkHPres_z] using this)

theorem mkHPres_ht (t : G) (x : Fin 8 → G) (ht3 : t ^ 3 = 1) (hxt : ∀ j, x j * t = t * x j)
    (hx3 : ∀ j, x j ^ 3 = 1)
    (hxx : ∀ i j : Fin 8, i < j → x i * x j = x j * x i * t ^ (frmW i j).val) :
    (((homOf (mkHPres t x ht3 hxt hx3 hxx) frmA (mkHPres_alt t x ht3 hxt hx3 hxx)) (Heis.cen 1) :
      Subgroup.centralizer ({t} : Set G)) : G) = t := by
  rw [homOf_cen]
  simp only [HPres.zp, mkHPres_z]
  have e : ZMod.val (1 : F3) = 1 := rfl
  rw [e, pow_one]
  exact mkHPres_z t x ht3 hxt hx3 hxx

theorem mkHPres_hbas (t : G) (x : Fin 8 → G) (ht3 : t ^ 3 = 1) (hxt : ∀ j, x j * t = t * x j)
    (hx3 : ∀ j, x j ^ 3 = 1)
    (hxx : ∀ i j : Fin 8, i < j → x i * x j = x j * x i * t ^ (frmW i j).val) (j : Fin 8) :
    (((homOf (mkHPres t x ht3 hxt hx3 hxx) frmA (mkHPres_alt t x ht3 hxt hx3 hxx)) (hbasis j) :
      Subgroup.centralizer ({t} : Set G)) : G) = x j := by
  rw [show hbasis j = ⟨Pi.single j 1, 0⟩ from rfl, homOf_single]
  exact mkHPres_r t x ht3 hxt hx3 hxx j

theorem mkHPres_inj (t : G) (x : Fin 8 → G) (ht3 : t ^ 3 = 1) (hxt : ∀ j, x j * t = t * x j)
    (hx3 : ∀ j, x j ^ 3 = 1)
    (hxx : ∀ i j : Fin 8, i < j → x i * x j = x j * x i * t ^ (frmW i j).val) (ht1 : t ≠ 1) :
    Function.Injective (homOf (mkHPres t x ht3 hxt hx3 hxx) frmA (mkHPres_alt t x ht3 hxt hx3 hxx)) :=
  homOf_injective (mkHPres t x ht3 hxt hx3 hxx) frmA (mkHPres_alt t x ht3 hxt hx3 hxx)
    (mkHPres_ne t x ht3 hxt hx3 hxx ht1) frmA_nondeg

/-- `ConjData G` from a homomorphism into the centraliser of `t` -/
@[expose] def conjDataOfHom (t : G) (x : Fin 8 → G) (m : Fin 2 → G) (v : Fin 2 → V)
    (φ : Heis frmA →* Subgroup.centralizer ({t} : Set G)) (hinj : Function.Injective φ)
    (ht : ((φ (Heis.cen 1) : Subgroup.centralizer ({t} : Set G)) : G) = t)
    (hbas : ∀ j, ((φ (hbasis j) : Subgroup.centralizer ({t} : Set G)) : G) = x j)
    (hmt : ∀ i, m i * t = t * m i)
    (hconj : ∀ i j, m i * x j * (m i)⁻¹ =
      ((φ (iota ⟨v i, genS i⟩ (hbasis j)) : Subgroup.centralizer ({t} : Set G)) : G)) :
    ConjData G where
  φ := (Subgroup.centralizer ({t} : Set G)).subtype.comp φ
  φinj := fun a b h => hinj (Subtype.ext h)
  t := t
  ht := ht
  n := m
  v := v
  ncomm := hmt
  nacts := fun i => acts_of_basis _ (m i) ⟨v i, genS i⟩ (fun j => by
    show m i * ((φ (hbasis j) : Subgroup.centralizer ({t} : Set G)) : G) * (m i)⁻¹ =
      ((φ (iota ⟨v i, genS i⟩ (hbasis j)) : Subgroup.centralizer ({t} : Set G)) : G)
    rw [hbas j]; exact hconj i j)

/-- **`ConjData G` from explicit relations**: see the module docstring. -/
@[expose] noncomputable def conjDataOfRel (t : G) (x : Fin 8 → G) (m : Fin 2 → G) (v : Fin 2 → V)
    (ht3 : t ^ 3 = 1) (ht1 : t ≠ 1) (hx3 : ∀ j, x j ^ 3 = 1) (hxt : ∀ j, x j * t = t * x j)
    (hxx : ∀ i j : Fin 8, i < j → x i * x j = x j * x i * t ^ (frmW i j).val)
    (hmt : ∀ i, m i * t = t * m i)
    (hconj : ∀ i j, m i * x j * (m i)⁻¹ =
      x 0 ^ expA i j 0 * x 1 ^ expA i j 1 * x 2 ^ expA i j 2 * x 3 ^ expA i j 3 * x 4 ^ expA i j 4 *
        x 5 ^ expA i j 5 * x 6 ^ expA i j 6 * x 7 ^ expA i j 7 * t ^ expC v i j) :
    ConjData G :=
  conjDataOfHom t x m v (homOf (mkHPres t x ht3 hxt hx3 hxx) frmA (mkHPres_alt t x ht3 hxt hx3 hxx))
    (by
      intro a b h
      exact mkHPres_inj t x ht3 hxt hx3 hxx ht1 h)
    (mkHPres_ht t x ht3 hxt hx3 hxx)
    (mkHPres_hbas t x ht3 hxt hx3 hxx)
    hmt
    (fun i j => by
      rw [homOf_apply, iota_apply]
      show _ = ((HPres.P _ 8 (HPres.ext 8 (act (genS i) (Pi.single j 1))) *
        HPres.zp _ (0 + Om (v i) (act (genS i) (Pi.single j 1)) +
          HPres.qv (mkHPres t x ht3 hxt hx3 hxx) 8 (act (genS i) (Pi.single j 1))) :
          Subgroup.centralizer ({t} : Set G)) : G)
      rw [mkHPres_qv, coe_phi t x ht3 hxt hx3 hxx, hconj i j]
      rfl)


section api

variable (t : G) (x : Fin 8 → G) (m : Fin 2 → G) (v : Fin 2 → V)
  (ht3 : t ^ 3 = 1) (ht1 : t ≠ 1) (hx3 : ∀ j, x j ^ 3 = 1) (hxt : ∀ j, x j * t = t * x j)
  (hxx : ∀ i j : Fin 8, i < j → x i * x j = x j * x i * t ^ (frmW i j).val)
  (hmt : ∀ i, m i * t = t * m i)
  (hconj : ∀ i j, m i * x j * (m i)⁻¹ =
      x 0 ^ expA i j 0 * x 1 ^ expA i j 1 * x 2 ^ expA i j 2 * x 3 ^ expA i j 3 * x 4 ^ expA i j 4 *
        x 5 ^ expA i j 5 * x 6 ^ expA i j 6 * x 7 ^ expA i j 7 * t ^ expC v i j)

theorem conjDataOfRel_t : (conjDataOfRel t x m v ht3 ht1 hx3 hxt hxx hmt hconj).t = t := rfl
theorem conjDataOfRel_n : (conjDataOfRel t x m v ht3 ht1 hx3 hxt hxx hmt hconj).n = m := rfl
theorem conjDataOfRel_v : (conjDataOfRel t x m v ht3 ht1 hx3 hxt hxx hmt hconj).v = v := rfl

/-- the explicit embedding `φ` sends the standard generators to `x_j` -/
theorem conjDataOfRel_phi_basis (j : Fin 8) :
    (conjDataOfRel t x m v ht3 ht1 hx3 hxt hxx hmt hconj).φ (hbasis j) = x j :=
  mkHPres_hbas t x ht3 hxt hx3 hxx j

/-- the explicit embedding `φ` in coordinates -/
theorem conjDataOfRel_phi_apply (y : Heis frmA) :
    (conjDataOfRel t x m v ht3 ht1 hx3 hxt hxx hmt hconj).φ y =
      x 0 ^ (y.v 0).val * x 1 ^ (y.v 1).val * x 2 ^ (y.v 2).val * x 3 ^ (y.v 3).val *
        x 4 ^ (y.v 4).val * x 5 ^ (y.v 5).val * x 6 ^ (y.v 6).val * x 7 ^ (y.v 7).val *
          t ^ (y.a + qC y.v).val := by
  show ((homOf (mkHPres t x ht3 hxt hx3 hxx) frmA (mkHPres_alt t x ht3 hxt hx3 hxx) y :
    Subgroup.centralizer ({t} : Set G)) : G) = _
  rw [homOf_apply, mkHPres_qv]
  exact coe_phi t x ht3 hxt hx3 hxx y.v _

end api

end mk

end CFSG.LeanEval.Ore.B3B
