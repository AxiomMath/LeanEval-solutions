module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.Warning
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! # Zeros of a quadratic map between elementary abelian `p`-groups (via Warning) — node
`kt-zerochange` -/

public section

namespace NikolovSegal.KeyThm

section QuadHelpers

variable {p : ℕ} [Fact p.Prime] {V W : Type*} [AddCommGroup V] [AddCommGroup W]
  [Module (ZMod p) V] [Module (ZMod p) W]

lemma hom_smul' (f : V →+ W) (t : ZMod p) (x : V) : f (t • x) = t • f x := by
  have h : ∀ (y : ZMod p) (z : V), y • z = y.val • z := fun y z => by
    conv_lhs => rw [← ZMod.natCast_zmod_val y]
    rw [Nat.cast_smul_eq_nsmul]
  have h' : ∀ (y : ZMod p) (z : W), y • z = y.val • z := fun y z => by
    conv_lhs => rw [← ZMod.natCast_zmod_val y]
    rw [Nat.cast_smul_eq_nsmul]
  rw [h t x, h' t (f x), map_nsmul]

/-- coordinates of `F` are polynomials of total degree `≤ 2` -/
def IsQ {ι κ : Type*} (c : Module.Basis κ (ZMod p) W) (F : (ι → ZMod p) → W) : Prop :=
  ∀ k, ∃ f : MvPolynomial ι (ZMod p), f.totalDegree ≤ 2 ∧
    ∀ z, MvPolynomial.eval z f = c.repr (F z) k

lemma IsQ.zero {ι κ : Type*} (c : Module.Basis κ (ZMod p) W) :
    IsQ c (fun _ : ι → ZMod p => (0 : W)) := fun k => ⟨0, by simp, by simp⟩

lemma IsQ.add {ι κ : Type*} {c : Module.Basis κ (ZMod p) W} {F G : (ι → ZMod p) → W}
    (hF : IsQ c F) (hG : IsQ c G) : IsQ c (fun z => F z + G z) := by
  intro k
  obtain ⟨f, hf, hfe⟩ := hF k
  obtain ⟨g, hg, hge⟩ := hG k
  refine ⟨f + g, (MvPolynomial.totalDegree_add _ _).trans (max_le hf hg), fun z => ?_⟩
  simp [hfe, hge]

lemma deg_CX {ι : Type*} (r : ZMod p) (a : ι) :
    (MvPolynomial.C r * MvPolynomial.X a : MvPolynomial ι (ZMod p)).totalDegree ≤ 2 := by
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have := MvPolynomial.totalDegree_X (R := ZMod p) a
  simp [this]

lemma deg_CX2 {ι : Type*} (r : ZMod p) (a : ι) :
    (MvPolynomial.C r * MvPolynomial.X a ^ 2 : MvPolynomial ι (ZMod p)).totalDegree ≤ 2 := by
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  refine (add_le_add (le_of_eq (MvPolynomial.totalDegree_C r)) (MvPolynomial.totalDegree_pow _ _)).trans ?_
  have := MvPolynomial.totalDegree_X (R := ZMod p) a
  simp [this]

lemma deg_XCX {ι : Type*} (r : ZMod p) (a b : ι) :
    (MvPolynomial.X a * (MvPolynomial.C r * MvPolynomial.X b) : MvPolynomial ι (ZMod p)).totalDegree
      ≤ 2 := by
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h1 := MvPolynomial.totalDegree_X (R := ZMod p) a
  have h2 := MvPolynomial.totalDegree_mul (MvPolynomial.C r : MvPolynomial ι (ZMod p)) (MvPolynomial.X b)
  have h3 := MvPolynomial.totalDegree_X (R := ZMod p) b
  simp at h2
  omega

lemma symm_D (E : V → W) (D : V →+ V →+ W)
    (hE : ∀ x y, E (x + y) = E x + E y + D x y) (x y : V) : D x y = D y x := by
  have h1 := hE x y
  have h2 := hE y x
  rw [add_comm y x, h1, add_comm (E y)] at h2
  exact add_left_cancel h2

lemma diag_poly (hV : ∀ x : V, p • x = 0) (hW : ∀ w : W, p • w = 0)
    (E : V → W) (D : V →+ V →+ W) (h0 : E 0 = 0)
    (hE : ∀ x y, E (x + y) = E x + E y + D x y) (e : V) :
    ∃ u v : W, ∀ t : ZMod p, E (t • e) = t • u + t ^ 2 • v := by
  by_cases hp : p = 2
  · subst hp
    have hDee : D e e = 0 := by
      have hxx : e + e = 0 := by rw [← two_nsmul]; exact hV e
      have h := hE e e
      rw [hxx, h0] at h
      have h2 : E e + E e = 0 := by rw [← two_nsmul]; exact hW _
      rw [h2, zero_add] at h
      exact h.symm
    refine ⟨E e, 0, fun t => ?_⟩
    have ht : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by intro t; fin_cases t <;> first | (left; rfl) | (right; rfl)
    rcases ht t with rfl | rfl <;> simp [h0]
  · have h2 : (2 : ZMod p) ≠ 0 := by
      intro h
      have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
      rw [ZMod.natCast_eq_zero_iff] at h'
      exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 h')
    set h : ZMod p := (2 : ZMod p)⁻¹ with hh
    have hh2 : h * 2 = 1 := inv_mul_cancel₀ h2
    have key : ∀ d : W, h • (d + d) = d := by
      intro d
      rw [← two_smul (ZMod p) d, smul_smul, hh2, one_smul]
    let A : V → W := fun x => E x - h • D x x
    have hA : ∀ x y, A (x + y) = A x + A y := by
      intro x y
      have hs := symm_D E D hE x y
      have e1 : D (x + y) (x + y) = D x x + (D x y + D x y) + D y y := by
        simp only [map_add, AddMonoidHom.add_apply]; rw [← hs]; abel
      simp only [A]
      rw [hE, e1, smul_add, smul_add, key]
      abel
    let Ah : V →+ W := AddMonoidHom.mk' A hA
    refine ⟨E e - h • D e e, h • D e e, fun t => ?_⟩
    have h1 : A (t • e) = t • A e := hom_smul' Ah t e
    have h2' : D (t • e) (t • e) = t ^ 2 • D e e := by
      have a1 : D (t • e) (t • e) = t • D e (t • e) := hom_smul' (D.flip (t • e)) t e
      rw [a1, hom_smul' (D e) t e, smul_smul, sq]
    simp only [A] at h1
    rw [h2'] at h1
    rw [sub_eq_iff_eq_add.1 h1]
    module

lemma deg_CX1 {ι : Type*} (r : ZMod p) (a : ι) :
    (MvPolynomial.C r * MvPolynomial.X a : MvPolynomial ι (ZMod p)).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have := MvPolynomial.totalDegree_X (R := ZMod p) a
  simp [this]

lemma isQ_sum {ι κ : Type*} [DecidableEq ι] (c : Module.Basis κ (ZMod p) W) (e : ι → V)
    (E : V → W) (D : V →+ V →+ W) (h0 : E 0 = 0)
    (hE : ∀ x y, E (x + y) = E x + E y + D x y)
    (hdiag : ∀ a, ∃ u v : W, ∀ t : ZMod p, E (t • e a) = t • u + t ^ 2 • v)
    (s : Finset ι) :
    IsQ c (fun z : ι → ZMod p => E (∑ a ∈ s, z a • e a)) := by
  induction s using Finset.induction_on with
  | empty => simpa [h0] using IsQ.zero (ι := ι) c
  | insert a s ha ih =>
    have h1 : IsQ c (fun z : ι → ZMod p => E (z a • e a)) := by
      obtain ⟨u, v, huv⟩ := hdiag a
      intro k
      refine ⟨MvPolynomial.C (c.repr u k) * MvPolynomial.X a
        + MvPolynomial.C (c.repr v k) * MvPolynomial.X a ^ 2, ?_, fun z => ?_⟩
      · exact (MvPolynomial.totalDegree_add _ _).trans (max_le (deg_CX _ _) (deg_CX2 _ _))
      · simp [huv]; ring
    have h2 : IsQ c (fun z : ι → ZMod p => D (z a • e a) (∑ b ∈ s, z b • e b)) := by
      intro k
      refine ⟨MvPolynomial.X a *
        ∑ b ∈ s, MvPolynomial.C (c.repr (D (e a) (e b)) k) * MvPolynomial.X b, ?_, fun z => ?_⟩
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have h3 : (∑ b ∈ s, MvPolynomial.C (c.repr (D (e a) (e b)) k) * MvPolynomial.X b :
            MvPolynomial ι (ZMod p)).totalDegree ≤ 1 :=
          (MvPolynomial.totalDegree_finset_sum _ _).trans
            (Finset.sup_le fun b _ => deg_CX1 _ _)
        have := MvPolynomial.totalDegree_X (R := ZMod p) a
        omega
      · have : D (z a • e a) (∑ b ∈ s, z b • e b) = z a • ∑ b ∈ s, z b • D (e a) (e b) := by
          rw [show D (z a • e a) (∑ b ∈ s, z b • e b) = (D.flip (∑ b ∈ s, z b • e b)) (z a • e a)
            from rfl, hom_smul']
          simp [map_sum, hom_smul']
        simp only [this, map_smul, map_sum, Finsupp.smul_apply, Finsupp.coe_finset_sum,
          Finset.sum_apply, smul_eq_mul, MvPolynomial.eval_mul, MvPolynomial.eval_X,
          MvPolynomial.eval_sum, MvPolynomial.eval_C]
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    have h3 := IsQ.add (IsQ.add h1 ih) h2
    intro k
    obtain ⟨f, hf, hfe⟩ := h3 k
    refine ⟨f, hf, fun z => ?_⟩
    refine (hfe z).trans ?_
    show c.repr (E (z a • e a) + E _ + D _ _) k = c.repr (E (∑ _ ∈ insert a s, _)) k
    rw [Finset.sum_insert ha, hE]

end QuadHelpers

lemma quad_zeros_aux {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Finite V] [Finite W]
    (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] [Module (ZMod p) W]
    (hV : ∀ x : V, p • x = 0) (hW : ∀ w : W, p • w = 0)
    (E : V → W) (D : V →+ V →+ W) (h0 : E 0 = 0)
    (hE : ∀ x y, E (x + y) = E x + E y + D x y) :
    Nat.card V ≤ Nat.card W ^ 2 * Nat.card {x : V // E x = 0} := by
  classical
  haveI : Fintype V := Fintype.ofFinite V
  haveI : Fintype W := Fintype.ofFinite W
  haveI : Module.Finite (ZMod p) V := Module.Finite.of_finite
  haveI : Module.Finite (ZMod p) W := Module.Finite.of_finite
  have b := Module.finBasis (ZMod p) V
  have c := Module.finBasis (ZMod p) W
  generalize Module.finrank (ZMod p) V = n at b
  generalize Module.finrank (ZMod p) W = r at c
  have hcV : Nat.card V = p ^ n := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p) (V := V), ZMod.card,
      Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hcW : Nat.card W = p ^ r := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p) (V := W), ZMod.card,
      Module.finrank_eq_card_basis c, Fintype.card_fin]
  have hZ : 1 ≤ Nat.card {x : V // E x = 0} :=
    Nat.card_pos_iff.2 ⟨⟨⟨0, h0⟩⟩, inferInstance⟩
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  rw [hcV, hcW]
  by_cases hn2 : n ≤ 2 * r
  · calc p ^ n ≤ p ^ (2 * r) := Nat.pow_le_pow_right hp0 hn2
      _ = (p ^ r) ^ 2 * 1 := by rw [← pow_mul, mul_comm, mul_one]
      _ ≤ _ := Nat.mul_le_mul_left _ hZ
  · rw [not_le] at hn2
    have hq : IsQ c (fun z : Fin n → ZMod p => E (∑ a ∈ Finset.univ, z a • b a)) :=
      isQ_sum c b E D h0 hE (fun a => diag_poly hV hW E D h0 hE (b a)) Finset.univ
    choose f hdeg hev using hq
    have hSd : ∑ k, (f k).totalDegree ≤ 2 * r := by
      calc ∑ k, (f k).totalDegree ≤ ∑ _k : Fin r, 2 := Finset.sum_le_sum fun k _ => hdeg k
        _ = 2 * r := by simp [mul_comm]
    have hw := warning_card_zeros (K := ZMod p) f (by simp only [Fintype.card_fin]; omega)
      ⟨0, fun k => by rw [hev k 0]; simp [h0]⟩
    have hequiv : {z : Fin n → ZMod p // ∀ k, MvPolynomial.eval z (f k) = 0} ≃
        {x : V // E x = 0} := by
      refine Equiv.subtypeEquiv b.equivFun.symm (fun z => ?_)
      simp only [hev, Module.Basis.equivFun_symm_apply]
      constructor
      · intro h
        apply c.repr.injective
        ext k
        simpa using h k
      · intro h k
        have h' : E (∑ a, z a • b a) = 0 := by
          rw [← Module.Basis.equivFun_symm_apply]; exact h
        simp only [h', map_zero, Finsupp.coe_zero, Pi.zero_apply]
    have hcard : Nat.card {z : Fin n → ZMod p // ∀ k, MvPolynomial.eval z (f k) = 0} =
        Nat.card {x : V // E x = 0} := Nat.card_congr hequiv
    have hw2 : Fintype.card (ZMod p) ^ (Fintype.card (Fin n) - ∑ i, (f i).totalDegree) ≤
        Nat.card {z : Fin n → ZMod p // ∀ k, MvPolynomial.eval z (f k) = 0} := by
      rw [Nat.card_eq_fintype_card]; convert hw
    rw [hcard, ZMod.card, Fintype.card_fin] at hw2
    have hw := hw2
    have h5 : p ^ (n - 2 * r) ≤ Nat.card {x : V // E x = 0} :=
      (Nat.pow_le_pow_right hp0 (Nat.sub_le_sub_left hSd n)).trans hw
    calc p ^ n = p ^ (n - 2 * r) * p ^ (2 * r) := by rw [← pow_add]; congr 1; omega
      _ = p ^ (n - 2 * r) * (p ^ r) ^ 2 := by rw [← pow_mul, mul_comm r 2]
      _ ≤ _ := by rw [mul_comm]; exact Nat.mul_le_mul_left _ h5


/-- A "quadratic" map `E : V → W` between finite elementary abelian `p`-groups (`E 0 = 0` and
`E (x + y) = E x + E y + D x y` with `D` biadditive) has at least `|V| / |W|²` zeros.
Proof: choose `ZMod p`-bases, write the coordinates of `E` as polynomials of total degree `≤ 2`
(for `p = 2` use `D x x = 0`), and apply `warning_card_zeros`. -/
theorem quad_zeros {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Finite V] [Finite W]
    (p : ℕ) [Fact p.Prime] (hV : ∀ x : V, p • x = 0) (hW : ∀ w : W, p • w = 0)
    (E : V → W) (D : V →+ V →+ W) (h0 : E 0 = 0)
    (hE : ∀ x y, E (x + y) = E x + E y + D x y) :
    Nat.card V ≤ Nat.card W ^ 2 * Nat.card {x : V // E x = 0} := by
  classical
  letI : Module (ZMod p) V := AddCommGroup.zmodModule hV
  letI : Module (ZMod p) W := AddCommGroup.zmodModule hW
  exact quad_zeros_aux p hV hW E D h0 hE

end NikolovSegal.KeyThm
