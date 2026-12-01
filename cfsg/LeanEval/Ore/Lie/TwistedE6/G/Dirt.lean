module

public import LeanEval.Ore.Lie.TwistedE6.G.DirtConj
public import LeanEval.Ore.Lie.TwistedE6.G.DirtStub
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.ComputeDegree

/-!
# ²E₆ item I2: the dirt property

For `q0 ∈ Rad j` with nonzero `l`-coordinate, the set of `w ∈ Apar j` with
`Ecoord l (y_j(-w) q0 y_j(w)) = 0` has at most `badE6 θ j l` elements.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LeanEval.Ore.GaussAbstract CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
  CFSG.LieType.Steinberg CFSG.LieType.Steinberg.Minuscule CFSG.LieType.CurtisTits
  CFSG.LieType.Steinberg.TwistedE6 CFSG.LieType.RootSystem CFSG.ClassicalInvolution.ModelFacts
  CFSG.LieType.Universal MinData.Valid

theorem adj_zero : ∀ j l : Fin (Tag.rank .F4), j.val < l.val → l.val ≠ j.val + 1 →
    adj1 j l = 0 ∧ adj2 j l = 0 := by decide +kernel

theorem adj_01 : adj2 ⟨0, by decide⟩ ⟨1, by decide⟩ = 0 := by decide +kernel
theorem adj_23 : adj1 ⟨2, by decide⟩ ⟨3, by decide⟩ = 1 := by decide +kernel

section
variable {k : Type} [Field k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

theorem par_injective (j : Fin (Tag.rank .F4)) : Function.Injective (par (θ := θ) j) := by
  match j with
  | ⟨0, _⟩ => exact fun a b h => h
  | ⟨1, _⟩ => exact fun a b h => h
  | ⟨2, _⟩ => exact fun (a b : fixedFieldE6 θ) h => Subtype.ext h
  | ⟨3, _⟩ => exact fun (a b : fixedFieldE6 θ) h => Subtype.ext h

theorem par_zero (j : Fin (Tag.rank .F4)) : par (θ := θ) j 0 = 0 := by
  match j with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl

open Classical in
theorem affine_roots {F : Type} [Fintype F] (f : F → k) (hf : Function.Injective f) (e0 κ : k)
    (he : e0 ≠ 0) : (Finset.univ.filter fun w : F => e0 + κ * f w = 0).card ≤ 1 := by
  classical
  refine Finset.card_le_one.2 fun a ha b hb => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  by_cases hκ : κ = 0
  · subst hκ; simp at ha; exact absurd ha he
  · apply hf
    have : κ * (f a - f b) = 0 := by linear_combination ha - hb
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hκ
    · exact sub_eq_zero.1 h

open Classical Polynomial in
theorem poly_roots {F : Type} [Field F] [Fintype F] (q : ℕ) (hq : 2 ≤ q) (e0 a b c : F)
    (he : e0 ≠ 0) :
    (Finset.univ.filter fun w : F => e0 + a * w + b * w ^ q + c * w ^ (q + 1) = 0).card ≤ q + 1 := by
  set R : F[X] := C e0 + C a * X + C b * X ^ q + C c * X ^ (q + 1) with hR
  have hc0 : R.coeff 0 = e0 := by
    simp [hR, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    omega
  have hRne : R ≠ 0 := fun h => he (by rw [← hc0, h]; simp)
  have hdeg : R.natDegree ≤ q + 1 := by
    rw [hR]
    have h1 : (C e0 : F[X]).natDegree ≤ q + 1 := (natDegree_C e0).le.trans (by omega)
    have h2 : (C a * X : F[X]).natDegree ≤ q + 1 := by
      have := natDegree_C_mul_X_pow_le a 1
      rw [pow_one] at this
      omega
    have h3 : (C b * X ^ q : F[X]).natDegree ≤ q + 1 :=
      (natDegree_C_mul_X_pow_le b q).trans (by omega)
    have h4 : (C c * X ^ (q + 1) : F[X]).natDegree ≤ q + 1 := natDegree_C_mul_X_pow_le c (q + 1)
    exact natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le h1 h2) h3) h4
  have hsub : (Finset.univ.filter fun w : F => e0 + a * w + b * w ^ q + c * w ^ (q + 1) = 0) ⊆
      R.roots.toFinset := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rw [Multiset.mem_toFinset, mem_roots hRne, IsRoot.def, hR]
    simpa using hw
  exact (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
    ((card_roots' R).trans hdeg))

open Classical in
/-- edges with a single dirt monomial `w` (`(0,1)` and `(2,3)`) -/
theorem bad_affine [Finite k] (j l : Fin (Tag.rank .F4)) (hlj : l ≠ j) {q0 : fixedGroup k θ}
    (hq0 : q0 ∈ Rad (θ := θ) j) (hne : Ecoord l q0 ≠ 0)
    (hz : (adj2 j l = 0) ∨ (∀ w : Apar θ j, par' j w = 0)) :
    ∃ B : Finset (Apar θ j), B.card ≤ 1 ∧
      ∀ w ∉ B, Ecoord l (yy hθ j (-w) * q0 * yy hθ j w) ≠ 0 := by
  haveI : Fintype (Apar θ j) := Fintype.ofFinite _
  obtain ⟨k10, k01, k11, h1, h2, h3⟩ := conj_coord hθ j l (Ne.symm hlj) hq0
  have key : ∀ w : Apar θ j, Ecoord l (yy hθ j (-w) * q0 * yy hθ j w) =
      Ecoord l q0 + k10 * par j w := by
    intro w
    rw [h3 w]
    rcases hz with hz | hz
    · obtain ⟨e2, e3⟩ := h2 hz
      rw [e2, e3]; ring
    · rw [hz w]; ring
  refine ⟨Finset.univ.filter fun w => Ecoord l q0 + k10 * par j w = 0,
    affine_roots (par j) (par_injective j) _ _ hne, fun w hw => ?_⟩
  rw [key]
  simpa using hw

open Classical in
theorem bad_set [Finite k] (hq5 : 5 ≤ Nat.card (fixedFieldE6 θ))
    (hFr : ∀ c, θ c = c ^ Nat.card (fixedFieldE6 θ)) (j l : Fin (Tag.rank .F4)) (hlj : l ≠ j)
    {q0 : fixedGroup k θ} (hq0 : q0 ∈ Rad (θ := θ) j) (hne : Ecoord l q0 ≠ 0) :
    ∃ B : Finset (Apar θ j), B.card ≤ badE6 θ j l ∧
      ∀ w ∉ B, Ecoord l (yy hθ j (-w) * q0 * yy hθ j w) ≠ 0 := by
  haveI : Fintype (Apar θ j) := Fintype.ofFinite _
  obtain ⟨k10, k01, k11, h1, h2, h3⟩ := conj_coord hθ j l (Ne.symm hlj) hq0
  by_cases hlt : l.val < j.val
  · refine ⟨Finset.univ, ?_, fun w hw => absurd (Finset.mem_univ w) hw⟩
    have : badE6 θ j l = Nat.card (Apar θ j) := by
      unfold badE6; rw [if_neg (by omega), if_neg (by omega)]
    rw [this, Finset.card_univ, Nat.card_eq_fintype_card]
  have hjl : j.val < l.val := lt_of_le_of_ne (not_lt.1 hlt) (fun h => hlj (Fin.ext h.symm))
  by_cases hadj : l.val = j.val + 1
  swap
  · obtain ⟨a1, a2⟩ := adj_zero j l hjl hadj
    obtain ⟨e1, e3⟩ := h1 a1
    obtain ⟨e2, -⟩ := h2 a2
    refine ⟨∅, ?_, fun w _ => ?_⟩
    · unfold badE6; rw [if_neg hadj, if_pos hjl]; simp
    · rw [h3 w, e1, e2, e3]; simpa using hne
  have hcases : ∀ j l : Fin (Tag.rank .F4), l.val = j.val + 1 →
      (j = ⟨0, by decide⟩ ∧ l = ⟨1, by decide⟩) ∨ (j = ⟨1, by decide⟩ ∧ l = ⟨2, by decide⟩) ∨
      (j = ⟨2, by decide⟩ ∧ l = ⟨3, by decide⟩) := by decide
  rcases hcases j l hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨B, hB, hB2⟩ := bad_affine hθ ⟨0, by decide⟩ ⟨1, by decide⟩ hlj hq0 hne
      (Or.inl adj_01)
    refine ⟨B, hB.trans (le_of_eq ?_), hB2⟩
    unfold badE6; simp
  · have hq2 : 2 ≤ Nat.card (fixedFieldE6 θ) := by omega
    have hP := @poly_roots k _ (inferInstanceAs (Fintype (Apar θ ⟨1, by decide⟩)))
      (Nat.card (fixedFieldE6 θ)) hq2 (Ecoord ⟨2, by decide⟩ q0) k10 k01 k11 hne
    have hb : badE6 θ ⟨1, by decide⟩ ⟨2, by decide⟩ = Nat.card (fixedFieldE6 θ) + 1 := by
      unfold badE6; simp
    refine ⟨Finset.univ.filter fun w : Apar θ ⟨1, by decide⟩ =>
      Ecoord ⟨2, by decide⟩ q0 + k10 * (show k from w) +
        k01 * (show k from w) ^ Nat.card (fixedFieldE6 θ) +
        k11 * (show k from w) ^ (Nat.card (fixedFieldE6 θ) + 1) = 0, hP.trans hb.ge, fun w hw => ?_⟩
    rw [h3 w]
    intro h0
    refine hw (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
    have e : par' ⟨1, by decide⟩ w = (show k from w) ^ Nat.card (fixedFieldE6 θ) := hFr _
    rw [e] at h0
    have h0' : Ecoord ⟨2, by decide⟩ q0 + k10 * (show k from w) +
        k01 * (show k from w) ^ Nat.card (fixedFieldE6 θ) +
        k11 * ((show k from w) * (show k from w) ^ Nat.card (fixedFieldE6 θ)) = 0 := h0
    rw [pow_succ']
    linear_combination h0'
  · obtain ⟨B, hB, hB2⟩ := bad_affine hθ ⟨2, by decide⟩ ⟨3, by decide⟩ hlj hq0 hne
      (Or.inr fun w => rfl)
    refine ⟨B, hB.trans (le_of_eq ?_), hB2⟩
    unfold badE6; simp

theorem dirt_of_core {G : Type*} [Group G] {n : ℕ} {A : Fin n → Type} [∀ j, Field (A j)]
    (C : GaussCore G n A)
    (hcore : ∀ (j k : Fin n), k ≠ j → ∀ {U : G} {b : A j} {bk : A k},
      C.Coord j U b → C.Coord k U bk → bk ≠ 0 →
      ∃ B : Finset (A j), B.card ≤ C.bad j k ∧ ∀ w ∉ B, ∀ c : A k,
        C.Coord k (C.y j (-w) * (U * C.x j (-b)) * C.y j w) c → c ≠ 0) :
    DirtProp C := by
  intro j k hkj U b bk hb hbk hne
  obtain ⟨B, hBc, hB⟩ := hcore j k hkj hb hbk hne
  refine ⟨B, hBc, fun w h hh b' hw => ?_⟩
  obtain ⟨q0, hq0, hU⟩ := hb
  have hUq : U * C.x j (-b) = q0 := by
    rw [hU, mul_assoc, ← C.x_add, add_neg_cancel, C.x_zero, mul_one]
  have hV : C.y j (-w) * (U * C.x j (-b)) * C.y j w ∈ C.Rad j := by
    rw [hUq, GaussCore.y_neg]
    have := C.conj_rad j (C.y_mem_levi j (-w)) hq0
    rwa [GaussCore.y_neg, inv_inv] at this
  obtain ⟨c, hc⟩ := GaussCore.Coord.exists (C := C) (k := k) (C.rad_le_pos j hV)
  have hc0 := hB w hw c hc
  obtain ⟨ε, hε⟩ := GaussCore.Coord.torus (C := C) (k := k) (T := h⁻¹) (inv_mem hh)
  have h1 := hε _ _ hc
  rw [inv_inv] at h1
  refine ⟨(ε : A k) * c, mul_ne_zero ε.ne_zero hc0, ?_⟩
  exact GaussCore.Coord.mul_x (C := C) hkj.symm h1 b'

theorem par_eq_zero (j : Fin (Tag.rank .F4)) {c : Apar θ j} (h : par j c = 0) : c = 0 :=
  par_injective j (h.trans (par_zero j).symm)

/-- **Item I2.** -/
theorem e6t_dirt [Finite k] (hq : q0E6 ≤ Nat.card (fixedFieldE6 θ))
    (hFr : ∀ c, θ c = c ^ Nat.card (fixedFieldE6 θ)) : DirtProp (e6tCore hθ (badE6 θ)) := by
  refine dirt_of_core _ ?_
  intro j l hlj U b bl hb hbl hne
  set D := e6tCore hθ (badE6 θ) with hD
  obtain ⟨q0, hq0, hU⟩ := hb
  have hUq : U * D.x j (-b) = q0 := by
    rw [hU, mul_assoc, ← D.x_add, add_neg_cancel, D.x_zero, mul_one]
  obtain ⟨c0, hc0⟩ := GaussCore.Coord.exists (C := D) (k := l) (D.rad_le_pos _ hq0)
  have e1 := coordT_E hθ l hc0
  have hU1 : D.Coord l U c0 := by
    rw [hU]; exact GaussCore.Coord.mul_x (C := D) hlj.symm hc0 b
  have e2 := coordT_E hθ l hU1
  have e3 := coordT_E hθ l hbl
  have hEq : Ecoord l q0 = par l bl := by rw [e1, ← e3, e2]
  have hne' : Ecoord l q0 ≠ 0 := by
    rw [hEq]; intro h0; exact hne (par_eq_zero l h0)
  obtain ⟨B, hBc, hB⟩ := bad_set hθ hq hFr j l hlj hq0 hne'
  refine ⟨B, hBc, fun w hw c hc => ?_⟩
  rw [hUq] at hc
  have := coordT_E hθ l hc
  intro hc0'
  refine hB w hw (this.trans ?_)
  rw [hc0']; exact par_zero l

end

end CFSG.LeanEval.Ore.TwistedE6Core
