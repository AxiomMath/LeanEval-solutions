module

public import LeanEval.Ore.Lie.TwistedE6.G.SU6Act

/-!
# Transitivity of the Levi-contained unitary root elements on isotropic vectors (char 2)

`HuL` is the subgroup of `SU₆ θ` whose image lies in `LeviN 0`.  It contains the root elements, and
acts transitively (up to a scalar) on nonzero isotropic vectors.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LieType.Steinberg.Minuscule CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Universal CFSG.ClassicalInvolution.ModelFacts CFSG.LieType.Steinberg Matrix
open scoped MatrixGroups

variable {k : Type} [Field k] [Finite k] {θ : k →+* k}

/-- the part of `SU₆` that lands in the Levi -/
@[expose] def HuL (θ : k →+* k) (hθ : ∀ c, θ (θ c) = c) : Subgroup (SU6 θ) :=
  (LeviN k θ (nf 0) hθ).comap (su6Hom θ)

/-- action of an element of `SU₆` on a vector -/
@[expose] def actV (w : SU6 θ) (v : Fin 6 → k) : Fin 6 → k :=
  ((w : SL(6, k)) : Matrix (Fin 6) (Fin 6) k) *ᵥ v

theorem actV_mul (w w' : SU6 θ) (v : Fin 6 → k) : actV (w * w') v = actV w (actV w' v) := by
  simp only [actV, Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mulVec_mulVec]

/-- the hermitian form `x ↦ ∑ θ(x_r) x_{5-r}` -/
@[expose] def formV (θ : k →+* k) (v : Fin 6 → k) : k := ∑ r : Fin 6, θ (v r) * v r.rev

theorem formV_eq (v : Fin 6 → k) :
    formV θ v = (fun r => θ (v r)) ⬝ᵥ (Gc k *ᵥ v) := by
  simp only [formV, dotProduct, Matrix.mulVec, Gc, Matrix.of_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1
  rw [Finset.sum_eq_single r.rev]
  · simp [Fin.val_rev]; omega
  · intro b _ hb
    have : ¬ ((r : ℕ) + b = 5) := fun h => hb (Fin.ext (by simp [Fin.val_rev]; omega))
    simp [this]
  · simp

theorem formV_actV (h2 : (2 : k) = 0) (w : SU6 θ) (v : Fin 6 → k) : formV θ (actV w v) = formV θ v := by
  have hw := (mem_SU6_iff h2 (w : SL(6, k))).1 w.2
  rw [formV_eq, formV_eq, actV]
  have e1 : (fun r => θ ((((w : SL(6, k)) : Matrix (Fin 6) (Fin 6) k) *ᵥ v) r)) =
      ((((w : SL(6, k)) : Matrix (Fin 6) (Fin 6) k).map θ)) *ᵥ (fun r => θ (v r)) := by
    funext r; simp [Matrix.mulVec, dotProduct, map_sum]
  rw [e1, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, hw]

variable (h2 : (2 : k) = 0) (hθ : ∀ c, θ (θ c) = c)

/-- the fixed-root unitary root element `1 + c E_{ab}` (`a + b = 5`, `θ c = c`) -/
@[expose] def fixEl (a b : Fin 6) (hab : a ≠ b) (hs : a.val + b.val = 5) (c : k) (hc : θ c = c) :
    SU6 θ := ⟨tv6 a b hab c, tv6_fixed_mem h2 a b hab hs c hc⟩

/-- the paired unitary root element `(1 + c E_{ab})(1 + θ c E_{5-b,5-a})` -/
@[expose] def pairEl (a b : Fin 6) (hab : a ≠ b) (c : k) : SU6 θ :=
  ⟨_, tv6_pair_mem h2 hθ a b hab c⟩

theorem fixEl_mem (a b : Fin 6) (hab : a ≠ b) (hs : a.val + b.val = 5) (c : k) (hc : θ c = c) :
    fixEl h2 a b hab hs c hc ∈ HuL θ hθ := fix_mem_levi h2 hθ a b hab hs c hc

theorem pairEl_mem (a b : Fin 6) (hab : a ≠ b) (hs : a.val + b.val ≠ 5) (c : k) :
    pairEl h2 hθ a b hab c ∈ HuL θ hθ := pair_mem_levi h2 hθ a b hab hs c

theorem actV_fixEl (a b : Fin 6) (hab : a ≠ b) (hs : a.val + b.val = 5) (c : k) (hc : θ c = c)
    (v : Fin 6 → k) : actV (fixEl h2 a b hab hs c hc) v = v + Pi.single a (c * v b) :=
  tv6_mulVec a b hab c v

theorem actV_pairEl (a b : Fin 6) (hab : a ≠ b) (c : k) (v : Fin 6 → k) :
    actV (pairEl h2 hθ a b hab c) v =
      v + Pi.single a (c * v b) + Pi.single b.rev (θ c * v a.rev) := by
  show (((tv6 a b hab c * tv6 b.rev a.rev (fun h => hab (Fin.rev_injective h).symm) (θ c) :
    SL(6, k)) : Matrix (Fin 6) (Fin 6) k)) *ᵥ v = _
  rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, tv6_mulVec, tv6_mulVec]
  have : (v + Pi.single b.rev (θ c * v a.rev) : Fin 6 → k) b = v b := by
    simp [Pi.single_apply, (rev_ne_self b).symm]
  rw [this, add_assoc, add_comm (Pi.single b.rev _), ← add_assoc]

theorem add_self_char2 (h2 : (2 : k) = 0) (x : k) : x + x = 0 := by rw [← two_mul, h2, zero_mul]

include h2 hθ in
theorem step0 (v : Fin 6 → k) (hv : v ≠ 0) : ∃ w ∈ HuL θ hθ, (actV w v) 0 ≠ 0 := by
  by_cases h0 : v 0 = 0
  · obtain ⟨b, hb⟩ : ∃ b, v b ≠ 0 := by
      by_contra hcon; exact hv (funext fun i => by simpa using fun h => hcon ⟨i, h⟩)
    have hb0 : b ≠ 0 := fun e => hb (e ▸ h0)
    fin_cases b
    · exact absurd rfl hb0
    · refine ⟨pairEl h2 hθ 0 1 (by decide) 1, pairEl_mem h2 hθ _ _ _ (by decide) _, ?_⟩
      rw [actV_pairEl]; simp [Pi.single_apply, h0]; exact hb
    · refine ⟨pairEl h2 hθ 0 2 (by decide) 1, pairEl_mem h2 hθ _ _ _ (by decide) _, ?_⟩
      rw [actV_pairEl]; simp [Pi.single_apply, h0]; exact hb
    · refine ⟨pairEl h2 hθ 0 3 (by decide) 1, pairEl_mem h2 hθ _ _ _ (by decide) _, ?_⟩
      rw [actV_pairEl]; simp [Pi.single_apply, h0]; exact hb
    · refine ⟨pairEl h2 hθ 0 4 (by decide) 1, pairEl_mem h2 hθ _ _ _ (by decide) _, ?_⟩
      rw [actV_pairEl]; simp [Pi.single_apply, h0]; exact hb
    · refine ⟨fixEl h2 0 5 (by decide) (by decide) 1 (map_one θ), fixEl_mem h2 hθ _ _ _ _ _ _, ?_⟩
      rw [actV_fixEl]; simp [Pi.single_apply, h0]; exact hb
  · exact ⟨1, one_mem _, by simpa [actV] using h0⟩

include h2 hθ in
theorem clear_one (b : Fin 6) (hb0 : b ≠ 0) (hb5 : b ≠ 5) (v : Fin 6 → k) (hv0 : v 0 ≠ 0) :
    ∃ w ∈ HuL θ hθ, (actV w v) 0 = v 0 ∧ (actV w v) b = 0 ∧
      ∀ j, j ≠ b → j ≠ 5 → (actV w v) j = v j := by
  have hs : b.val + (0 : Fin 6).val ≠ 5 := by
    have : b.val ≠ 5 := fun h => hb5 (Fin.ext h)
    simp; omega
  have hrev : (0 : Fin 6).rev = 5 := by decide
  refine ⟨pairEl h2 hθ b 0 hb0 (v b / v 0), pairEl_mem h2 hθ _ _ _ hs _, ?_, ?_, ?_⟩
  · rw [actV_pairEl, hrev]
    simp [Pi.single_apply, hb0.symm]
  · rw [actV_pairEl, hrev]
    simp [Pi.single_apply, hb5]
    rw [div_mul_cancel₀ _ hv0]
    exact add_self_char2 h2 _
  · intro j hj hj5
    rw [actV_pairEl, hrev]
    simp [Pi.single_apply, hj, hj5]

include h2 hθ in
theorem to_e0 (v : Fin 6 → k) (hv : v ≠ 0) (hiso : formV θ v = 0) :
    ∃ w ∈ HuL θ hθ, ∃ l : k, l ≠ 0 ∧ actV w v = Pi.single 0 l := by
  obtain ⟨w0, hw0, hv0⟩ := step0 h2 hθ v hv
  set v0 := actV w0 v with hv0def
  have iso0 : formV θ v0 = 0 := by rw [hv0def, formV_actV h2, hiso]
  obtain ⟨w1, hw1, a1, b1, c1⟩ := clear_one h2 hθ 1 (by decide) (by decide) v0 hv0
  set v1 := actV w1 v0 with hv1def
  have h10 : v1 0 ≠ 0 := by rw [a1]; exact hv0
  obtain ⟨w2, hw2, a2, b2, c2⟩ := clear_one h2 hθ 2 (by decide) (by decide) v1 h10
  set v2 := actV w2 v1 with hv2def
  have h20 : v2 0 ≠ 0 := by rw [a2]; exact h10
  obtain ⟨w3, hw3, a3, b3, c3⟩ := clear_one h2 hθ 3 (by decide) (by decide) v2 h20
  set v3 := actV w3 v2 with hv3def
  have h30 : v3 0 ≠ 0 := by rw [a3]; exact h20
  obtain ⟨w4, hw4, a4, b4, c4⟩ := clear_one h2 hθ 4 (by decide) (by decide) v3 h30
  set v4 := actV w4 v3 with hv4def
  have h40 : v4 0 ≠ 0 := by rw [a4]; exact h30
  have iso4 : formV θ v4 = 0 := by
    rw [hv4def, formV_actV h2, hv3def, formV_actV h2, hv2def, formV_actV h2, hv1def,
      formV_actV h2, iso0]
  have e1 : v4 1 = 0 := by rw [c4 1 (by decide) (by decide), c3 1 (by decide) (by decide),
    c2 1 (by decide) (by decide)]; exact b1
  have e2 : v4 2 = 0 := by rw [c4 2 (by decide) (by decide), c3 2 (by decide) (by decide)]; exact b2
  have e3 : v4 3 = 0 := by rw [c4 3 (by decide) (by decide)]; exact b3
  have e4 : v4 4 = 0 := b4
  set l := v4 0 with hl
  set μ := v4 5 with hμ
  have hform : θ l * μ + θ μ * l = 0 := by
    have := iso4
    simpa [formV, Fin.sum_univ_succ, e1, e2, e3, e4, Fin.rev] using this
  have hl0 : l ≠ 0 := h40
  have hθl : θ l ≠ 0 := fun h => hl0 ((map_eq_zero θ).1 h)
  have hsw : θ μ * l = θ l * μ := by
    have := eq_neg_of_add_eq_zero_right hform
    rw [this, neg_eq_self_char2 h2]
  have hd : θ (μ / l) = μ / l := by
    rw [map_div₀, div_eq_div_iff hθl hl0, hsw, mul_comm]
  have hdl : μ / l * l = μ := div_mul_cancel₀ _ hl0
  refine ⟨fixEl h2 5 0 (by decide) (by decide) (μ / l) hd * w4 * w3 * w2 * w1 * w0,
    mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (fixEl_mem h2 hθ _ _ _ _ _ _) hw4) hw3) hw2) hw1)
      hw0, l, hl0, ?_⟩
  rw [actV_mul, actV_mul, actV_mul, actV_mul, actV_mul, actV_fixEl]
  have hv4' : actV w4 (actV w3 (actV w2 (actV w1 (actV w0 v)))) = v4 := rfl
  rw [hv4']
  funext j
  fin_cases j
  · simp [v4, hl]
  · simp [e1, Pi.single_apply]
  · simp [e2, Pi.single_apply]
  · simp [e3, Pi.single_apply]
  · simp [e4, Pi.single_apply]
  · have h5 : v4 5 + v4 5 / v4 0 * v4 0 = 0 := by
      rw [div_mul_cancel₀ _ hl0]; exact add_self_char2 h2 _
    simpa [Pi.single_apply] using h5

end CFSG.LeanEval.Ore.TwistedE6Core
