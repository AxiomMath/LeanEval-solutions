module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.E.Torus


/-!
# Node family `lf-E-block`: each simple root subgroup is `StdCover`ed

For `γ = exactNormalAut a σ ε` and a torus element `c = h(κ)` of `ex_torus`:
* `π k = k` (`π = exactPerm τ ε`): `[adjX k t, conj c * γ] = adjX k (a k * κ^d * σ t - t)`;
* `π k ≠ k` (`E6`, `ε` odd): `(conj c * γ)² (adjX k t) = adjX k (a k * σ (a (π k)) * κ^d * σ² t)`
  (here `χ_{π k}(c) = 1`), and `[x, δ²] = [x, δ] [δ x, δ]` (`twComm_mul`, two slots).
Then `sur_a` (exponent `cc = d ≤ 3`, `M = 5` logical factors, `|K| > 12`) chooses the `κ_l`.
For `adjY` use `κ⁻¹` (scalar `(a k)⁻¹ κ^d`).
-/

public noncomputable section

namespace NikolovSegal.Quasisimple.LargeField.E

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley NikolovSegal.Quasisimple.LargeField.A
  NikolovSegal.Quasisimple.LargeField

/-- (`lf-E-act`) Action of a corrected standard automorphism on a simple root element. -/
theorem ex_act_x {τ : Tag} {K : Type} [Field K] (a : Fin τ.rank → Kˣ) (σ : K ≃+* K) (ε : ℕ)
    (c : adjointGroup τ K) (χ : Fin τ.rank → K)
    (hc : ∀ j t, c * adjX τ K j t * c⁻¹ = adjX τ K j (χ j * t)) (j : Fin τ.rank) (t : K) :
    (MulAut.conj c * exactNormalAut τ K a σ ε) (adjX τ K j t) =
      adjX τ K (exactPerm τ ε j) (χ (exactPerm τ ε j) * ((a (exactPerm τ ε j) : K) * σ t)) := by
  rw [MulAut.mul_apply, exactNormalAut_adjX, MulAut.conj_apply, hc]

/-- (`lf-E-act`) Same for `adjY`. -/
theorem ex_act_y {τ : Tag} {K : Type} [Field K] (a : Fin τ.rank → Kˣ) (σ : K ≃+* K) (ε : ℕ)
    (c : adjointGroup τ K) (χ : Fin τ.rank → K)
    (hc : ∀ j t, c * adjY τ K j t * c⁻¹ = adjY τ K j (χ j * t)) (j : Fin τ.rank) (t : K) :
    (MulAut.conj c * exactNormalAut τ K a σ ε) (adjY τ K j t) =
      adjY τ K (exactPerm τ ε j) (χ (exactPerm τ ε j) * ((((a (exactPerm τ ε j))⁻¹ : Kˣ) : K) * σ t)) := by
  rw [MulAut.mul_apply, exactNormalAut_adjY, MulAut.conj_apply, hc]

/-- (`lf-E-perm`) For `E6, E7, E8`, `exactPerm τ ε` is an involution (in fact `1` unless `E6`). -/
theorem ex_perm_sq {τ : Tag} (hτ : IsE τ) (ε : ℕ) (j : Fin τ.rank) :
    exactPerm τ ε (exactPerm τ ε j) = j := by
  rcases hτ with rfl | rfl | rfl
  · have h2 : (TwistTag.E6.perm : Equiv.Perm (Fin Tag.E6.rank)) ^ 2 = 1 := by
      change (Equiv.swap (0 : Fin 6) 5 * Equiv.swap 2 4) ^ 2 = 1
      decide
    have : (TwistTag.E6.perm : Equiv.Perm (Fin Tag.E6.rank)) ^ ε *
        (TwistTag.E6.perm : Equiv.Perm (Fin Tag.E6.rank)) ^ ε = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, h2, one_pow]
    exact congrArg (fun p : Equiv.Perm (Fin Tag.E6.rank) => p j) this
  · rfl
  · rfl

/-- Coefficient of the diagonal automorphism on `X_j` (`sg = false`) / `Y_j` (`sg = true`). -/
@[expose] def acoef {τ : Tag} {K : Type} [Field K] (sg : Bool) (a : Fin τ.rank → Kˣ)
    (j : Fin τ.rank) : K :=
  if sg then (((a j)⁻¹ : Kˣ) : K) else ((a j : Kˣ) : K)

theorem acoef_ne_zero {τ : Tag} {K : Type} [Field K] (sg : Bool) (a : Fin τ.rank → Kˣ)
    (j : Fin τ.rank) : acoef sg a j ≠ 0 := by
  unfold acoef; split_ifs <;> exact Units.ne_zero _

theorem rootElt_add (τ : Tag) (K : Type) [Field K] (sg : Bool) (k : Fin τ.rank) (s t : K) :
    rootElt τ K sg k (s + t) = rootElt τ K sg k s * rootElt τ K sg k t := by
  cases sg
  · exact Subtype.ext (xUnit_add k s t)
  · exact Subtype.ext (Units.ext (yOp_mul_yOp (downTransport τ) k s t).symm)

theorem rootElt_zero (τ : Tag) (K : Type) [Field K] (sg : Bool) (k : Fin τ.rank) :
    rootElt τ K sg k 0 = 1 := by
  cases sg
  · exact Subtype.ext (xUnit_zero k)
  · exact Subtype.ext (Units.ext (yOp_zero k))

theorem rootElt_neg (τ : Tag) (K : Type) [Field K] (sg : Bool) (k : Fin τ.rank) (t : K) :
    (rootElt τ K sg k t)⁻¹ = rootElt τ K sg k (-t) := by
  rw [inv_eq_iff_mul_eq_one, ← rootElt_add, add_neg_cancel, rootElt_zero]

theorem prodFin_rootElt (τ : Tag) (K : Type) [Field K] (sg : Bool) (k : Fin τ.rank) :
    ∀ {n : ℕ} (f : Fin n → K), prodFin (fun i => rootElt τ K sg k (f i)) =
      rootElt τ K sg k (∑ i, f i)
  | 0, f => by simp [prodFin, rootElt_zero]
  | n + 1, f => by
    have ih := prodFin_rootElt τ K sg k (fun i : Fin n => f i.succ)
    simp only [prodFin, List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ, rootElt_add] at ih ⊢
    rw [ih]

/-- `ex_act_x`/`ex_act_y` uniformly. -/
theorem ex_act {τ : Tag} {K : Type} [Field K] (sg : Bool) (a : Fin τ.rank → Kˣ) (σ : K ≃+* K)
    (ε : ℕ) (c : adjointGroup τ K) (χ : Fin τ.rank → K)
    (hc : ∀ j t, c * rootElt τ K sg j t * c⁻¹ = rootElt τ K sg j (χ j * t)) (j : Fin τ.rank)
    (t : K) : (MulAut.conj c * exactNormalAut τ K a σ ε) (rootElt τ K sg j t) =
      rootElt τ K sg (exactPerm τ ε j)
        (χ (exactPerm τ ε j) * (acoef sg a (exactPerm τ ε j) * σ t)) := by
  cases sg
  · exact ex_act_x a σ ε c χ hc j t
  · exact ex_act_y a σ ε c χ hc j t

theorem E6_perm_pow (ε : ℕ) : (TwistTag.E6.perm : Equiv.Perm (Fin Tag.E6.rank)) ^ ε = 1 ∨
    (TwistTag.E6.perm : Equiv.Perm (Fin Tag.E6.rank)) ^ ε = TwistTag.E6.perm := by
  have h2 : (TwistTag.E6.perm : Equiv.Perm (Fin Tag.E6.rank)) ^ 2 = 1 := by
    change (Equiv.swap (0 : Fin 6) 5 * Equiv.swap 2 4) ^ 2 = 1
    decide
  have : (TwistTag.E6.perm : Equiv.Perm (Fin Tag.E6.rank)) ^ ε =
      (TwistTag.E6.perm : Equiv.Perm (Fin Tag.E6.rank)) ^ (ε % 2) := by
    conv_lhs => rw [← Nat.mod_add_div ε 2, pow_add, pow_mul, h2, one_pow, mul_one]
  rw [this]
  rcases Nat.mod_two_eq_zero_or_one ε with h | h <;> rw [h]
  · left; simp
  · right; simp

/-- Two permutations of the form `exactPerm` that both move `k` are inverse at `k`. -/
theorem ex_perm_swap {τ : Tag} (hτ : IsE τ) (ε ε' : ℕ) (k : Fin τ.rank)
    (h : exactPerm τ ε k ≠ k) (h' : exactPerm τ ε' k ≠ k) :
    exactPerm τ ε' (exactPerm τ ε k) = k := by
  rcases hτ with rfl | rfl | rfl
  · change ((TwistTag.E6.perm : Equiv.Perm (Fin Tag.E6.rank)) ^ ε) k ≠ k at h
    change ((TwistTag.E6.perm : Equiv.Perm (Fin Tag.E6.rank)) ^ ε') k ≠ k at h'
    change ((TwistTag.E6.perm : Equiv.Perm (Fin Tag.E6.rank)) ^ ε') (((TwistTag.E6.perm : Equiv.Perm (Fin Tag.E6.rank)) ^ ε) k) = k
    rcases E6_perm_pow ε with e | e <;> rcases E6_perm_pow ε' with e' | e'
    · rw [e] at h; exact absurd rfl h
    · rw [e] at h; exact absurd rfl h
    · rw [e'] at h'; exact absurd rfl h'
    · rw [e, e']
      have := ex_perm_sq (τ := Tag.E6) (Or.inl rfl) 1 k
      simp only [exactPerm, pow_one] at this
      exact this
  · exact absurd rfl h
  · exact absurd rfl h

/-- Torus corrections for both signs, uniformly. -/
theorem ex_torus_sg {τ : Tag} (hτ : IsE τ) : ∃ d : ℕ, 0 < d ∧ d ≤ 3 ∧ ∀ (K : Type) [Field K]
    (sg : Bool) (k : Fin τ.rank) (lam : Kˣ), ∃ h : adjointGroup τ K, ∀ (j : Fin τ.rank) (t : K),
      h * rootElt τ K sg j t * h⁻¹ =
        rootElt τ K sg j ((if j = k then ((lam : K) ^ d) else 1) * t) := by
  obtain ⟨d, h0, h3, H⟩ := ex_torus τ hτ
  refine ⟨d, h0, h3, fun K _ sg k lam => ?_⟩
  cases sg
  · obtain ⟨h, hh⟩ := H K k lam
    refine ⟨h, fun j t => ?_⟩
    have := (hh j t).1
    simpa [rootElt, Units.val_pow_eq_pow_val] using this
  · obtain ⟨h, hh⟩ := H K k lam⁻¹
    refine ⟨h, fun j t => ?_⟩
    have := (hh j t).2
    simpa [rootElt, Units.val_pow_eq_pow_val, inv_pow] using this

end NikolovSegal.Quasisimple.LargeField.E
