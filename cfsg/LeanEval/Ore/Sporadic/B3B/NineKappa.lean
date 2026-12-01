module

public import LeanEval.Ore.Sporadic.B3B.NineOm

/-!
# 9-layer: conjugation formulas in `Mod` and conjugation invariance of `kappa` on elements of order dividing 3
-/

public section

namespace CFSG.LeanEval.Ore.B3B

open scoped Matrix

theorem act_sub (A : S) (v w : V) : act A (v - w) = act A v - act A w := by
  rw [sub_eq_add_neg, act_add, act_neg, ← sub_eq_add_neg]

namespace Mod

/-- translation by `x ∈ V` -/
@[expose] def tr (x : V) : Mod := ⟨x, 1⟩
/-- an element of `S` -/
@[expose] def emb (c : S) : Mod := ⟨0, c⟩

@[ext] theorem ext' {x y : Mod} (h1 : x.u = y.u) (h2 : x.A = y.A) : x = y := by
  cases x; cases y; simp only at h1 h2; rw [h1, h2]

theorem conj_tr (x u : V) (A : S) : tr x * ⟨u, A⟩ * (tr x)⁻¹ = ⟨u + x - act A x, A⟩ := by
  apply Mod.ext'
  · simp only [tr, mul_def, inv_def, inv_one, act_one, act_neg, mul_one, one_mul, act_add]
    abel
  · simp [tr, mul_def, inv_def]

theorem conj_emb (c : S) (u : V) (A : S) : emb c * ⟨u, A⟩ * (emb c)⁻¹ = ⟨act c u, c * A * c⁻¹⟩ := by
  apply Mod.ext'
  · simp [emb, mul_def, inv_def, act_zero]
  · simp [emb, mul_def, inv_def]

theorem pow_two' (T : Mod) : T ^ 2 = ⟨T.u + act T.A T.u, T.A * T.A⟩ := by
  rw [pow_two, mul_def]

theorem pow_three' (T : Mod) :
    T ^ 3 = ⟨T.u + act T.A T.u + act (T.A * T.A) T.u, T.A * T.A * T.A⟩ := by
  rw [pow_succ, pow_two', mul_def]

end Mod

/-- the cube condition for `(u, A)` of order dividing 3 -/
theorem cube_cond {u : V} {A : S} (h : (⟨u, A⟩ : Mod) ^ 3 = 1) :
    u + act A u + act A (act A u) = 0 ∧ A * A * A = 1 := by
  rw [Mod.pow_three'] at h
  have h1 := congrArg Mod.u h
  have h2 := congrArg Mod.A h
  simp only [Mod.one_def, act_mul] at h1 h2
  exact ⟨h1, h2⟩

theorem kappa_eq (u : V) (A : S) :
    kappa ⟨u, A⟩ = 2 * Om u (act A u) + 2 * Om (u + act A u) (act A (act A u)) := rfl

theorem kappa_cube {u : V} {A : S} (h : u + act A u + act A (act A u) = 0) :
    kappa ⟨u, A⟩ = 2 * Om u (act A u) := by
  rw [kappa_eq]
  have : u + act A u = - act A (act A u) := by
    rw [eq_neg_iff_add_eq_zero]; exact h
  rw [this, Om_neg_left, Om_self]; simp

theorem kappa_one (u : V) : kappa ⟨u, 1⟩ = 0 := by
  rw [kappa_eq]
  simp only [act_one, Om_self, Om_add_left]
  ring

theorem act3 (A : S) (hA : A * A * A = 1) (x : V) : act A (act A (act A x)) = x := by
  rw [← act_mul, ← act_mul, hA, act_one]

theorem om_shift (A : S) (hA : A * A * A = 1) (q w : V) (hq : q + act A q + act A (act A q) = 0) :
    Om (q + (w - act A w)) (act A (q + (w - act A w))) = Om q (act A q) := by
  have f1 := Om_act A
  have h3 := act3 A hA
  have d1 : Om w (act A (act A w)) = - Om w (act A w) := by
    calc Om w (act A (act A w)) = Om (act A w) (act A (act A (act A w))) := (f1 w _).symm
      _ = Om (act A w) w := by rw [h3]
      _ = - Om w (act A w) := Om_comm _ _
  have d2 : Om (act A w) (act A (act A w)) = Om w (act A w) := f1 w _
  have d3 : Om (act A w) (act A q) = Om w q := f1 w q
  have d4 : Om (act A w) (act A w) = 0 := Om_self _
  have c1 : Om q (act A w) = - Om w (act A (act A q)) := by
    calc Om q (act A w) = Om (act A (act A q)) (act A (act A (act A w))) := by
          rw [f1, f1]
      _ = Om (act A (act A q)) w := by rw [h3]
      _ = - Om w (act A (act A q)) := Om_comm _ _
  have c2 : Om q (act A (act A w)) = - Om w (act A q) := by
    calc Om q (act A (act A w)) = Om (act A q) (act A (act A (act A w))) := by rw [f1]
      _ = Om (act A q) w := by rw [h3]
      _ = - Om w (act A q) := Om_comm _ _
  have hq' : Om w q + Om w (act A q) + Om w (act A (act A q)) = 0 := by
    rw [← Om_add_right, ← Om_add_right, hq, Om_zero_right]
  simp only [act_add, act_sub, Om_add_left, Om_add_right, Om_sub_left, Om_sub_right]
  rw [d1, d2, d3, d4, c1, c2]
  linear_combination (-1 : ZMod 3) * hq' + (Om w (act A (q)) + Om w (act A w)) * three_eq

theorem kappa_conj_tr (A : S) (hA : A * A * A = 1) (q w : V)
    (hq : q + act A q + act A (act A q) = 0) :
    kappa ⟨q + w - act A w, A⟩ = kappa ⟨q, A⟩ := by
  have h3 := act3 A hA
  have hq2 : (q + w - act A w) + act A (q + w - act A w) + act A (act A (q + w - act A w)) = 0 := by
    simp only [act_add, act_sub]
    have : (q + w - act A w) + (act A q + act A w - act A (act A w)) +
        (act A (act A q) + act A (act A w) - act A (act A (act A w))) =
        (q + act A q + act A (act A q)) + (w - act A (act A (act A w))) := by abel
    rw [this, hq, h3]; simp
  rw [kappa_cube hq2, kappa_cube hq, add_sub_assoc, om_shift A hA q w hq]

theorem kappa_conj_emb (A M : S) (hA : A * A * A = 1) (u : V)
    (hq : u + act A u + act A (act A u) = 0) :
    kappa ⟨act M u, M * A * M⁻¹⟩ = kappa ⟨u, A⟩ := by
  have key : ∀ x, act (M * A * M⁻¹) (act M x) = act M (act A x) := by
    intro x; rw [← act_mul, mul_assoc, mul_assoc, inv_mul_cancel, mul_one, act_mul]
  have hq' : act M u + act (M * A * M⁻¹) (act M u) + act (M * A * M⁻¹) (act (M * A * M⁻¹) (act M u)) = 0 := by
    rw [key, key, ← act_add, ← act_add, hq, act_zero]
  rw [kappa_cube hq', kappa_cube hq, key, Om_act]

/-- `kappa` is invariant under conjugation of elements of order dividing 3 -/
theorem kappa_conj (T m : Mod) (hT : T ^ 3 = 1) : kappa (m * T * m⁻¹) = kappa T := by
  obtain ⟨u, A⟩ := T
  obtain ⟨hq, hA⟩ := cube_cond hT
  have hm : m = Mod.tr m.u * Mod.emb m.A := by
    apply Mod.ext' <;> simp [Mod.tr, Mod.emb, Mod.mul_def, act_zero]
  have e : m * ⟨u, A⟩ * m⁻¹ = Mod.tr m.u * (Mod.emb m.A * ⟨u, A⟩ * (Mod.emb m.A)⁻¹) * (Mod.tr m.u)⁻¹ := by
    conv_lhs => rw [hm]
    simp only [mul_inv_rev, mul_assoc]
  rw [e, Mod.conj_emb, Mod.conj_tr]
  have hA' : (m.A * A * m.A⁻¹) * (m.A * A * m.A⁻¹) * (m.A * A * m.A⁻¹) = 1 := by
    have : (m.A * A * m.A⁻¹) * (m.A * A * m.A⁻¹) * (m.A * A * m.A⁻¹) = m.A * (A * A * A) * m.A⁻¹ := by
      group
    rw [this, hA]; group
  have hq' : act m.A u + act (m.A * A * m.A⁻¹) (act m.A u) +
      act (m.A * A * m.A⁻¹) (act (m.A * A * m.A⁻¹) (act m.A u)) = 0 := by
    have key : ∀ x, act (m.A * A * m.A⁻¹) (act m.A x) = act m.A (act A x) := by
      intro x; rw [← act_mul, mul_assoc, mul_assoc, inv_mul_cancel, mul_one, act_mul]
    rw [key, key, ← act_add, ← act_add, hq, act_zero]
  rw [kappa_conj_tr _ hA' _ _ hq', kappa_conj_emb A m.A hA u hq]

end CFSG.LeanEval.Ore.B3B
