module

public import LeanEval.Ore.Lie.PSU.Small2.Q3.FieldDef
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fin.VecNotation

/-!
Kernel-checkable predicates on `3 × 3` matrices over `F9` (minimal imports: `decide +kernel` is slow when
heavy Mathlib modules are imported).  Elements of `F9` are coded `c ↦ c + c₁ ω` with `c = c₀ + 3 c₁`.
-/

public section

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.SUn.Small2.Q3

open Matrix

/-- `3×3` matrices over `𝔽₉`. -/
abbrev M3 := Matrix (Fin 3) (Fin 3) F9

instance : DecidableEq M3 := fun A B =>
  decidable_of_iff
    (A 0 0 = B 0 0 ∧ A 0 1 = B 0 1 ∧ A 0 2 = B 0 2 ∧ A 1 0 = B 1 0 ∧ A 1 1 = B 1 1 ∧
      A 1 2 = B 1 2 ∧ A 2 0 = B 2 0 ∧ A 2 1 = B 2 1 ∧ A 2 2 = B 2 2)
    ⟨fun ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ => by
      refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> assumption,
     fun h => by simp [h]⟩

@[expose] def fm (l : List ℕ) (o : ℕ) : M3 := Matrix.of fun i j => fe (l.getD (o + 3 * i.val + j.val) 0)

@[expose] def fv (l : List ℕ) (o : ℕ) : Fin 3 → F9 := fun i => fe (l.getD (o + i.val) 0)

@[expose] def det3 (A : M3) : F9 :=
  A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1 - A 0 1 * A 1 0 * A 2 2 + A 0 1 * A 1 2 * A 2 0 +
    A 0 2 * A 1 0 * A 2 1 - A 0 2 * A 1 1 * A 2 0

@[expose] def tr3 (A : M3) : F9 := A 0 0 + A 1 1 + A 2 2

@[expose] def s23 (A : M3) : F9 :=
  A 0 0 * A 1 1 - A 0 1 * A 1 0 + (A 0 0 * A 2 2 - A 0 2 * A 2 0) + (A 1 1 * A 2 2 - A 1 2 * A 2 1)

@[expose] def kry3 (M : M3) (v : Fin 3 → F9) : M3 :=
  Matrix.of fun i j => ![v, M *ᵥ v, M *ᵥ (M *ᵥ v)] j i

/-- companion matrix of `X³ + a2 X² + a1 X + a0` -/
@[expose] def compM {R : Type*} [Ring R] (a0 a1 a2 : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of ![![0, 0, -a0], ![1, 0, -a1], ![0, 1, -a2]]

/-- data for `IsCyc M (cubic a0 a1 a2)` with Krylov vector `v` -/
@[expose] def okc (M : M3) (v : Fin 3 → F9) (a0 a1 a2 : F9) : Prop :=
  tr3 M = -a2 ∧ s23 M = a1 ∧ det3 M = -a0 ∧ det3 (kry3 M v) ≠ 0

instance (M : M3) (v : Fin 3 → F9) (a0 a1 a2 : F9) : Decidable (okc M v a0 a1 a2) := by
  unfold okc; infer_instance

/-- cyclic table entry: `[x1, x2, B (9), E (9), vB (3), vE (3)]` factors `comp3 p0 x1 x2` -/
@[expose] def CycEnt (p0 f0 f1 f2 g0 g1 g2 : ℕ) (e : List ℕ) : Prop :=
  e.length = 26 ∧ fm e 2 * fm e 11 = compM (fe p0) (fe (e.getD 0 0)) (fe (e.getD 1 0)) ∧
  okc (fm e 2) (fv e 20) (fe f0) (fe f1) (fe f2) ∧ okc (fm e 11) (fv e 23) (fe g0) (fe g1) (fe g2)

instance (p0 f0 f1 f2 g0 g1 g2 : ℕ) (e : List ℕ) : Decidable (CycEnt p0 f0 f1 f2 g0 g1 g2 e) := by
  unfold CycEnt; infer_instance

@[expose] def CycOK (p0 f0 f1 f2 g0 g1 g2 : ℕ) (tab : List (List ℕ)) : Prop :=
  (∀ e ∈ tab, CycEnt p0 f0 f1 f2 g0 g1 g2 e) ∧
  ∀ a < 9, ∀ b < 9, ∃ e ∈ tab, e.getD 0 0 = a ∧ e.getD 1 0 = b

instance (p0 f0 f1 f2 g0 g1 g2 : ℕ) (tab : List (List ℕ)) : Decidable (CycOK p0 f0 f1 f2 g0 g1 g2 tab) := by
  unfold CycOK; infer_instance

/-- `c + Rt (b - c)` -/
@[expose] def rep3 (b a : F9) : M3 := Matrix.of ![![b, 0, 1], ![0, a, 0], ![0, 0, a]]

/-- rank-one table entry: `[M0 (9), B (9), E (9), vB (3), vE (3)]` with `M0 = rep3 b a`, `a = e[4]` -/
@[expose] def RkEnt (d0 f0 f1 f2 g0 g1 g2 : Nat) (e : List Nat) : Prop :=
  e.length = 33 ∧ fm e 9 * fm e 18 = fm e 0 ∧
  okc (fm e 9) (fv e 27) (fe f0) (fe f1) (fe f2) ∧ okc (fm e 18) (fv e 30) (fe g0) (fe g1) (fe g2) ∧
  det3 (fm e 0) = fe d0 ∧ fm e 0 = rep3 (fe (e.getD 0 0)) (fe (e.getD 4 0))

instance (d0 f0 f1 f2 g0 g1 g2 : Nat) (e : List Nat) : Decidable (RkEnt d0 f0 f1 f2 g0 g1 g2 e) := by
  unfold RkEnt; infer_instance

@[expose] def RkOK (d0 f0 f1 f2 g0 g1 g2 : Nat) (tab : List (List Nat)) : Prop :=
  (∀ e ∈ tab, RkEnt d0 f0 f1 f2 g0 g1 g2 e) ∧ ∀ c < 9, c ≠ 0 → ∃ e ∈ tab, e.getD 4 0 = c

instance (d0 f0 f1 f2 g0 g1 g2 : Nat) (tab : List (List Nat)) : Decidable (RkOK d0 f0 f1 f2 g0 g1 g2 tab) := by
  unfold RkOK; infer_instance

theorem fe_surj (z : F9) : ∃ a < 9, fe a = z := by
  refine ⟨z.re.val + 3 * z.im.val, by have := ZMod.val_lt z.re; have := ZMod.val_lt z.im; omega, ?_⟩
  have h1 := ZMod.val_lt z.re
  have h2 : (z.re.val + 3 * z.im.val) / 3 = z.im.val := by omega
  unfold fe
  ext
  · have h3 : (3 : ZMod 3) = 0 := by decide
    simp [h3]
  · simp [h2]

end CFSG.LeanEval.Ore.SUn.Small2.Q3
