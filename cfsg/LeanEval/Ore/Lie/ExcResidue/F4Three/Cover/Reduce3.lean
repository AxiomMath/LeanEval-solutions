module

public import LeanEval.Ore.Lie.ExcResidue.F4Three.Cover.Table
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Class reduction for `SL₃(3)` under `GL₃(3)`-conjugation (cyclic vector, kernel-checked)

The decide lemma is stated in scalar form (nine entries, vectors as triples) so that the kernel avoids
`Matrix.det` and `Fintype (Matrix ..)`.
-/

@[expose] public section

namespace CFSG.LeanEval.Ore.ExcResidue.F4Three

open Matrix

/-- Triples of elements of `𝔽₃`. -/
abbrev T3 := F3 × F3 × F3

/-- A `3×3` matrix by its nine entries. -/
structure M3 where
  (a b c d e f g h i : F3)

def M3.det (m : M3) : F3 :=
  m.a * (m.e * m.i - m.f * m.h) - m.b * (m.d * m.i - m.f * m.g) + m.c * (m.d * m.h - m.e * m.g)

def M3.tr (m : M3) : F3 := m.a + m.e + m.i

def M3.minors (m : M3) : F3 :=
  m.a * m.e - m.b * m.d + m.a * m.i - m.c * m.g + m.e * m.i - m.f * m.h

def M3.ap (m : M3) (v : T3) : T3 :=
  (m.a * v.1 + m.b * v.2.1 + m.c * v.2.2, m.d * v.1 + m.e * v.2.1 + m.f * v.2.2,
   m.g * v.1 + m.h * v.2.1 + m.i * v.2.2)

def D3 (u v w : T3) : F3 :=
  u.1 * (v.2.1 * w.2.2 - v.2.2 * w.2.1) - v.1 * (u.2.1 * w.2.2 - u.2.2 * w.2.1) +
    w.1 * (u.2.1 * v.2.2 - u.2.2 * v.2.1)

def M3.cyc (m : M3) (v : T3) : Prop :=
  D3 v (m.ap v) (m.ap (m.ap v)) ≠ 0 ∧
    m.ap (m.ap (m.ap v)) = v - m.minors • m.ap v + m.tr • m.ap (m.ap v)

instance (m : M3) (v : T3) : Decidable (m.cyc v) := by unfold M3.cyc; infer_instance

def M3.dg (m : M3) : Prop :=
  ∃ r1 : T3, m.ap r1 = -r1 ∧ ∃ r2 : T3, m.ap r2 = -r2 ∧ ∃ r3 : T3, m.ap r3 = r3 ∧ D3 r1 r2 r3 ≠ 0

def M3.jd (m : M3) : Prop :=
  ∃ r1 : T3, m.ap r1 = r1 ∧ ∃ r2 : T3, m.ap r2 = r1 + r2 ∧ ∃ r3 : T3, m.ap r3 = r3 ∧ D3 r1 r2 r3 ≠ 0

instance (m : M3) : Decidable m.dg := by unfold M3.dg; infer_instance
instance (m : M3) : Decidable m.jd := by unfold M3.jd; infer_instance

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4096 in
theorem key3 : ∀ a b c d e f g h i : F3, (M3.mk a b c d e f g h i).det = 1 →
    (∃ v : T3, (M3.mk a b c d e f g h i).cyc v) ∨
    (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 1 ∧ f = 0 ∧ g = 0 ∧ h = 0 ∧ i = 1) ∨
    (M3.mk a b c d e f g h i).dg ∨ (M3.mk a b c d e f g h i).jd := by
  decide +kernel

end CFSG.LeanEval.Ore.ExcResidue.F4Three
