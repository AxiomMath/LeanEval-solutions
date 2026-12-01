module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic

public section

namespace CFSG.Applications.LeanEval.FiveTransitive.Siegel

open QuadraticMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (Q : QuadraticForm K V)

/-- The nilpotent part `x ↦ B(x,v) u - B(x,u) v` of the Siegel transformation `T_{u,v}`. -/
@[expose] noncomputable def nl (u v : V) : V →ₗ[K] V where
  toFun x := polar Q x v • u - polar Q x u • v
  map_add' x y := by
    simp only [QuadraticMap.polar_add_left, add_smul]; abel
  map_smul' c x := by
    simp only [QuadraticMap.polar_smul_left, smul_sub, smul_smul, RingHom.id_apply, smul_eq_mul]

@[simp] theorem nl_apply (u v x : V) : nl Q u v x = polar Q x v • u - polar Q x u • v := rfl

/-- `u, v` singular and orthogonal. -/
structure Sing (u v : V) : Prop where
  qu : Q u = 0
  qv : Q v = 0
  uv : polar Q u v = 0

variable {Q}

theorem polar_self_of_sing {u : V} (h : Q u = 0) : polar Q u u = 0 := by
  rw [QuadraticMap.polar_self, h, smul_zero]

theorem Sing.vu {u v : V} (h : Sing Q u v) : polar Q v u = 0 := by
  rw [QuadraticMap.polar_comm]; exact h.uv

theorem Sing.symm {u v : V} (h : Sing Q u v) : Sing Q v u := ⟨h.qv, h.qu, h.vu⟩

theorem Sing.nl_left {u v : V} (h : Sing Q u v) : nl Q u v u = 0 := by
  simp [nl_apply, polar_self_of_sing h.qu, h.uv]

theorem Sing.nl_right {u v : V} (h : Sing Q u v) : nl Q u v v = 0 := by
  simp [nl_apply, polar_self_of_sing h.qv, h.vu]

theorem Sing.nl_nl {u v : V} (h : Sing Q u v) (x : V) : nl Q u v (nl Q u v x) = 0 := by
  rw [nl_apply Q u v x, map_sub, map_smul, map_smul, h.nl_left, h.nl_right]; simp

theorem Sing.q_comb {u v : V} (h : Sing Q u v) (s t : K) : Q (s • u + t • v) = 0 := by
  rw [QuadraticMap.map_add Q, QuadraticMap.map_smul, QuadraticMap.map_smul, h.qu, h.qv,
    QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, h.uv]
  simp

/-- `T = 1 + N` preserves the quadratic form. -/
theorem Sing.q_add_nl {u v : V} (h : Sing Q u v) (x : V) : Q (x + nl Q u v x) = Q x := by
  have e : nl Q u v x = polar Q x v • u + (-polar Q x u) • v := by
    rw [nl_apply, neg_smul, sub_eq_add_neg]
  have h1 : Q (nl Q u v x) = 0 := by rw [e]; exact h.q_comb _ _
  have h2 : polar Q x (nl Q u v x) = 0 := by
    rw [e, QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right,
      QuadraticMap.polar_smul_right]
    simp [QuadraticMap.polar_comm Q u x]
    ring
  rw [QuadraticMap.map_add Q, h1, h2]; simp

theorem nl_comb (u v : V) (α β γ δ : K) :
    nl Q (α • u + β • v) (γ • u + δ • v) = (α * δ - β * γ) • nl Q u v := by
  ext x
  simp only [nl_apply, QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right,
    LinearMap.smul_apply]
  module

theorem polar_map_eq {W : Type*} [AddCommGroup W] [Module K W] (Q' : QuadraticForm K W)
    (e : V →ₗ[K] W) (he : ∀ x, Q' (e x) = Q x) (x y : V) : polar Q' (e x) (e y) = polar Q x y := by
  simp only [QuadraticMap.polar, ← map_add, he]

theorem nl_map {W : Type*} [AddCommGroup W] [Module K W] (Q' : QuadraticForm K W)
    (e : V →ₗ[K] W) (he : ∀ x, Q' (e x) = Q x) (u v x : V) :
    nl Q' (e u) (e v) (e x) = e (nl Q u v x) := by
  simp [nl_apply, polar_map_eq Q' e he]

/-- Steinberg commutator relation `[T_{a,c}, T_{d,b}] = T_{a,b}` (with `B(c,d) = 1`). -/
theorem steinberg (a b c d : V)
    (hQa : Q a = 0) (hQb : Q b = 0) (hQc : Q c = 0) (hQd : Q d = 0)
    (hab : polar Q a b = 0) (hac : polar Q a c = 0) (had : polar Q a d = 0)
    (hbc : polar Q b c = 0) (hbd : polar Q b d = 0) (hcd : polar Q c d = 1) (x : V) :
    let α := nl Q a c
    let β := nl Q d b
    let y1 := x - β x
    let y2 := y1 - α y1
    let y3 := y2 + β y2
    y3 + α y3 = x + nl Q a b x := by
  intro α β y1 y2 y3
  have p1 : ∀ y, polar Q y a = polar Q a y := fun y => QuadraticMap.polar_comm Q y a
  simp only [y3, y2, y1, α, β, nl_apply, map_sub, map_add, map_smul,
    QuadraticMap.polar_add_left, QuadraticMap.polar_sub_left, QuadraticMap.polar_smul_left,
    QuadraticMap.polar_add_right, QuadraticMap.polar_sub_right, QuadraticMap.polar_smul_right]
  have e := fun u v : V => QuadraticMap.polar_comm Q u v
  rw [e b a, e c a, e d a, e c b, e d b, e d c] at *
  rw [hab, hac, had, hbc, hbd, hcd] at *
  simp only [polar_self_of_sing hQa, polar_self_of_sing hQb, polar_self_of_sing hQc,
    polar_self_of_sing hQd, hab, hac, had, hbc, hbd, hcd, zero_smul, smul_zero, sub_zero, zero_sub,
    one_smul]
  module

end CFSG.Applications.LeanEval.FiveTransitive.Siegel
