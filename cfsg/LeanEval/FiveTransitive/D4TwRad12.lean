module

public import LeanEval.FiveTransitive.D4TwRad11

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

attribute [local instance] commutatorElement

namespace D4Tw

section Final2

variable {K : Type} [Field K] [Fintype K] (σ : K →+* K) (hσ3 : ∀ c, σ (σ (σ c)) = c)
  (hne : σ ≠ RingHom.id K)
include hσ3 hne

theorem cst_F0_ne (i : Fin 8) : ((cst i : ℤ) : F0 σ) ≠ 0 := by
  intro h
  have h1 : (((cst i : ℤ) : F0 σ) : K) = 0 := by rw [h]; rfl
  exact cst_ne i (by simpa using h1)

theorem bT_nd (i : Fin 4) (v : VT σ i) (hv : v ≠ 0) : ∃ w, bT σ hσ3 i v w ≠ 0 := by
  match i, v, hv with
  | 0, v, hv =>
    refine ⟨(1 : F0 σ), ?_⟩
    change ((cst 0 : ℤ) : F0 σ) * ((show F0 σ from v) * 1) ≠ 0
    exact mul_ne_zero (cst_F0_ne σ hσ3 hne 0) (by rw [mul_one]; exact hv)
  | 1, v, hv =>
    refine ⟨(1 : F0 σ), ?_⟩
    change ((cst 1 : ℤ) : F0 σ) * ((show F0 σ from v) * 1) ≠ 0
    exact mul_ne_zero (cst_F0_ne σ hσ3 hne 1) (by rw [mul_one]; exact hv)
  | 2, v, hv =>
    obtain ⟨d, hd⟩ := Sab_nd σ hne hσ3 (c := show K from v) hv
    refine ⟨d, fun h => hd ?_⟩
    have := congrArg (fun x : F0 σ => (x : K)) h
    exact this
  | 3, v, hv =>
    obtain ⟨d, hd⟩ := Sba_nd σ hne hσ3 (d := show K from v) hv
    refine ⟨d, fun h => hd ?_⟩
    have := congrArg (fun x : F0 σ => (x : K)) h
    exact this

end Final2

end D4Tw

end CFSG.Applications.LeanEval.FiveTransitive
