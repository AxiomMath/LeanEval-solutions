module

public import LeanEval.FiveTransitive.G2C3Main

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

namespace HD

variable {K F : Type} [Group K] [Field F] (D : HD K F)

open Classical in
/-- Coordinates `(a₀, a₃)` of an element of the radical. -/
noncomputable def prf (x : K) : F × F :=
  if h : ∃ p, D.ι p = x then Multiplicative.toAdd (D.projP h.choose) else 0

variable {D}

theorem prf_ι (hinj : Function.Injective D.ι) (p : Heis3 F (-D.ε) × Multiplicative (F × F)) :
    D.prf (D.ι p) = (p.1.a, p.1.b) := by
  classical
  have h : ∃ p', D.ι p' = D.ι p := ⟨p, rfl⟩
  unfold prf
  rw [dif_pos h, hinj h.choose_spec]
  rfl

theorem prf_mul (hinj : Function.Injective D.ι) {x y : K} (hx : x ∈ D.Ez) (hy : y ∈ D.Ez) :
    D.prf (x * y) = D.prf x + D.prf y := by
  obtain ⟨p, rfl⟩ := hx
  obtain ⟨q, rfl⟩ := hy
  rw [← map_mul, prf_ι hinj, prf_ι hinj, prf_ι hinj]
  simp

theorem prf_one (hinj : Function.Injective D.ι) : D.prf 1 = 0 := by
  have := prf_ι hinj (1 : Heis3 F (-D.ε) × Multiplicative (F × F))
  rw [map_one] at this
  rw [this]; rfl

theorem prf_inv (hinj : Function.Injective D.ι) {x : K} (hx : x ∈ D.Ez) :
    D.prf x⁻¹ = - D.prf x := by
  have h := prf_mul hinj hx (D.Ez.inv_mem hx)
  rw [mul_inv_cancel, prf_one hinj] at h
  exact eq_neg_of_add_eq_zero_right h.symm

theorem prf_eq_zero_iff (hinj : Function.Injective D.ι) {x : K} (hx : x ∈ D.Ez) :
    D.prf x = 0 ↔ x ∈ D.Az := by
  obtain ⟨p, rfl⟩ := hx
  rw [prf_ι hinj]
  constructor
  · intro h
    refine ⟨p, ?_, rfl⟩
    show D.projP p = 1
    have h1 : p.1.a = 0 := congrArg Prod.fst h
    have h2 : p.1.b = 0 := congrArg Prod.snd h
    show Multiplicative.ofAdd (p.1.a, p.1.b) = 1
    rw [h1, h2]; rfl
  · rintro ⟨y, hy, hyp⟩
    have := hinj hyp
    subst this
    have hy' : D.projP y = 1 := hy
    have : (y.1.a, y.1.b) = 0 := by
      have := congrArg Multiplicative.toAdd hy'
      exact this
    exact this

theorem prf_X0 (hinj : Function.Injective D.ι) (a : F) : D.prf (D.X 0 a) = (a, 0) := by
  have : D.X 0 a = D.ι (⟨a, 0, 0⟩, 1) := by
    rw [ι_apply]; simp [ιH, ιR, X_zero, Zc_zero]
  rw [this, prf_ι hinj]

theorem prf_X3 (hinj : Function.Injective D.ι) (b : F) : D.prf (D.X 3 b) = (0, b) := by
  have : D.X 3 b = D.ι (⟨0, b, 0⟩, 1) := by
    rw [ι_apply]; simp [ιH, ιR, X_zero, Zc_zero]
  rw [this, prf_ι hinj]

end HD

end CFSG.Applications.LeanEval.FiveTransitive
