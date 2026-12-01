module

public import LeanEval.Ore.Lie.GaussAbstract.Core

/-!
# The two elementary conjugation steps, abstractly (port of `Lie/F4/GaussStep.lean`)
-/

public section

namespace CFSG.LeanEval.Ore.GaussAbstract

variable {G : Type*} [Group G] {n : ℕ} {A : Fin n → Type} [∀ j, Field (A j)]
  (C : GaussCore G n A)

/-- `U` has `j`-th simple coordinate `b`: `U = q * x_j(b)` with `q ∈ Rad j`. -/
@[expose] def GaussCore.Coord (j : Fin n) (U : G) (b : A j) : Prop :=
  ∃ q ∈ C.Rad j, U = q * C.x j b

variable {C}

theorem GaussCore.y_neg (j : Fin n) (a : A j) : C.y j (-a) = (C.y j a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← C.y_add, neg_add_cancel, C.y_zero]

theorem GaussCore.x_neg (j : Fin n) (a : A j) : C.x j (-a) = (C.x j a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← C.x_add, neg_add_cancel, C.x_zero]

theorem GaussCore.Coord.mul_x {k j : Fin n} (hkj : j ≠ k) {U : G} {b : A k}
    (h : C.Coord k U b) (c : A j) : C.Coord k (U * C.x j c) b := by
  obtain ⟨q, hq, rfl⟩ := h
  refine ⟨q * (C.x k b * C.x j c * (C.x k b)⁻¹),
    Subgroup.mul_mem _ hq (C.conj_rad k (C.x_mem_levi k b) (C.x_mem_rad hkj c)), ?_⟩
  group

theorem GaussCore.Coord.x_mul {k j : Fin n} (hkj : j ≠ k) {U : G} {b : A k}
    (h : C.Coord k U b) (c : A j) : C.Coord k (C.x j c * U) b := by
  obtain ⟨q, hq, rfl⟩ := h
  exact ⟨C.x j c * q, Subgroup.mul_mem _ (C.x_mem_rad hkj c) hq, by group⟩

theorem GaussCore.Coord.torus {k : Fin n} {T : G} (hT : T ∈ C.Tor) :
    ∃ ε : (A k)ˣ, ∀ (U : G) (b : A k), C.Coord k U b → C.Coord k (T * U * T⁻¹) ((ε : A k) * b) := by
  obtain ⟨ε, hε⟩ := (C.tor_conj k hT).1
  refine ⟨ε, fun U b ⟨q, hq, hU⟩ => ⟨T * q * T⁻¹, C.conj_rad k (C.tor_le_levi k hT) hq, ?_⟩⟩
  rw [hU, ← hε b]
  group

theorem GaussCore.Coord.exists {k : Fin n} {U : G} (hU : U ∈ C.Pos) : ∃ b, C.Coord k U b := by
  obtain ⟨q, hq, b, h⟩ := C.pos_decomp k hU
  exact ⟨b, q, hq, h⟩

/-- Conjugation by `y_j(-c₀)`: the `U⁻`-side step. -/
theorem stepR (j : Fin n) {V T0 U n' : G} {c b c0 : A j}
    (hT : T0 ∈ C.Tor) (hn : n' ∈ C.NegRad j) (hV : V = C.y j c * n')
    (hU : C.Coord j U b) (hν : 1 + b * c0 ≠ 0) (ε : (A j)ˣ)
    (hε : ∀ x, T0 * C.y j x * T0⁻¹ = C.y j ((ε : A j) * x)) :
    ∃ n'' ∈ C.NegRad j,
      C.y j (-c0) * (V * T0 * U) * C.y j c0 =
        (C.y j (c - c0 + (ε : A j) * (c0 / (1 + b * c0))) * n'') *
          (T0 * C.tor j (Units.mk0 (1 + b * c0) hν)) *
          ((C.tor j (Units.mk0 (1 + b * c0) hν))⁻¹ *
              (C.y j (-(c0 / (1 + b * c0))) * (U * C.x j (-b)) *
                C.y j (c0 / (1 + b * c0))) *
            C.tor j (Units.mk0 (1 + b * c0) hν) * C.x j (b / (1 + b * c0))) := by
  obtain ⟨q, hq, rfl⟩ := hU
  set w := c0 / (1 + b * c0) with hw
  set h := C.tor j (Units.mk0 (1 + b * c0) hν) with hh
  have e1 : C.x j b * C.y j c0 = C.y j w * h * C.x j (b / (1 + b * c0)) :=
    C.rank_one j b c0 hν
  have e2 : T0 * C.y j w = C.y j ((ε : A j) * w) * T0 := by
    have := hε w
    calc T0 * C.y j w = (T0 * C.y j w * T0⁻¹) * T0 := by group
      _ = _ := by rw [this]
  have e3 : (C.y j c0)⁻¹ * C.y j c * C.y j ((ε : A j) * w) =
      C.y j (c - c0 + (ε : A j) * w) := by
    rw [← C.y_neg, ← C.y_add, ← C.y_add]; congr 1; ring
  refine ⟨(C.y j ((ε : A j) * w))⁻¹ * n' * C.y j ((ε : A j) * w), ?_, ?_⟩
  · have := C.conj_negrad j (C.y_mem_levi j (-((ε : A j) * w))) hn
    rw [C.y_neg] at this
    simpa using this
  · simp only [C.y_neg, C.x_neg]
    calc (C.y j c0)⁻¹ * (V * T0 * (q * C.x j b)) * C.y j c0
        = (C.y j c0)⁻¹ * C.y j c * n' * T0 * q *
            (C.x j b * C.y j c0) := by
          rw [hV]; group
      _ = (C.y j c0)⁻¹ * C.y j c * n' * T0 * q *
            (C.y j w * h * C.x j (b / (1 + b * c0))) := by rw [e1]
      _ = (C.y j c0)⁻¹ * C.y j c * n' * (T0 * C.y j w) *
            ((C.y j w)⁻¹ * q * C.y j w) * h * C.x j (b / (1 + b * c0)) := by
          group
      _ = (C.y j c0)⁻¹ * C.y j c * n' * (C.y j ((ε : A j) * w) * T0) *
            ((C.y j w)⁻¹ * q * C.y j w) * h * C.x j (b / (1 + b * c0)) := by
          rw [e2]
      _ = ((C.y j c0)⁻¹ * C.y j c * C.y j ((ε : A j) * w)) *
            ((C.y j ((ε : A j) * w))⁻¹ * n' * C.y j ((ε : A j) * w)) *
            (T0 * h) * (h⁻¹ * ((C.y j w)⁻¹ * (q * C.x j b * (C.x j b)⁻¹) * C.y j w) * h *
              C.x j (b / (1 + b * c0))) := by
          group
      _ = _ := by rw [e3]

/-- Conjugation by `x_j(s)`: the `U⁺`-side step (forced torus factor `ν = 1 + s c`). -/
theorem stepX (j : Fin n) {V T U n' : G} {c s : A j}
    (hT : T ∈ C.Tor) (hn : n' ∈ C.NegRad j) (hV : V = C.y j c * n')
    (hν : 1 + s * c ≠ 0) (ε' : (A j)ˣ)
    (hε' : ∀ x, T⁻¹ * C.x j x * T⁻¹⁻¹ = C.x j ((ε' : A j) * x)) :
    ∃ n'' ∈ C.NegRad j,
      C.x j s * (V * T * U) * C.x j (-s) =
        (C.y j (c / (1 + s * c)) * n'') *
          (T * C.tor j (Units.mk0 (1 + s * c) hν)) *
          (C.x j ((ε' : A j) * (s / (1 + s * c))) * U * C.x j (-s)) := by
  have e1 := C.rank_one j s c hν
  generalize 1 + s * c = ν at hν e1 ⊢
  set h := C.tor j (Units.mk0 ν hν) with hh
  have hhT : h ∈ C.Tor := C.tor_mem_tor j _
  have hcomm : h * T = T * h := C.tor_comm hhT hT
  have e2 : C.x j (s / ν) * T = T * C.x j ((ε' : A j) * (s / ν)) := by
    have := hε' (s / ν)
    simp only [inv_inv] at this
    calc C.x j (s / ν) * T = T * (T⁻¹ * C.x j (s / ν) * T) := by group
      _ = _ := by rw [this]
  refine ⟨h * (C.x j (s / ν) * n' * (C.x j (s / ν))⁻¹) * h⁻¹, ?_, ?_⟩
  · have := C.conj_negrad j (C.x_mem_levi j (s / ν)) hn
    have h2 := C.conj_negrad j (C.tor_le_levi j hhT) this
    exact h2
  · simp only [C.x_neg]
    calc (C.x j s) * (V * T * U) * (C.x j s)⁻¹
        = (C.x j s * C.y j c) * n' * T * U * (C.x j s)⁻¹ := by
          rw [hV]; group
      _ = (C.y j (c / ν) * h * C.x j (s / ν)) * n' * T * U * (C.x j s)⁻¹ := by
          rw [e1]
      _ = C.y j (c / ν) * h * (C.x j (s / ν) * n' * (C.x j (s / ν))⁻¹) *
            (C.x j (s / ν) * T) * U * (C.x j s)⁻¹ := by group
      _ = C.y j (c / ν) * h * (C.x j (s / ν) * n' * (C.x j (s / ν))⁻¹) *
            (T * C.x j ((ε' : A j) * (s / ν))) * U * (C.x j s)⁻¹ := by rw [e2]
      _ = C.y j (c / ν) * (h * (C.x j (s / ν) * n' * (C.x j (s / ν))⁻¹) * h⁻¹) *
            (h * T) * C.x j ((ε' : A j) * (s / ν)) * U * (C.x j s)⁻¹ := by group
      _ = _ := by rw [hcomm]; group

end CFSG.LeanEval.Ore.GaussAbstract
