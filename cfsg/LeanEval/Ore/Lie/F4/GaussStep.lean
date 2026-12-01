module

public import LeanEval.Ore.Lie.F4.GaussCoord

/-!
# The two elementary conjugation steps of the Gauss torus reduction
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.TauCetiBridge.BigCell

variable {τ : Tag} {K : Type} [Field K]

theorem yUnit_mem_neg (j : Fin τ.rank) (c : K) : yUnit τ K j c ∈ negUnipotent τ K := by
  rw [← pinnedX_neg_single]
  exact pinnedX_mem_rootSpan (S := {α | IsRoot τ α ∧ height α < 0})
    ⟨isRoot_neg_single τ j, by rw [height_neg, height_single]; norm_num⟩ c

theorem xUnit_mem_pos (j : Fin τ.rank) (c : K) : xUnit τ K j c ∈ posUnipotent τ K := by
  rw [← pinnedX_single]
  exact pinnedX_mem_rootSpan (S := {α | IsRoot τ α ∧ 0 < height α})
    ⟨isRoot_single τ j, by rw [height_single]; exact one_pos⟩ c

/-- Conjugation by `y_j(-c₀)`: the `U⁻`-side step. -/
theorem stepR (j : Fin τ.rank) {V T0 U n : ModGL τ K} {c b c0 : K}
    (hT : T0 ∈ torusGroup τ K) (hn : n ∈ NegRad τ K j) (hV : V = yUnit τ K j c * n)
    (hU : Coord τ K j U b) (hν : 1 + b * c0 ≠ 0) (ε : Kˣ)
    (hε : ∀ x, T0 * yUnit τ K j x * T0⁻¹ = yUnit τ K j ((ε : K) * x)) :
    ∃ n' ∈ NegRad τ K j,
      yUnit τ K j (-c0) * (V * T0 * U) * yUnit τ K j c0 =
        (yUnit τ K j (c - c0 + (ε : K) * (c0 / (1 + b * c0))) * n') *
          (T0 * torusElt τ K j (Units.mk0 (1 + b * c0) hν)) *
          ((torusElt τ K j (Units.mk0 (1 + b * c0) hν))⁻¹ *
              (yUnit τ K j (-(c0 / (1 + b * c0))) * (U * xUnit τ K j (-b)) *
                yUnit τ K j (c0 / (1 + b * c0))) *
            torusElt τ K j (Units.mk0 (1 + b * c0) hν) * xUnit τ K j (b / (1 + b * c0))) := by
  obtain ⟨q, hq, rfl⟩ := hU
  set w := c0 / (1 + b * c0) with hw
  set h := torusElt τ K j (Units.mk0 (1 + b * c0) hν) with hh
  have e1 : xUnit τ K j b * yUnit τ K j c0 = yUnit τ K j w * h * xUnit τ K j (b / (1 + b * c0)) :=
    xUnit_mul_yUnit j b c0 hν
  have e2 : T0 * yUnit τ K j w = yUnit τ K j ((ε : K) * w) * T0 := by
    have := hε w
    calc T0 * yUnit τ K j w = (T0 * yUnit τ K j w * T0⁻¹) * T0 := by group
      _ = _ := by rw [this]
  have e3 : (yUnit τ K j c0)⁻¹ * yUnit τ K j c * yUnit τ K j ((ε : K) * w) =
      yUnit τ K j (c - c0 + (ε : K) * w) := by
    rw [← yUnit_neg, ← yUnit_add, ← yUnit_add]; congr 1; ring
  refine ⟨(yUnit τ K j ((ε : K) * w))⁻¹ * n * yUnit τ K j ((ε : K) * w), ?_, ?_⟩
  · have := conj_mem_NegRad (yUnit_mem_levi j (-((ε : K) * w))) hn
    rw [yUnit_neg] at this
    simpa using this
  · simp only [yUnit_neg, xUnit_neg]
    calc (yUnit τ K j c0)⁻¹ * (V * T0 * (q * xUnit τ K j b)) * yUnit τ K j c0
        = (yUnit τ K j c0)⁻¹ * yUnit τ K j c * n * T0 * q *
            (xUnit τ K j b * yUnit τ K j c0) := by
          rw [hV]; group
      _ = (yUnit τ K j c0)⁻¹ * yUnit τ K j c * n * T0 * q *
            (yUnit τ K j w * h * xUnit τ K j (b / (1 + b * c0))) := by rw [e1]
      _ = (yUnit τ K j c0)⁻¹ * yUnit τ K j c * n * (T0 * yUnit τ K j w) *
            ((yUnit τ K j w)⁻¹ * q * yUnit τ K j w) * h * xUnit τ K j (b / (1 + b * c0)) := by
          group
      _ = (yUnit τ K j c0)⁻¹ * yUnit τ K j c * n * (yUnit τ K j ((ε : K) * w) * T0) *
            ((yUnit τ K j w)⁻¹ * q * yUnit τ K j w) * h * xUnit τ K j (b / (1 + b * c0)) := by
          rw [e2]
      _ = ((yUnit τ K j c0)⁻¹ * yUnit τ K j c * yUnit τ K j ((ε : K) * w)) *
            ((yUnit τ K j ((ε : K) * w))⁻¹ * n * yUnit τ K j ((ε : K) * w)) *
            (T0 * h) * (h⁻¹ * ((yUnit τ K j w)⁻¹ * (q * xUnit τ K j b * (xUnit τ K j b)⁻¹) * yUnit τ K j w) * h *
              xUnit τ K j (b / (1 + b * c0))) := by
          group
      _ = _ := by rw [e3]

/-- Conjugation by `x_j(s)`: the `U⁺`-side step (forced torus factor `ν = 1 + s c`). -/
theorem stepX (j : Fin τ.rank) {V T U n : ModGL τ K} {c s : K}
    (hT : T ∈ torusGroup τ K) (hn : n ∈ NegRad τ K j) (hV : V = yUnit τ K j c * n)
    (hν : 1 + s * c ≠ 0) (ε' : Kˣ)
    (hε' : ∀ x, T⁻¹ * xUnit τ K j x * T⁻¹⁻¹ = xUnit τ K j ((ε' : K) * x)) :
    ∃ n'' ∈ NegRad τ K j,
      xUnit τ K j s * (V * T * U) * xUnit τ K j (-s) =
        (yUnit τ K j (c / (1 + s * c)) * n'') *
          (T * torusElt τ K j (Units.mk0 (1 + s * c) hν)) *
          (xUnit τ K j ((ε' : K) * (s / (1 + s * c))) * U * xUnit τ K j (-s)) := by
  have e1 := xUnit_mul_yUnit j s c hν
  generalize 1 + s * c = ν at hν e1 ⊢
  set h := torusElt τ K j (Units.mk0 ν hν) with hh
  have hhT : h ∈ torusGroup τ K := torusElt_mem_torusGroup j _
  have hcomm : h * T = T * h := torus_comm hhT hT
  have e2 : xUnit τ K j (s / ν) * T = T * xUnit τ K j ((ε' : K) * (s / ν)) := by
    have := hε' (s / ν)
    simp only [inv_inv] at this
    calc xUnit τ K j (s / ν) * T = T * (T⁻¹ * xUnit τ K j (s / ν) * T) := by group
      _ = _ := by rw [this]
  refine ⟨h * (xUnit τ K j (s / ν) * n * (xUnit τ K j (s / ν))⁻¹) * h⁻¹, ?_, ?_⟩
  · have := conj_mem_NegRad (xUnit_mem_levi j (s / ν)) hn
    have h2 := conj_mem_NegRad (torus_mem_levi hhT) this
    exact h2
  · simp only [xUnit_neg]
    calc (xUnit τ K j s) * (V * T * U) * (xUnit τ K j s)⁻¹
        = (xUnit τ K j s * yUnit τ K j c) * n * T * U * (xUnit τ K j s)⁻¹ := by
          rw [hV]; group
      _ = (yUnit τ K j (c / ν) * h * xUnit τ K j (s / ν)) * n * T * U * (xUnit τ K j s)⁻¹ := by
          rw [e1]
      _ = yUnit τ K j (c / ν) * h * (xUnit τ K j (s / ν) * n * (xUnit τ K j (s / ν))⁻¹) *
            (xUnit τ K j (s / ν) * T) * U * (xUnit τ K j s)⁻¹ := by group
      _ = yUnit τ K j (c / ν) * h * (xUnit τ K j (s / ν) * n * (xUnit τ K j (s / ν))⁻¹) *
            (T * xUnit τ K j ((ε' : K) * (s / ν))) * U * (xUnit τ K j s)⁻¹ := by rw [e2]
      _ = yUnit τ K j (c / ν) * (h * (xUnit τ K j (s / ν) * n * (xUnit τ K j (s / ν))⁻¹) * h⁻¹) *
            (h * T) * xUnit τ K j ((ε' : K) * (s / ν)) * U * (xUnit τ K j s)⁻¹ := by group
      _ = _ := by rw [hcomm]; group

end CFSG.LeanEval.Ore.Chev
