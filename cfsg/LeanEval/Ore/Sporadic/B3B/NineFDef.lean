module

public import LeanEval.Ore.Sporadic.B3B.NineSyl2
public import LeanEval.Ore.Sporadic.B3B.NineA9
public import LeanEval.Ore.Sporadic.B3B.NineCert2

/-!
# 9-layer: the finite check behind `s2` (3'-elements commuting with an element `a` of order 9)
-/

public section

namespace CFSG.LeanEval.Ore.B3B

/-- for the `a = certX tH idx` with `a³ = rep`: every `B ∈ Q`, `B ≠ 1`, commuting with `a` is `-1` -/
@[expose] def fOk (repD : Dg) (tQ : PT) (NQ : Nat) (tH : PT) (idx : Nat) : Bool :=
  !(cubeD (certX tH idx) == repD) ||
    (List.range NQ).all fun j =>
      (certX tQ j == idD) || (certX tQ j == negD) ||
        !(mulD (certX tQ j) (packRows (certX tH idx)) == mulD (certX tH idx) (packRows (certX tQ j)))

theorem fOk_sound {repD X Y : Dg} {rep a B : S} (hrep : RepS repD rep) (hX : RepS X a) (hY : RepS Y B)
    {tQ tH : PT} {NQ idx : Nat} (hcube : a * a * a = rep) (hcomm : B * a = a * B) (hB1 : B ≠ 1)
    (hj : ∃ j < NQ, certX tQ j = Y) (hXe : certX tH idx = X)
    (h : fOk repD tQ NQ tH idx = true) : B = negOne := by
  obtain ⟨j, hjN, hjY⟩ := hj
  unfold fOk at h
  rw [hXe] at h
  have hc : cubeD X = repD := RepS_dg_unique (RepS_cube hX |> fun h => hcube ▸ h) hrep
  have hnot : (!(cubeD X == repD)) = false := by simp [hc]
  rw [hnot, Bool.false_or, List.all_eq_true] at h
  have hj' := h j (List.mem_range.2 hjN)
  rw [hjY] at hj'
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hj'
  rcases hj' with (h1 | h1) | h1
  · exact absurd (RepS_unique hY (h1 ▸ RepS_one)) hB1
  · exact RepS_unique hY (h1 ▸ negOne_rep)
  · exfalso
    have e : mulD Y (packRows X) = mulD X (packRows Y) :=
      RepS_dg_unique (RepS_mul hY hX) (hcomm ▸ RepS_mul hX hY)
    simp [e] at h1

end CFSG.LeanEval.Ore.B3B
