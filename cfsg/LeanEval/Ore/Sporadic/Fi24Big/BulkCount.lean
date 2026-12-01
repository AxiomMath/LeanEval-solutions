module

public import LeanEval.Ore.Sporadic.Fi24Big.BulkPop
public import LeanEval.Ore.Sporadic.Fi24Big.BulkHyp
public import LeanEval.Ore.Sporadic.CertKitBig.Orb

/-!
# Fi24' count invariants: a `Cset`-invariant refuting a dead orbit representative

`refPts τ ord i z` lists the base prefix, the `τ`-orbit of the candidate `z` and the `τ`-powers of the earlier
base points; `typeCnt Q pat` counts the points with prescribed `labC`-pattern against `Q`.  An element `y`
of `Cset` (commuting with `τ`, fixing `0..i-1`, `y i = r`) maps `refPts τ ord i i` to `refPts τ ord i r`
and preserves `labC`, so the counts agree for a live `r`.
-/

public section

namespace CFSG.LeanEval.Ore.Fi24S

open Equiv CFSG.LeanEval.Ore.CertKitBig

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

@[expose] def refPts (τ : P 306936) (ord i z : ℕ) : List ℕ :=
  (List.range i) ++ (List.range ord).map (fun e => app (τ ^ e) z) ++
    (List.range i).flatMap (fun j => (List.range' 1 (ord - 1)).map (fun e => app (τ ^ e) j))

@[expose] noncomputable def typeCnt (Q pat : List ℕ) : ℕ :=
  ((List.range 306936).filter fun p =>
    (List.range Q.length).all fun k => fi24T.labC p (Q.getD k 0) == pat.getD k 0).length

theorem refPts_lt (τ : P 306936) (ord i z : ℕ) (hi : i < 306936) (hz : z < 306936) :
    ∀ q ∈ refPts τ ord i z, q < 306936 := by
  intro q hq
  unfold refPts at hq
  simp only [List.mem_append, List.mem_range, List.mem_map, List.mem_flatMap, List.mem_range'] at hq
  rcases hq with (hq | ⟨e, _, rfl⟩) | ⟨j, hj, e, _, rfl⟩
  · omega
  · exact app_lt _ hz
  · exact app_lt _ (by omega)

theorem refPts_map {τ y : P 306936} (hc : y * τ = τ * y) {ord i r : ℕ}
    (hfix : ∀ j < i, app y j = j) (hr : app y i = r) :
    refPts τ ord i r = (refPts τ ord i i).map (app y) := by
  have hcm : Commute y τ := hc
  have hcomm : ∀ e x, app (τ ^ e) (app y x) = app y (app (τ ^ e) x) := by
    intro e x
    have : y * τ ^ e = τ ^ e * y := (hcm.pow_right e).eq
    rw [← app_mul, ← app_mul, this]
  unfold refPts
  simp only [List.map_append, List.map_map, List.map_flatMap]
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) ?_
  · symm
    rw [List.map_congr_left (g := id) (fun j hj => hfix j (List.mem_range.1 hj))]
    exact List.map_id _
  · apply List.map_congr_left
    intro e _
    simp only [Function.comp_apply]
    rw [← hr, hcomm]
  · apply List.flatMap_congr
    intro j hj
    apply List.map_congr_left
    intro e _
    simp only [Function.comp_apply]
    rw [← hcomm, hfix j (List.mem_range.1 hj)]

end CFSG.LeanEval.Ore.Fi24S
