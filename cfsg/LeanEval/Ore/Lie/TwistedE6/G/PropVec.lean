module

public import LeanEval.Ore.Lie.TwistedE6.G.DirtApply
public import LeanEval.Ore.Lie.TwistedE6.G.Coord

/-!
# ²E₆ propagation across an orbit–orbit edge: the chain of basis vectors `v → m → w`
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.Minuscule
  CFSG.LieType.Steinberg.TwistedE6 MinData.Valid

/-- `m0 = s_{rs} v`, `w = s_{rt} m0` -/
@[expose, reducible] def vM (js jt : Fin (Tag.rank .F4)) (v : Fin e6Data.d) : Fin e6Data.d :=
  e6Data_valid.sRefl (nodeR js) v

@[expose, reducible] def vW (js jt : Fin (Tag.rank .F4)) (v : Fin e6Data.d) : Fin e6Data.d :=
  e6Data_valid.sRefl (nodeR jt) (vM js jt v)

/-- conditions on the base vector `v` of an edge from source `js` to target `jt`, stated on weights -/
@[expose] def EdgeVec (js jt : Fin (Tag.rank .F4)) (v : Fin e6Data.d) : Prop :=
  e6Data.wt v (nodeR js) = -1 ∧
  MinData.reflectWeight (nodeR js) (e6Data.wt v) (nodeR jt) = -1 ∧
  (∀ i ∈ orbNodes js, i ≠ nodeR js → e6Data.wt v i ≠ -1) ∧
  e6Data.wt v (nodeR jt) ≠ -1 ∧
  (∀ i ∈ orbNodes jt, i ≠ nodeR jt → e6Data.wt v i ≠ -1) ∧
  (∀ i ∈ orbNodes jt, i ≠ nodeR jt → MinData.reflectWeight (nodeR js) (e6Data.wt v) i ≠ 1) ∧
  (∀ i ∈ orbNodes jt, i ≠ nodeR jt → MinData.reflectWeight (nodeR js) (e6Data.wt v) i ≠ -1) ∧
  (∀ i ∈ orbNodes jt, i ≠ nodeR jt →
    MinData.reflectWeight (nodeR jt) (MinData.reflectWeight (nodeR js) (e6Data.wt v)) i ≠ 1) ∧
  MinData.reflectWeight (nodeR jt) (MinData.reflectWeight (nodeR js) (e6Data.wt v)) (nodeR js) ≠ -1

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 200000 in
instance (js jt : Fin (Tag.rank .F4)) (v : Fin e6Data.d) : Decidable (EdgeVec js jt v) := by
  unfold EdgeVec; infer_instance

theorem wt_vM (js jt : Fin (Tag.rank .F4)) (v : Fin e6Data.d) :
    e6Data.wt (vM js jt v) = MinData.reflectWeight (nodeR js) (e6Data.wt v) :=
  e6Data_valid.wt_sRefl _ _

theorem wt_vW (js jt : Fin (Tag.rank .F4)) (v : Fin e6Data.d) :
    e6Data.wt (vW js jt v) =
      MinData.reflectWeight (nodeR jt) (MinData.reflectWeight (nodeR js) (e6Data.wt v)) := by
  rw [vW, e6Data_valid.wt_sRefl, wt_vM]

/-- the conditions in terms of `vM`, `vW` -/
@[expose] def EdgeFacts (js jt : Fin (Tag.rank .F4)) (v : Fin e6Data.d) : Prop :=
  e6Data.wt v (nodeR js) = -1 ∧ e6Data.wt (vM js jt v) (nodeR jt) = -1 ∧
  (∀ i ∈ orbNodes js, i ≠ nodeR js → e6Data.wt v i ≠ -1) ∧
  e6Data.wt v (nodeR jt) ≠ -1 ∧
  (∀ i ∈ orbNodes jt, i ≠ nodeR jt → e6Data.wt v i ≠ -1) ∧
  (∀ i ∈ orbNodes jt, i ≠ nodeR jt → e6Data.wt (vM js jt v) i ≠ 1) ∧
  (∀ i ∈ orbNodes jt, i ≠ nodeR jt → e6Data.wt (vM js jt v) i ≠ -1) ∧
  (∀ i ∈ orbNodes jt, i ≠ nodeR jt → e6Data.wt (vW js jt v) i ≠ 1) ∧
  e6Data.wt (vW js jt v) (nodeR js) ≠ -1

theorem EdgeVec.facts {js jt : Fin (Tag.rank .F4)} {v : Fin e6Data.d} (h : EdgeVec js jt v) :
    EdgeFacts js jt v := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := h
  refine ⟨c1, ?_, c3, c4, c5, ?_, ?_, ?_, ?_⟩
  · rw [wt_vM]; exact c2
  · intro i hi hne; rw [wt_vM]; exact c6 i hi hne
  · intro i hi hne; rw [wt_vM]; exact c7 i hi hne
  · intro i hi hne; rw [wt_vW]; exact c8 i hi hne
  · rw [wt_vW]; exact c9

end CFSG.LeanEval.Ore.TwistedE6Core
