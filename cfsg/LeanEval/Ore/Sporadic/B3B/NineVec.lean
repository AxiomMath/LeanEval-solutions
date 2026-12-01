module

public import LeanEval.Ore.Sporadic.B3B.NineS
public import LeanEval.Ore.Sporadic.B3B.NineKappa

/-!
# 9-layer: vectors of `F₃^8` as digit lists
-/

public section

namespace CFSG.LeanEval.Ore.B3B

open scoped Matrix
open Finset

abbrev Vl : Type := List Nat

/-- the vector of a digit list -/
@[expose] def toVec (v : Vl) : V := fun i => (((v.getD i 0 : ℕ)) : ZMod 3)

/-- well formed: `8` digits `< 3` -/
@[expose] def WFv (v : Vl) : Prop := v.length = 8 ∧ ∀ d ∈ v, d < 3

instance (v : Vl) : Decidable (WFv v) := by unfold WFv; infer_instance

/-- matrix times vector -/
@[expose] def mv (A : Dg) (v : Vl) : Vl := A.map fun row => mrp row v % 3

/-- `u + v` -/
@[expose] def vadd (u v : Vl) : Vl := List.zipWith (fun a b => (a + b) % 3) u v

/-- `u - v` -/
@[expose] def vsub (u v : Vl) : Vl := List.zipWith (fun a b => (a + 2 * b) % 3) u v

/-- the vector of a function -/
@[expose] def vecF (f : Fin 8 → ℕ) : Vl := List.ofFn f

theorem WFv_eq {v : Vl} (h : WFv v) : v = vecF fun i => v.getD i 0 := by
  apply List.ext_getElem
  · simp [vecF, h.1]
  · intro i h1 h2
    simp only [vecF, List.getElem_ofFn]
    simp [List.getD_eq_getElem?_getD, h1]

theorem WFv_bound {v : Vl} (h : WFv v) (i : Fin 8) : v.getD i 0 < 3 := by
  have hi : (i : ℕ) < v.length := by simp [h.1]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact h.2 _ (List.getElem_mem hi)

theorem WFv_vecF (f : Fin 8 → ℕ) (hf : ∀ i, f i < 3) : WFv (vecF f) := by
  refine ⟨by simp [vecF], fun d hd => ?_⟩
  simp only [vecF, List.mem_ofFn] at hd
  obtain ⟨i, rfl⟩ := hd
  exact hf i

theorem vecF_getD (f : Fin 8 → ℕ) (i : Fin 8) : (vecF f).getD i 0 = f i := by
  simp only [vecF, List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.is_lt, dite_true, Option.getD_some,
    Fin.eta]

theorem toVec_vecF (f : Fin 8 → ℕ) : toVec (vecF f) = fun i => ((f i : ℕ) : ZMod 3) := by
  funext i; simp only [toVec, vecF_getD]

theorem WFv_ofF {v : Vl} (h : WFv v) : ∃ f : Fin 8 → ℕ, (∀ i, f i < 3) ∧ v = vecF f :=
  ⟨fun i => v.getD i 0, WFv_bound h, WFv_eq h⟩

theorem mv_ofF (g : Fin 8 → Fin 8 → ℕ) (f : Fin 8 → ℕ) :
    mv (ofF g) (vecF f) = vecF fun i => (∑ l : Fin 8, g i l * f l) % 3 := by
  unfold mv ofF vecF
  rw [List.map_ofFn]
  refine congrArg List.ofFn (funext fun i => ?_)
  simp only [Function.comp_def]
  rw [mrp_ofFn]

theorem mv_sound {A : Dg} {v : Vl} (hA : WF A) (hv : WFv v) :
    WFv (mv A v) ∧ toVec (mv A v) = toMat A *ᵥ toVec v := by
  obtain ⟨g, hg, rfl⟩ := WF_ofF_eq hA
  obtain ⟨f, hf, rfl⟩ := WFv_ofF hv
  rw [mv_ofF]
  refine ⟨WFv_vecF _ fun i => Nat.mod_lt _ (by norm_num), ?_⟩
  rw [toVec_vecF, toVec_vecF, toMat_ofF]
  funext i
  simp [Matrix.mulVec, dotProduct, ZMod.natCast_mod]

theorem vadd_ofF (f g : Fin 8 → ℕ) :
    vadd (vecF f) (vecF g) = vecF fun i => (f i + g i) % 3 := by
  unfold vadd vecF
  apply List.ext_getElem <;> simp

theorem vsub_ofF (f g : Fin 8 → ℕ) :
    vsub (vecF f) (vecF g) = vecF fun i => (f i + 2 * g i) % 3 := by
  unfold vsub vecF
  apply List.ext_getElem <;> simp

theorem vadd_sound {u v : Vl} (hu : WFv u) (hv : WFv v) :
    WFv (vadd u v) ∧ toVec (vadd u v) = toVec u + toVec v := by
  obtain ⟨f, hf, rfl⟩ := WFv_ofF hu
  obtain ⟨g, hg, rfl⟩ := WFv_ofF hv
  rw [vadd_ofF]
  refine ⟨WFv_vecF _ fun i => Nat.mod_lt _ (by norm_num), ?_⟩
  rw [toVec_vecF, toVec_vecF, toVec_vecF]
  funext i
  simp [ZMod.natCast_mod]

theorem vsub_sound {u v : Vl} (hu : WFv u) (hv : WFv v) :
    WFv (vsub u v) ∧ toVec (vsub u v) = toVec u - toVec v := by
  obtain ⟨f, hf, rfl⟩ := WFv_ofF hu
  obtain ⟨g, hg, rfl⟩ := WFv_ofF hv
  rw [vsub_ofF]
  refine ⟨WFv_vecF _ fun i => Nat.mod_lt _ (by norm_num), ?_⟩
  rw [toVec_vecF, toVec_vecF, toVec_vecF]
  funext i
  have h3 : (3 : ZMod 3) = 0 := by decide
  simp only [ZMod.natCast_mod, Pi.sub_apply]
  push_cast
  linear_combination (g i : ZMod 3) * h3

theorem toVec_inj {u v : Vl} (hu : WFv u) (hv : WFv v) (h : toVec u = toVec v) : u = v := by
  obtain ⟨f, hf, rfl⟩ := WFv_ofF hu
  obtain ⟨g, hg, rfl⟩ := WFv_ofF hv
  congr 1
  funext i
  have := congrFun h i
  simp only [toVec_vecF] at this
  have h2 := congrArg ZMod.val this
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hf i), Nat.mod_eq_of_lt (hg i)] at h2
  exact h2

end CFSG.LeanEval.Ore.B3B
