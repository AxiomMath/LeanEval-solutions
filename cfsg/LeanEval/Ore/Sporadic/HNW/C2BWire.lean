module

public import LeanEval.Ore.Sporadic.HNW.Bridge
public import LeanEval.Ore.Sporadic.HNE.Export
public import LeanEval.Ore.Sporadic.HND.Transport
public import LeanEval.Ore.Sporadic.HND.Inputs
public import LeanEval.Ore.Sporadic.HNW.HncC_4c
public import LeanEval.Ore.Sporadic.HNW.HncC_10c
public import LeanEval.Ore.Sporadic.HNW.HncC_10d
public import LeanEval.Ore.Sporadic.HNW.HncC_10e
public import LeanEval.Ore.Sporadic.HNW.HncC_10g
public import LeanEval.Ore.Sporadic.HNW.HncC_10h
public import LeanEval.Ore.Sporadic.HNW.HncC_12c
public import LeanEval.Ore.Sporadic.HNW.HncC_20a
public import LeanEval.Ore.Sporadic.HNW.HncC_20b
public import LeanEval.Ore.Sporadic.HNW.HncC_20d
public import LeanEval.Ore.Sporadic.HNW.HncC_20e
public import LeanEval.Ore.Sporadic.HNW.HncC_30b
public import LeanEval.Ore.Sporadic.HNW.HncC_30c

/-!
# HN: the 13 `C(2B)` centraliser bounds and the 5 even-twin non-conjugacies, in `HND` form

`HNE.Export` gives `|C_JH(r_cls)| ≤ c` for `r_cls = evalWord (hGen 4 ·) w_cls`; `HncC_<cls>` gives a `JH` conjugator
`y` with `y r_cls y⁻¹ = evalWord abg (rep word)` (kernel-checked); `Bridge` and `HND.Transport` carry this to `PH`.
Note `r_10d ~ rep(10e)` and `r_10e ~ rep(10d)` (GAP labels of the twins are swapped), which is harmless.
-/

public section

namespace CFSG.LeanEval.Ore.HNW

open CFSG.Sporadic.HNSchreier CFSG.Sporadic.LySchreier CFSG.LeanEval.Ore CFSG.LeanEval.Ore.HNCls
  CFSG.LeanEval.Ore.HND

theorem repP_eq (i : Fin 54) (ints : List ℤ) (h : (repW i).map cv = ints)
    (hlt : ∀ l ∈ repW i, l < 4) : repP i = jEquivP (evalWord HNData.abg ints) := by
  apply Subtype.ext
  rw [← h, eval_bridge (repW i) hlt]
  rfl

theorem conj_wire {r : JH} {i : Fin 54} {ints : List ℤ} (hy : ∃ y : JH, y * r * y⁻¹ = evalWord HNData.abg ints)
    (hrep : repP i = jEquivP (evalWord HNData.abg ints)) : ∃ y : PH, y * jEquivP r * y⁻¹ = repP i := by
  obtain ⟨y, hy⟩ := hy
  refine ⟨jEquivP y, ?_⟩
  rw [hrep, ← hy]; simp

theorem hcent_wire {r : JH} {c : ℕ} {i : Fin 54} {ints : List ℤ}
    (hb : Nat.card (Subgroup.centralizer ({r} : Set JH)) ≤ c)
    (hy : ∃ y : JH, y * r * y⁻¹ = evalWord HNData.abg ints)
    (hrep : repP i = jEquivP (evalWord HNData.abg ints)) :
    Nat.card (Subgroup.centralizer ({repP i} : Set PH)) ≤ c := by
  obtain ⟨y, hy'⟩ := conj_wire hy hrep
  exact hcent_transport hb y hy'

theorem hnc_wire {r r' : JH} {i j : Fin 54} {ints ints' : List ℤ} (hb : ¬ IsConj r r')
    (hy : ∃ y : JH, y * r * y⁻¹ = evalWord HNData.abg ints)
    (hy' : ∃ y : JH, y * r' * y⁻¹ = evalWord HNData.abg ints')
    (hrep : repP i = jEquivP (evalWord HNData.abg ints))
    (hrep' : repP j = jEquivP (evalWord HNData.abg ints')) : ¬ IsConj (repP i) (repP j) := by
  obtain ⟨y, h1⟩ := conj_wire hy hrep
  obtain ⟨y', h2⟩ := conj_wire hy' hrep'
  exact hnc_transport hb y y' h1 h2

theorem hcent_4c' : Nat.card (Subgroup.centralizer {repP ⟨7, by norm_num⟩}) ≤ cTab ⟨7, by norm_num⟩ := by
  have hc : cTab ⟨7, by decide⟩ = 3840 := by decide +kernel
  rw [hc]
  exact hcent_wire HNE.hcent_C2B_4c conjC_4c
    (repP_eq ⟨7, by decide⟩ [-2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1] (by decide +kernel) (by decide +kernel))

theorem hcent_10c' : Nat.card (Subgroup.centralizer {repP ⟨22, by norm_num⟩}) ≤ cTab ⟨22, by norm_num⟩ := by
  have hc : cTab ⟨22, by decide⟩ = 800 := by decide +kernel
  rw [hc]
  exact hcent_wire HNE.hcent_C2B_10c conjC_10c
    (repP_eq ⟨22, by decide⟩ [-2, 1, -2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, 2, 1] (by decide +kernel) (by decide +kernel))

theorem hcent_10e' : Nat.card (Subgroup.centralizer {repP ⟨24, by norm_num⟩}) ≤ cTab ⟨24, by norm_num⟩ := by
  have hc : cTab ⟨24, by decide⟩ = 600 := by decide +kernel
  rw [hc]
  exact hcent_wire HNE.hcent_C2B_10d conjC_10d
    (repP_eq ⟨24, by decide⟩ [-2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1] (by decide +kernel) (by decide +kernel))

theorem hcent_10d' : Nat.card (Subgroup.centralizer {repP ⟨23, by norm_num⟩}) ≤ cTab ⟨23, by norm_num⟩ := by
  have hc : cTab ⟨23, by decide⟩ = 600 := by decide +kernel
  rw [hc]
  exact hcent_wire HNE.hcent_C2B_10e conjC_10e
    (repP_eq ⟨23, by decide⟩ [-2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1] (by decide +kernel) (by decide +kernel))

theorem hcent_10g' : Nat.card (Subgroup.centralizer {repP ⟨26, by norm_num⟩}) ≤ cTab ⟨26, by norm_num⟩ := by
  have hc : cTab ⟨26, by decide⟩ = 100 := by decide +kernel
  rw [hc]
  exact hcent_wire HNE.hcent_C2B_10g conjC_10g
    (repP_eq ⟨26, by decide⟩ [-2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, 2, 1] (by decide +kernel) (by decide +kernel))

theorem hcent_10h' : Nat.card (Subgroup.centralizer {repP ⟨27, by norm_num⟩}) ≤ cTab ⟨27, by norm_num⟩ := by
  have hc : cTab ⟨27, by decide⟩ = 100 := by decide +kernel
  rw [hc]
  exact hcent_wire HNE.hcent_C2B_10h conjC_10h
    (repP_eq ⟨27, by decide⟩ [-2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, 2, 1] (by decide +kernel) (by decide +kernel))

theorem hcent_12c' : Nat.card (Subgroup.centralizer {repP ⟨31, by norm_num⟩}) ≤ cTab ⟨31, by norm_num⟩ := by
  have hc : cTab ⟨31, by decide⟩ = 12 := by decide +kernel
  rw [hc]
  exact hcent_wire HNE.hcent_C2B_12c conjC_12c
    (repP_eq ⟨31, by decide⟩ [-2, 1, -2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1] (by decide +kernel) (by decide +kernel))

theorem hcent_20a' : Nat.card (Subgroup.centralizer {repP ⟨38, by norm_num⟩}) ≤ cTab ⟨38, by norm_num⟩ := by
  have hc : cTab ⟨38, by decide⟩ = 80 := by decide +kernel
  rw [hc]
  exact hcent_wire HNE.hcent_C2B_20a conjC_20a
    (repP_eq ⟨38, by decide⟩ [-2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1] (by decide +kernel) (by decide +kernel))

theorem hcent_20b' : Nat.card (Subgroup.centralizer {repP ⟨39, by norm_num⟩}) ≤ cTab ⟨39, by norm_num⟩ := by
  have hc : cTab ⟨39, by decide⟩ = 80 := by decide +kernel
  rw [hc]
  exact hcent_wire HNE.hcent_C2B_20b conjC_20b
    (repP_eq ⟨39, by decide⟩ [-2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1] (by decide +kernel) (by decide +kernel))

theorem hcent_20d' : Nat.card (Subgroup.centralizer {repP ⟨41, by norm_num⟩}) ≤ cTab ⟨41, by norm_num⟩ := by
  have hc : cTab ⟨41, by decide⟩ = 20 := by decide +kernel
  rw [hc]
  exact hcent_wire HNE.hcent_C2B_20d conjC_20d
    (repP_eq ⟨41, by decide⟩ [-2, 1, 2, 1, 2, 1] (by decide +kernel) (by decide +kernel))

theorem hcent_20e' : Nat.card (Subgroup.centralizer {repP ⟨42, by norm_num⟩}) ≤ cTab ⟨42, by norm_num⟩ := by
  have hc : cTab ⟨42, by decide⟩ = 20 := by decide +kernel
  rw [hc]
  exact hcent_wire HNE.hcent_C2B_20e conjC_20e
    (repP_eq ⟨42, by decide⟩ [-2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1] (by decide +kernel) (by decide +kernel))

theorem hcent_30b' : Nat.card (Subgroup.centralizer {repP ⟨48, by norm_num⟩}) ≤ cTab ⟨48, by norm_num⟩ := by
  have hc : cTab ⟨48, by decide⟩ = 30 := by decide +kernel
  rw [hc]
  exact hcent_wire HNE.hcent_C2B_30b conjC_30b
    (repP_eq ⟨48, by decide⟩ [-2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1] (by decide +kernel) (by decide +kernel))

theorem hcent_30c' : Nat.card (Subgroup.centralizer {repP ⟨49, by norm_num⟩}) ≤ cTab ⟨49, by norm_num⟩ := by
  have hc : cTab ⟨49, by decide⟩ = 30 := by decide +kernel
  rw [hc]
  exact hcent_wire HNE.hcent_C2B_30c conjC_30c
    (repP_eq ⟨49, by decide⟩ [-2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1] (by decide +kernel) (by decide +kernel))

theorem hnc_10d_10e_aux : ¬ IsConj (repP ⟨24, by decide⟩) (repP ⟨23, by decide⟩) :=
  hnc_wire HNE.hnc_C2B_10d_10e conjC_10d conjC_10e
    (repP_eq ⟨24, by decide⟩ [-2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1] (by decide +kernel) (by decide +kernel))
    (repP_eq ⟨23, by decide⟩ [-2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1] (by decide +kernel) (by decide +kernel))

theorem hnc_10d_10e' : ¬ IsConj (repP ⟨23, by norm_num⟩) (repP ⟨24, by norm_num⟩) :=
  fun h => hnc_10d_10e_aux h.symm

theorem hnc_10g_10h_aux : ¬ IsConj (repP ⟨26, by decide⟩) (repP ⟨27, by decide⟩) :=
  hnc_wire HNE.hnc_C2B_10g_10h conjC_10g conjC_10h
    (repP_eq ⟨26, by decide⟩ [-2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, 2, 1] (by decide +kernel) (by decide +kernel))
    (repP_eq ⟨27, by decide⟩ [-2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, 2, 1] (by decide +kernel) (by decide +kernel))

theorem hnc_10g_10h' : ¬ IsConj (repP ⟨26, by norm_num⟩) (repP ⟨27, by norm_num⟩) := hnc_10g_10h_aux

theorem hnc_20a_20b_aux : ¬ IsConj (repP ⟨38, by decide⟩) (repP ⟨39, by decide⟩) :=
  hnc_wire HNE.hnc_C2B_20a_20b conjC_20a conjC_20b
    (repP_eq ⟨38, by decide⟩ [-2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1] (by decide +kernel) (by decide +kernel))
    (repP_eq ⟨39, by decide⟩ [-2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1] (by decide +kernel) (by decide +kernel))

theorem hnc_20a_20b' : ¬ IsConj (repP ⟨38, by norm_num⟩) (repP ⟨39, by norm_num⟩) := hnc_20a_20b_aux

theorem hnc_20d_20e_aux : ¬ IsConj (repP ⟨41, by decide⟩) (repP ⟨42, by decide⟩) :=
  hnc_wire HNE.hnc_C2B_20d_20e conjC_20d conjC_20e
    (repP_eq ⟨41, by decide⟩ [-2, 1, 2, 1, 2, 1] (by decide +kernel) (by decide +kernel))
    (repP_eq ⟨42, by decide⟩ [-2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1] (by decide +kernel) (by decide +kernel))

theorem hnc_20d_20e' : ¬ IsConj (repP ⟨41, by norm_num⟩) (repP ⟨42, by norm_num⟩) := hnc_20d_20e_aux

theorem hnc_30b_30c_aux : ¬ IsConj (repP ⟨48, by decide⟩) (repP ⟨49, by decide⟩) :=
  hnc_wire HNE.hnc_C2B_30b_30c conjC_30b conjC_30c
    (repP_eq ⟨48, by decide⟩ [-2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1] (by decide +kernel) (by decide +kernel))
    (repP_eq ⟨49, by decide⟩ [-2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1] (by decide +kernel) (by decide +kernel))

theorem hnc_30b_30c' : ¬ IsConj (repP ⟨48, by norm_num⟩) (repP ⟨49, by norm_num⟩) := hnc_30b_30c_aux

end CFSG.LeanEval.Ore.HNW
