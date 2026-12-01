module

public import LeanEval.Ore.Sporadic.HND.Inputs
public import LeanEval.Ore.Sporadic.HND.Comm13
public import LeanEval.Ore.Sporadic.HNW.Assemble
public import LeanEval.Ore.Sporadic.HNW.Hnc5
public import LeanEval.Ore.Sporadic.HNW.Hnc10_20
public import LeanEval.Ore.Sporadic.HNW.C2BWire
public import LeanEval.Ore.Sporadic.HNC2A.Final
public import LeanEval.Ore.Sporadic.HNK.WireHND
public import LeanEval.Ore.Sporadic.HNW.Hcent25
public import LeanEval.Ore.Sporadic.HN5b.Hcent

/-!
# HN: the inputs of the 54-class partition proof

Every input is proved: the `hcent_<cls>` centraliser bounds and `hnc_<a>_<b>` non-conjugacy lemmas come from
`HNE/Export` (C(2B), via `HNW/C2BWire`), `HNC2A` (C(2A) block), `HN5b` (5b), `HNK/WireHND` (scans of 6fdd9bfa and 7235ace5),
`HNW/Hcent25` (25a/25b) and `HNW/Hnc10_20`, `HNW/Hnc5` (Fix on Ω₂); the commutator witnesses come from `HNW/Assemble`.
See `tasks/spor-HN-status.md`.
-/

public section

namespace CFSG.LeanEval.Ore.HND

open CFSG.Sporadic.HNSchreier CFSG.LeanEval.Ore.HNCls

/-- the 13 classes handled by `Comm13` (0-based indices into `Fin 54`) -/
@[expose] def SetD : Finset ℕ := {7, 22, 23, 24, 26, 27, 31, 38, 39, 41, 42, 48, 49}

/-- `|C(2A)| ≤ |2.HS.2|`, the hypothesis of the C(2A) block (`HNC2A`): class 2a is one of the fusing classes -/
theorem h2a_HN : Nat.card (Subgroup.centralizer ({wordPH [0]} : Set PH)) ≤ 177408000 := by
  have h := cent_fusion ⟨1, by norm_num⟩ (by decide +kernel)
  have e1 : repW ⟨1, by norm_num⟩ = [0] := by decide +kernel
  have e2 : cTabC ⟨1, by norm_num⟩ = 177408000 := by decide +kernel
  rw [e1, e2] at h
  exact h

/-- **open** (HN-0 C(2B) model (s-HN-0-lean / HNE)): `|C(4c)| ≤ c`. -/
theorem hcent_4c : Nat.card (Subgroup.centralizer {repP ⟨7, by norm_num⟩}) ≤ cTab ⟨7, by norm_num⟩ := by
  exact CFSG.LeanEval.Ore.HNW.hcent_4c'

/-- **open** (s-HN-5b (C(5B) route)): `|C(5b)| ≤ c`. -/
theorem hcent_5b : Nat.card (Subgroup.centralizer {repP ⟨9, by norm_num⟩}) ≤ cTab ⟨9, by norm_num⟩ := by
  exact hcent_5b'

/-- **open** (open (no small action; backtrack over A12 chain)): `|C(5c)| ≤ c`. -/
theorem hcent_5c : Nat.card (Subgroup.centralizer {repP ⟨10, by norm_num⟩}) ≤ cTab ⟨10, by norm_num⟩ := by
  exact CFSG.LeanEval.Ore.HNK.hcent_5c_w

/-- **open** (open (no small action; backtrack over A12 chain)): `|C(5d)| ≤ c`. -/
theorem hcent_5d : Nat.card (Subgroup.centralizer {repP ⟨11, by norm_num⟩}) ≤ cTab ⟨11, by norm_num⟩ := by
  exact CFSG.LeanEval.Ore.HNK.hcent_5d_w

/-- **open** (920ff84b (C(2A) block)): `|C(8a)| ≤ c`. -/
theorem hcent_8a : Nat.card (Subgroup.centralizer {repP ⟨17, by norm_num⟩}) ≤ cTab ⟨17, by norm_num⟩ := by
  exact (CFSG.LeanEval.Ore.HNC2A.c2a_hcent h2a_HN).1

/-- **open** (920ff84b (C(2A) block)): `|C(10a)| ≤ c`. -/
theorem hcent_10a : Nat.card (Subgroup.centralizer {repP ⟨20, by norm_num⟩}) ≤ cTab ⟨20, by norm_num⟩ := by
  exact (CFSG.LeanEval.Ore.HNC2A.c2a_hcent h2a_HN).2.1

/-- **open** (HN-0 C(2B) model (s-HN-0-lean / HNE)): `|C(10c)| ≤ c`. -/
theorem hcent_10c : Nat.card (Subgroup.centralizer {repP ⟨22, by norm_num⟩}) ≤ cTab ⟨22, by norm_num⟩ := by
  exact CFSG.LeanEval.Ore.HNW.hcent_10c'

/-- **open** (HN-0 C(2B) model (s-HN-0-lean / HNE)): `|C(10d)| ≤ c`. -/
theorem hcent_10d : Nat.card (Subgroup.centralizer {repP ⟨23, by norm_num⟩}) ≤ cTab ⟨23, by norm_num⟩ := by
  exact CFSG.LeanEval.Ore.HNW.hcent_10d'

/-- **open** (HN-0 C(2B) model (s-HN-0-lean / HNE)): `|C(10e)| ≤ c`. -/
theorem hcent_10e : Nat.card (Subgroup.centralizer {repP ⟨24, by norm_num⟩}) ≤ cTab ⟨24, by norm_num⟩ := by
  exact CFSG.LeanEval.Ore.HNW.hcent_10e'

/-- **open** (HN-0 C(2B) model (s-HN-0-lean / HNE)): `|C(10g)| ≤ c`. -/
theorem hcent_10g : Nat.card (Subgroup.centralizer {repP ⟨26, by norm_num⟩}) ≤ cTab ⟨26, by norm_num⟩ := by
  exact CFSG.LeanEval.Ore.HNW.hcent_10g'

/-- **open** (HN-0 C(2B) model (s-HN-0-lean / HNE)): `|C(10h)| ≤ c`. -/
theorem hcent_10h : Nat.card (Subgroup.centralizer {repP ⟨27, by norm_num⟩}) ≤ cTab ⟨27, by norm_num⟩ := by
  exact CFSG.LeanEval.Ore.HNW.hcent_10h'

/-- **open** (HN-0 C(2B) model (s-HN-0-lean / HNE)): `|C(12c)| ≤ c`. -/
theorem hcent_12c : Nat.card (Subgroup.centralizer {repP ⟨31, by norm_num⟩}) ≤ cTab ⟨31, by norm_num⟩ := by
  exact CFSG.LeanEval.Ore.HNW.hcent_12c'

/-- **open** (HN-0 C(3B) route): `|C(15b)| ≤ c`. -/
theorem hcent_15b : Nat.card (Subgroup.centralizer {repP ⟨34, by norm_num⟩}) ≤ cTab ⟨34, by norm_num⟩ := by
  exact CFSG.LeanEval.Ore.HNK.hcent_15b_w

/-- **open** (HN-0 C(3B) route): `|C(15c)| ≤ c`. -/
theorem hcent_15c : Nat.card (Subgroup.centralizer {repP ⟨35, by norm_num⟩}) ≤ cTab ⟨35, by norm_num⟩ := by
  exact CFSG.LeanEval.Ore.HNK.hcent_15c_w

/-- **open** (open (cyclic-Sylow arithmetic, tasks/spor-cyclic.md)): `|C(19a)| ≤ c`. -/
theorem hcent_19a : Nat.card (Subgroup.centralizer {repP ⟨36, by norm_num⟩}) ≤ cTab ⟨36, by norm_num⟩ := by
  exact CFSG.LeanEval.Ore.HNK.hcent_19a_w

/-- **open** (open (cyclic-Sylow arithmetic, tasks/spor-cyclic.md)): `|C(19b)| ≤ c`. -/
theorem hcent_19b : Nat.card (Subgroup.centralizer {repP ⟨37, by norm_num⟩}) ≤ cTab ⟨37, by norm_num⟩ := by
  exact CFSG.LeanEval.Ore.HNK.hcent_19b_w

/-- **open** (HN-0 C(2B) model (s-HN-0-lean / HNE)): `|C(20a)| ≤ c`. -/
theorem hcent_20a : Nat.card (Subgroup.centralizer {repP ⟨38, by norm_num⟩}) ≤ cTab ⟨38, by norm_num⟩ := by
  exact CFSG.LeanEval.Ore.HNW.hcent_20a'

/-- **open** (HN-0 C(2B) model (s-HN-0-lean / HNE)): `|C(20b)| ≤ c`. -/
theorem hcent_20b : Nat.card (Subgroup.centralizer {repP ⟨39, by norm_num⟩}) ≤ cTab ⟨39, by norm_num⟩ := by
  exact CFSG.LeanEval.Ore.HNW.hcent_20b'

/-- **open** (HN-0 C(2B) model (s-HN-0-lean / HNE)): `|C(20d)| ≤ c`. -/
theorem hcent_20d : Nat.card (Subgroup.centralizer {repP ⟨41, by norm_num⟩}) ≤ cTab ⟨41, by norm_num⟩ := by
  exact CFSG.LeanEval.Ore.HNW.hcent_20d'

/-- **open** (HN-0 C(2B) model (s-HN-0-lean / HNE)): `|C(20e)| ≤ c`. -/
theorem hcent_20e : Nat.card (Subgroup.centralizer {repP ⟨42, by norm_num⟩}) ≤ cTab ⟨42, by norm_num⟩ := by
  exact CFSG.LeanEval.Ore.HNW.hcent_20e'

/-- **open** (920ff84b (C(2A) block)): `|C(22a)| ≤ c`. -/
theorem hcent_22a : Nat.card (Subgroup.centralizer {repP ⟨44, by norm_num⟩}) ≤ cTab ⟨44, by norm_num⟩ := by
  exact (CFSG.LeanEval.Ore.HNC2A.c2a_hcent h2a_HN).2.2.1

/-- **open** (s-HN-5b (C(5B) route)): `|C(25a)| ≤ c`. -/
theorem hcent_25a : Nat.card (Subgroup.centralizer {repP ⟨45, by norm_num⟩}) ≤ cTab ⟨45, by norm_num⟩ := by
  exact CFSG.LeanEval.Ore.HNW.hcent_25a'

/-- **open** (s-HN-5b (C(5B) route)): `|C(25b)| ≤ c`. -/
theorem hcent_25b : Nat.card (Subgroup.centralizer {repP ⟨46, by norm_num⟩}) ≤ cTab ⟨46, by norm_num⟩ := by
  exact CFSG.LeanEval.Ore.HNW.hcent_25b'

/-- **open** (HN-0 C(2B) model (s-HN-0-lean / HNE)): `|C(30b)| ≤ c`. -/
theorem hcent_30b : Nat.card (Subgroup.centralizer {repP ⟨48, by norm_num⟩}) ≤ cTab ⟨48, by norm_num⟩ := by
  exact CFSG.LeanEval.Ore.HNW.hcent_30b'

/-- **open** (HN-0 C(2B) model (s-HN-0-lean / HNE)): `|C(30c)| ≤ c`. -/
theorem hcent_30c : Nat.card (Subgroup.centralizer {repP ⟨49, by norm_num⟩}) ≤ cTab ⟨49, by norm_num⟩ := by
  exact CFSG.LeanEval.Ore.HNW.hcent_30c'

/-- **open** (920ff84b (C(2A) block)): `|C(40a)| ≤ c`. -/
theorem hcent_40a : Nat.card (Subgroup.centralizer {repP ⟨52, by norm_num⟩}) ≤ cTab ⟨52, by norm_num⟩ := by
  exact (CFSG.LeanEval.Ore.HNC2A.c2a_hcent h2a_HN).2.2.2.1

/-- **open** (920ff84b (C(2A) block)): `|C(40b)| ≤ c`. -/
theorem hcent_40b : Nat.card (Subgroup.centralizer {repP ⟨53, by norm_num⟩}) ≤ cTab ⟨53, by norm_num⟩ := by
  exact (CFSG.LeanEval.Ore.HNC2A.c2a_hcent h2a_HN).2.2.2.2

theorem hcent0_all : ∀ i, fixTab i = 0 → Nat.card (Subgroup.centralizer {repP i}) ≤ cTab i := by
  intro i hi
  have key : ∀ i : Fin 54, fixTab i = 0 → i = ⟨7, by norm_num⟩ ∨ i = ⟨9, by norm_num⟩ ∨ i = ⟨10, by norm_num⟩ ∨ i = ⟨11, by norm_num⟩ ∨ i = ⟨17, by norm_num⟩ ∨ i = ⟨20, by norm_num⟩ ∨ i = ⟨22, by norm_num⟩ ∨ i = ⟨23, by norm_num⟩ ∨ i = ⟨24, by norm_num⟩ ∨ i = ⟨26, by norm_num⟩ ∨ i = ⟨27, by norm_num⟩ ∨ i = ⟨31, by norm_num⟩ ∨ i = ⟨34, by norm_num⟩ ∨ i = ⟨35, by norm_num⟩ ∨ i = ⟨36, by norm_num⟩ ∨ i = ⟨37, by norm_num⟩ ∨ i = ⟨38, by norm_num⟩ ∨ i = ⟨39, by norm_num⟩ ∨ i = ⟨41, by norm_num⟩ ∨ i = ⟨42, by norm_num⟩ ∨ i = ⟨44, by norm_num⟩ ∨ i = ⟨45, by norm_num⟩ ∨ i = ⟨46, by norm_num⟩ ∨ i = ⟨48, by norm_num⟩ ∨ i = ⟨49, by norm_num⟩ ∨ i = ⟨52, by norm_num⟩ ∨ i = ⟨53, by norm_num⟩ := by decide
  rcases key i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hcent_4c
  · exact hcent_5b
  · exact hcent_5c
  · exact hcent_5d
  · exact hcent_8a
  · exact hcent_10a
  · exact hcent_10c
  · exact hcent_10d
  · exact hcent_10e
  · exact hcent_10g
  · exact hcent_10h
  · exact hcent_12c
  · exact hcent_15b
  · exact hcent_15c
  · exact hcent_19a
  · exact hcent_19b
  · exact hcent_20a
  · exact hcent_20b
  · exact hcent_20d
  · exact hcent_20e
  · exact hcent_22a
  · exact hcent_25a
  · exact hcent_25b
  · exact hcent_30b
  · exact hcent_30c
  · exact hcent_40a
  · exact hcent_40b

/-- the fixed-point-free representatives are commutators (HN-W, `HNW/Assemble.hnw_comm_all`). -/
theorem hcomm0_all : ∀ i, fixTab i = 0 → repP i ∈ commutatorSet PH := by
  intro i hi
  obtain ⟨g, hg, e⟩ := CFSG.LeanEval.Ore.HNW.hnw_comm_all i hi
  have : g = wordPH (repW i) := Subtype.ext e
  rw [repP, ← this]; exact hg

/-- **open**: `5b` and `5c` are not conjugate. -/
theorem hnc_5b_5c : ¬ IsConj (repP ⟨9, by norm_num⟩) (repP ⟨10, by norm_num⟩) := by
  exact CFSG.LeanEval.Ore.HNW.hnc_5b_5c'

/-- **open**: `5b` and `5d` are not conjugate. -/
theorem hnc_5b_5d : ¬ IsConj (repP ⟨9, by norm_num⟩) (repP ⟨11, by norm_num⟩) := by
  exact CFSG.LeanEval.Ore.HNW.hnc_5b_5d'

/-- **open**: `5c` and `5d` are not conjugate. -/
theorem hnc_5c_5d : ¬ IsConj (repP ⟨10, by norm_num⟩) (repP ⟨11, by norm_num⟩) := by
  exact CFSG.LeanEval.Ore.HNK.hnc_5c_5d_w

/-- **open**: `10a` and `10c` are not conjugate. -/
theorem hnc_10a_10c : ¬ IsConj (repP ⟨20, by norm_num⟩) (repP ⟨22, by norm_num⟩) := by
  exact CFSG.LeanEval.Ore.HNW.hnc_10a_10c'

/-- **open**: `10a` and `10d` are not conjugate. -/
theorem hnc_10a_10d : ¬ IsConj (repP ⟨20, by norm_num⟩) (repP ⟨23, by norm_num⟩) := by
  exact CFSG.LeanEval.Ore.HNW.hnc_10a_10d'

/-- **open**: `10a` and `10e` are not conjugate. -/
theorem hnc_10a_10e : ¬ IsConj (repP ⟨20, by norm_num⟩) (repP ⟨24, by norm_num⟩) := by
  exact CFSG.LeanEval.Ore.HNW.hnc_10a_10e'

/-- **open**: `10a` and `10g` are not conjugate. -/
theorem hnc_10a_10g : ¬ IsConj (repP ⟨20, by norm_num⟩) (repP ⟨26, by norm_num⟩) := by
  exact CFSG.LeanEval.Ore.HNW.hnc_10a_10g'

/-- **open**: `10a` and `10h` are not conjugate. -/
theorem hnc_10a_10h : ¬ IsConj (repP ⟨20, by norm_num⟩) (repP ⟨27, by norm_num⟩) := by
  exact CFSG.LeanEval.Ore.HNW.hnc_10a_10h'

/-- **open**: `10c` and `10d` are not conjugate. -/
theorem hnc_10c_10d : ¬ IsConj (repP ⟨22, by norm_num⟩) (repP ⟨23, by norm_num⟩) := by
  exact CFSG.LeanEval.Ore.HNW.hnc_10c_10d'

/-- **open**: `10c` and `10e` are not conjugate. -/
theorem hnc_10c_10e : ¬ IsConj (repP ⟨22, by norm_num⟩) (repP ⟨24, by norm_num⟩) := by
  exact CFSG.LeanEval.Ore.HNW.hnc_10c_10e'

/-- **open**: `10c` and `10g` are not conjugate. -/
theorem hnc_10c_10g : ¬ IsConj (repP ⟨22, by norm_num⟩) (repP ⟨26, by norm_num⟩) := by
  exact CFSG.LeanEval.Ore.HNW.hnc_10c_10g'

/-- **open**: `10c` and `10h` are not conjugate. -/
theorem hnc_10c_10h : ¬ IsConj (repP ⟨22, by norm_num⟩) (repP ⟨27, by norm_num⟩) := by
  exact CFSG.LeanEval.Ore.HNW.hnc_10c_10h'

/-- **open**: `10d` and `10e` are not conjugate. -/
theorem hnc_10d_10e : ¬ IsConj (repP ⟨23, by norm_num⟩) (repP ⟨24, by norm_num⟩) := by
  exact CFSG.LeanEval.Ore.HNW.hnc_10d_10e'

/-- **open**: `10d` and `10g` are not conjugate. -/
theorem hnc_10d_10g : ¬ IsConj (repP ⟨23, by norm_num⟩) (repP ⟨26, by norm_num⟩) := by
  exact CFSG.LeanEval.Ore.HNW.hnc_10d_10g'

/-- **open**: `10d` and `10h` are not conjugate. -/
theorem hnc_10d_10h : ¬ IsConj (repP ⟨23, by norm_num⟩) (repP ⟨27, by norm_num⟩) := by
  exact CFSG.LeanEval.Ore.HNW.hnc_10d_10h'

/-- **open**: `10e` and `10g` are not conjugate. -/
theorem hnc_10e_10g : ¬ IsConj (repP ⟨24, by norm_num⟩) (repP ⟨26, by norm_num⟩) := by
  exact CFSG.LeanEval.Ore.HNW.hnc_10e_10g'

/-- **open**: `10e` and `10h` are not conjugate. -/
theorem hnc_10e_10h : ¬ IsConj (repP ⟨24, by norm_num⟩) (repP ⟨27, by norm_num⟩) := by
  exact CFSG.LeanEval.Ore.HNW.hnc_10e_10h'

/-- **open**: `10g` and `10h` are not conjugate. -/
theorem hnc_10g_10h : ¬ IsConj (repP ⟨26, by norm_num⟩) (repP ⟨27, by norm_num⟩) := by
  exact CFSG.LeanEval.Ore.HNW.hnc_10g_10h'

/-- **open**: `15b` and `15c` are not conjugate. -/
theorem hnc_15b_15c : ¬ IsConj (repP ⟨34, by norm_num⟩) (repP ⟨35, by norm_num⟩) := by
  exact CFSG.LeanEval.Ore.HNK.hnc_15b_15c_w

/-- **open**: `20a` and `20b` are not conjugate. -/
theorem hnc_20a_20b : ¬ IsConj (repP ⟨38, by norm_num⟩) (repP ⟨39, by norm_num⟩) := by
  exact CFSG.LeanEval.Ore.HNW.hnc_20a_20b'

/-- **open**: `20a` and `20d` are not conjugate. -/
theorem hnc_20a_20d : ¬ IsConj (repP ⟨38, by norm_num⟩) (repP ⟨41, by norm_num⟩) := by
  exact CFSG.LeanEval.Ore.HNW.hnc_20a_20d'

/-- **open**: `20a` and `20e` are not conjugate. -/
theorem hnc_20a_20e : ¬ IsConj (repP ⟨38, by norm_num⟩) (repP ⟨42, by norm_num⟩) := by
  exact CFSG.LeanEval.Ore.HNW.hnc_20a_20e'

/-- **open**: `20b` and `20d` are not conjugate. -/
theorem hnc_20b_20d : ¬ IsConj (repP ⟨39, by norm_num⟩) (repP ⟨41, by norm_num⟩) := by
  exact CFSG.LeanEval.Ore.HNW.hnc_20b_20d'

/-- **open**: `20b` and `20e` are not conjugate. -/
theorem hnc_20b_20e : ¬ IsConj (repP ⟨39, by norm_num⟩) (repP ⟨42, by norm_num⟩) := by
  exact CFSG.LeanEval.Ore.HNW.hnc_20b_20e'

/-- **open**: `20d` and `20e` are not conjugate. -/
theorem hnc_20d_20e : ¬ IsConj (repP ⟨41, by norm_num⟩) (repP ⟨42, by norm_num⟩) := by
  exact CFSG.LeanEval.Ore.HNW.hnc_20d_20e'

/-- **open**: `25a` and `25b` are not conjugate. -/
theorem hnc_25a_25b : ¬ IsConj (repP ⟨45, by norm_num⟩) (repP ⟨46, by norm_num⟩) := by
  exact CFSG.LeanEval.Ore.HNW.hnc_25a_25b'

/-- **open**: `30b` and `30c` are not conjugate. -/
theorem hnc_30b_30c : ¬ IsConj (repP ⟨48, by norm_num⟩) (repP ⟨49, by norm_num⟩) := by
  exact CFSG.LeanEval.Ore.HNW.hnc_30b_30c'

/-- **open**: `40a` and `40b` are not conjugate. -/
theorem hnc_40a_40b : ¬ IsConj (repP ⟨52, by norm_num⟩) (repP ⟨53, by norm_num⟩) := by
  exact CFSG.LeanEval.Ore.HNC2A.c2a_hnc h2a_HN

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hnc_all : ∀ i j, i ≠ j → ordTab i = ordTab j → fixTab i = fixTab j →
    solvedPair i j = false → ¬ IsConj (repP i) (repP j) := by
  have key : ∀ i j : Fin 54, i < j → ordTab i = ordTab j → fixTab i = fixTab j → solvedPair i j = false →
      (i = ⟨9, by norm_num⟩ ∧ j = ⟨10, by norm_num⟩) ∨ (i = ⟨9, by norm_num⟩ ∧ j = ⟨11, by norm_num⟩) ∨ (i = ⟨10, by norm_num⟩ ∧ j = ⟨11, by norm_num⟩) ∨ (i = ⟨20, by norm_num⟩ ∧ j = ⟨22, by norm_num⟩) ∨ (i = ⟨20, by norm_num⟩ ∧ j = ⟨23, by norm_num⟩) ∨ (i = ⟨20, by norm_num⟩ ∧ j = ⟨24, by norm_num⟩) ∨ (i = ⟨20, by norm_num⟩ ∧ j = ⟨26, by norm_num⟩) ∨ (i = ⟨20, by norm_num⟩ ∧ j = ⟨27, by norm_num⟩) ∨ (i = ⟨22, by norm_num⟩ ∧ j = ⟨23, by norm_num⟩) ∨ (i = ⟨22, by norm_num⟩ ∧ j = ⟨24, by norm_num⟩) ∨ (i = ⟨22, by norm_num⟩ ∧ j = ⟨26, by norm_num⟩) ∨ (i = ⟨22, by norm_num⟩ ∧ j = ⟨27, by norm_num⟩) ∨ (i = ⟨23, by norm_num⟩ ∧ j = ⟨24, by norm_num⟩) ∨ (i = ⟨23, by norm_num⟩ ∧ j = ⟨26, by norm_num⟩) ∨ (i = ⟨23, by norm_num⟩ ∧ j = ⟨27, by norm_num⟩) ∨ (i = ⟨24, by norm_num⟩ ∧ j = ⟨26, by norm_num⟩) ∨ (i = ⟨24, by norm_num⟩ ∧ j = ⟨27, by norm_num⟩) ∨ (i = ⟨26, by norm_num⟩ ∧ j = ⟨27, by norm_num⟩) ∨ (i = ⟨34, by norm_num⟩ ∧ j = ⟨35, by norm_num⟩) ∨ (i = ⟨38, by norm_num⟩ ∧ j = ⟨39, by norm_num⟩) ∨ (i = ⟨38, by norm_num⟩ ∧ j = ⟨41, by norm_num⟩) ∨ (i = ⟨38, by norm_num⟩ ∧ j = ⟨42, by norm_num⟩) ∨ (i = ⟨39, by norm_num⟩ ∧ j = ⟨41, by norm_num⟩) ∨ (i = ⟨39, by norm_num⟩ ∧ j = ⟨42, by norm_num⟩) ∨ (i = ⟨41, by norm_num⟩ ∧ j = ⟨42, by norm_num⟩) ∨ (i = ⟨45, by norm_num⟩ ∧ j = ⟨46, by norm_num⟩) ∨ (i = ⟨48, by norm_num⟩ ∧ j = ⟨49, by norm_num⟩) ∨ (i = ⟨52, by norm_num⟩ ∧ j = ⟨53, by norm_num⟩) := by decide +kernel
  intro i j hij ho hf hs
  rcases lt_or_gt_of_ne hij with h | h
  · rcases key i j h ho hf hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnc_5b_5c
    · exact hnc_5b_5d
    · exact hnc_5c_5d
    · exact hnc_10a_10c
    · exact hnc_10a_10d
    · exact hnc_10a_10e
    · exact hnc_10a_10g
    · exact hnc_10a_10h
    · exact hnc_10c_10d
    · exact hnc_10c_10e
    · exact hnc_10c_10g
    · exact hnc_10c_10h
    · exact hnc_10d_10e
    · exact hnc_10d_10g
    · exact hnc_10d_10h
    · exact hnc_10e_10g
    · exact hnc_10e_10h
    · exact hnc_10g_10h
    · exact hnc_15b_15c
    · exact hnc_20a_20b
    · exact hnc_20a_20d
    · exact hnc_20a_20e
    · exact hnc_20b_20d
    · exact hnc_20b_20e
    · exact hnc_20d_20e
    · exact hnc_25a_25b
    · exact hnc_30b_30c
    · exact hnc_40a_40b
  · have hs' : solvedPair j i = false := by
      have : ∀ i j : Fin 54, solvedPair i j = solvedPair j i := by decide +kernel
      rw [← this]; exact hs
    intro hc
    rcases key j i h ho.symm hf.symm hs' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnc_5b_5c hc.symm
    · exact hnc_5b_5d hc.symm
    · exact hnc_5c_5d hc.symm
    · exact hnc_10a_10c hc.symm
    · exact hnc_10a_10d hc.symm
    · exact hnc_10a_10e hc.symm
    · exact hnc_10a_10g hc.symm
    · exact hnc_10a_10h hc.symm
    · exact hnc_10c_10d hc.symm
    · exact hnc_10c_10e hc.symm
    · exact hnc_10c_10g hc.symm
    · exact hnc_10c_10h hc.symm
    · exact hnc_10d_10e hc.symm
    · exact hnc_10d_10g hc.symm
    · exact hnc_10d_10h hc.symm
    · exact hnc_10e_10g hc.symm
    · exact hnc_10e_10h hc.symm
    · exact hnc_10g_10h hc.symm
    · exact hnc_15b_15c hc.symm
    · exact hnc_20a_20b hc.symm
    · exact hnc_20a_20d hc.symm
    · exact hnc_20a_20e hc.symm
    · exact hnc_20b_20d hc.symm
    · exact hnc_20b_20e hc.symm
    · exact hnc_20d_20e hc.symm
    · exact hnc_25a_25b hc.symm
    · exact hnc_30b_30c hc.symm
    · exact hnc_40a_40b hc.symm

theorem hn_inputs : HNInputs := ⟨hcent0_all, hcomm0_all, hnc_all⟩

end CFSG.LeanEval.Ore.HND
