module

public import LeanEval.Ore.Sporadic.HNE.Cls3
public import LeanEval.Ore.Sporadic.MatCert2

set_option maxRecDepth 100000

/-!
# `C(2B)`: the class theorem with the search split into node ranges
-/

public section

namespace CFSG.LeanEval.Ore.HNE

open CFSG.LeanEval.Ore.Sporadic CFSG.LeanEval.Ore.CertKitBig CFSG.LeanEval.Ore.HNW CFSG.Sporadic.HNSchreier CFSG.Sporadic.LySchreier

/-- the search condition at the single-letter node `τ_{i,k}` -/
@[expose] def nodeOK (ord : ℕ) (cs : List PA) (A : ℕ → List ℕ) (i k : ℕ) : Prop :=
  pd4.ev [(false, i, k)] i ∈ A i ∨
    (cfg4 ord cs cs).condK i [] [(false, i, k)] = false ∨
      (cfg4 ord cs cs).sub (3 - 1 - i) (i + 1) [(false, i, k)] = 0

noncomputable instance (ord : ℕ) (cs : List PA) (A : ℕ → List ℕ) (i k : ℕ) : Decidable (nodeOK ord cs A i k) := by
  unfold nodeOK; infer_instance

/-- a range of nodes of one level -/
@[expose] noncomputable def nodeRange (ord : ℕ) (cs : List PA) (A : ℕ → List ℕ) (i lo n : ℕ) : Bool :=
  (List.range' lo n).all fun k => decide (nodeOK ord cs A i k)

theorem nodeRange_spec {ord : ℕ} {cs : List PA} {A : ℕ → List ℕ} {i lo n : ℕ}
    (h : nodeRange ord cs A i lo n = true) :
    ∀ k, lo ≤ k → k < lo + n → nodeOK ord cs A i k := by
  intro k h1 h2
  unfold nodeRange at h
  rw [List.all_eq_true] at h
  exact of_decide_eq_true (h k (List.mem_range'.2 ⟨k - lo, by omega, by omega⟩))

theorem hA_of_nodes {ord : ℕ} {cs : List PA} {A : ℕ → List ℕ}
    (h : ∀ i < 3, ∀ k < cntT i, nodeOK ord cs A i k) :
    ∀ i < 3, ∀ t ∈ pathTs pd4 i, pd4.ev t i ∈ A i ∨
      (cfg4 ord cs cs).condK i [] t = false ∨ (cfg4 ord cs cs).sub (3 - 1 - i) (i + 1) t = 0 := by
  intro i hi t ht
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ht
  exact h i hi k (List.mem_range.1 hk)

theorem cent_class' (w : List ℤ) (hw : ∀ l ∈ w, okLetter l) (k : ℕ)
    (hk : powE (PW Gh GhI w) k = PZ) {cs : List PA} (hv : pd4.Valid cs)
    (hb : ∀ j < 3, pd4.ev cs j = wordEv w j) (ord : ℕ) (A : ℕ → List ℕ)
    (hA : ∀ i < 3, ∀ k < cntT i, nodeOK ord cs A i k) :
    Nat.card (Subgroup.centralizer ({(evalWord hg4 w : JH)} : Set JH)) ≤ Nprod A 0 3 :=
  cent_class w hw k hk hv hb ord A (hA_of_nodes hA)

end CFSG.LeanEval.Ore.HNE
