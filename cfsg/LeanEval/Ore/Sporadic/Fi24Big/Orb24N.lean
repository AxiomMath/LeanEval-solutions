module

public import LeanEval.Ore.Sporadic.Fi24Big.Orb24
public import LeanEval.Ore.Sporadic.CertKitBig.OrbN

/-!
# Fi24' × CertKitBig: two-level orbit bound (`OrbN`) for the plain configuration

`fi24_cent_of_dataC_orbN`: `|C_J(g)| ≤ |A 0| · |A 1|` when the levels `≥ 2` are trivial (`|Cset 2| ≤ 1`),
the survivors (candidates passing `condK`) are covered by `A ∪ R ∪ forest`, and the representatives
`R i` are not live.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi24S

open Equiv CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.Fi24 CFSG.Sporadic.Th Fi24Tables

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 100000

theorem cent_orbN_core {c : Cfg 306936 6 (List PA)} {cs : List PA}
    (hτG : (pathR fi24_checks).perm cs ∈ GpR fi24T.π)
    (S : Setup (GpR fi24T.π) ((pathR fi24_checks).perm cs) ((pathR fi24_checks).perm cs) c)
    (hTs : ∀ i, ∀ t ∈ c.Ts i c.E.idC, ∃ k < (pathR fi24_checks).cnt i, t = [(false, i, k)])
    (hdg : ∀ i k, c.E.dg [(false, i, k)] i = (pathR fi24_checks).tev i k i)
    (hC2 : (Cset (GpR fi24T.π) ((pathR fi24_checks).perm cs) 2).card ≤ 1)
    (A : ℕ → List ℕ) (Dead : ℕ → ℕ → Prop)
    (hdead : ∀ i < 2, ∀ q, Dead i q → ¬ Live (GpR fi24T.π) ((pathR fi24_checks).perm cs) i q)
    (hA : ∀ i < 2, ∀ k < (pathR fi24_checks).cnt i,
      c.condK i c.E.idC [(false, i, k)] = true →
      (pathR fi24_checks).tev i k i ∈ A i ∨ Dead i ((pathR fi24_checks).tev i k i)) :
    Nat.card (Subgroup.centralizer ({(⟨(pathR fi24_checks).perm cs, hτG⟩ : GpR fi24T.π)} :
      Set (GpR fi24T.π))) ≤ (A 0).length * (A 1).length := by
  refine cent_card_le_orbN hτG S (by norm_num) hC2 A Dead hdead ?_
  intro i hi t ht hc
  obtain ⟨k, hk, rfl⟩ := hTs i t ht
  rw [hdg]
  exact hA i hi k hk hc

/-- **Two-level orbit-reduced centraliser bound**, plain configuration. -/
theorem fi24_cent_of_dataC_orbN (g : J) {cs : List PA} (hv : (pathR fi24_checks).Valid cs)
    (hbase : ∀ j < 6, (pathR fi24_checks).ev cs j =
      app fi24T.π (idx 306936 g (app fi24T.π⁻¹ j)))
    (ord FXs : ℕ) (frc : ℕ → Option (ℕ × ℕ))
    (hfrc : ∀ i < 6, ∀ e j, frc i = some (e, j) → j < i ∧
      (fun z => (pathR fi24_checks).ev cs z)^[e] j = i)
    (hC2 : (Cset (GpR fi24T.π) ((pathR fi24_checks).perm cs) 2).card ≤ 1)
    (A : ℕ → List ℕ) (Dead : ℕ → ℕ → Prop)
    (hdead : ∀ i < 2, ∀ q, Dead i q → ¬ Live (GpR fi24T.π) ((pathR fi24_checks).perm cs) i q)
    (hA : ∀ i < 2, ∀ k < (pathR fi24_checks).cnt i,
      (cfgC ord FXs [] frc cs).condK i (cfgC ord FXs [] frc cs).E.idC [(false, i, k)] = true →
      (pathR fi24_checks).tev i k i ∈ A i ∨ Dead i ((pathR fi24_checks).tev i k i)) :
    Nat.card (Subgroup.centralizer ({g} : Set J)) ≤ (A 0).length * (A 1).length := by
  classical
  have hτG : (pathR fi24_checks).perm cs ∈ GpR fi24T.π := (pathR fi24_checks).perm_mem cs hv
  have S := setupF fi24_checks ord FXs [] frc hv hv (fwd_frc fi24_checks g hv frc hbase hfrc)
    (by intro fp hfp; simp at hfp)
  exact le_trans (cent_J_le g hv hbase hτG)
    (cent_orbN_core (c := cfgC ord FXs [] frc cs) hτG S
      (fun i t ht => forcedTs_shape24 cs frc ht) hdg_pathEnc hC2 A Dead hdead hA)

end CFSG.LeanEval.Ore.Fi24S
