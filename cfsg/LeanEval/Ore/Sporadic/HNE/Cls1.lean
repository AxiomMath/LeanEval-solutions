module

public import LeanEval.Ore.Sporadic.HNE.LocalFinal
public import LeanEval.Ore.Sporadic.HNE.Orb2
public import LeanEval.Ore.Sporadic.CertKitBig.Assembly

set_option maxRecDepth 100000

/-!
# `C(2B)`: the CertKitBig search configuration on the 1920 points
-/

public section

namespace CFSG.LeanEval.Ore.HNE

open CFSG.LeanEval.Ore.Sporadic CFSG.LeanEval.Ore.CertKitBig

/-- the path data of the Schreier trees -/
@[expose] noncomputable def pd4 : PathData 1920 3 Gp4 := pathDataOfTrees (treeD LTab ParT LabT) treeFacts

/-- the search configuration for a pair of class representative codes -/
@[expose] noncomputable def cfg4 (ord : ℕ) (cg cg2 : List PA) : Cfg 1920 3 (List PA) where
  E := pathEnc pd4
  lab := lab4 LTab ParT LabT PosT R0T
  Ts := fun i _ => pathTs pd4 i
  ord := ord
  cg := cg
  cg2 := cg2
  FX := []
  FXs := 0

theorem cover4 : ∀ i < 3, ∀ x ∈ Gp4, (∀ j < i, app x j = j) →
    ∃ τ ∈ Gp4, ∃ t ∈ pathTs pd4 i, (pathEnc pd4).PR t τ ∧ (∀ j < i, app τ j = j) ∧
      app τ i = app x i :=
  pathTs_cover pd4 chain4.1

theorem setup4 (ord : ℕ) {cg cg2 : List PA} (hg : pd4.Valid cg) (hg2 : pd4.Valid cg2) :
    Setup Gp4 (pd4.perm cg) (pd4.perm cg2) (cfg4 ord cg cg2) where
  hmn := by norm_num
  FX_spec := fun fp hfp => absurd hfp (by simp [cfg4])
  cg_pr := ⟨hg, rfl⟩
  cg2_pr := ⟨hg2, rfl⟩
  lab_inv := lab4_inv_gp
  Ts_mem := fun i hi _ t ht => pathTs_mem pd4 hi ht
  cover := fun i hi x hx xc hxc y hy hyc hag => by
    obtain ⟨τ, hτ, t, ht, h1, h2, h3⟩ := cover4 i hi (x⁻¹ * y) (Gp4.mul_mem (Gp4.inv_mem hx) hy)
      (fun j hj => by rw [app_mul, hag j hj, app_inv_app])
    exact ⟨τ, hτ, t, ht, h1, h2, h3⟩
  base := chain4.2.1

/-- **Exact centraliser bound in `Gp`** from a successful search. -/
theorem cent_Gp_le (ord : ℕ) {cs : List PA} (hv : pd4.Valid cs) (A : ℕ → List ℕ)
    (hA : ∀ i < 3, ∀ t ∈ pathTs pd4 i, pd4.ev t i ∈ A i ∨
      (cfg4 ord cs cs).condK i [] t = false ∨ (cfg4 ord cs cs).sub (3 - 1 - i) (i + 1) t = 0) :
    Nat.card (Subgroup.centralizer ({(⟨pd4.perm cs, pd4.perm_mem cs hv⟩ : Gp4)} : Set Gp4)) ≤
      Nprod A 0 3 :=
  cent_card_le (pd4.perm_mem cs hv) (setup4 ord hv hv) A hA

end CFSG.LeanEval.Ore.HNE
