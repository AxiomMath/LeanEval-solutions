module

public import LeanEval.Ore.Sporadic.J4C.Facts
public import LeanEval.Ore.Sporadic.J4C.Cls3T
public import LeanEval.Ore.Sporadic.J4C.DAll

/-!
# J4-3A: every element of `C(cE)` is a commutator in `J4`, given the two special classes
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.J4C

open CFSG.Sporadic.J4

theorem cent_cases : ∀ k < 64, CENL.getD (k + 1) 0 = 1 ∨
    (centChk (k + 1) 0 0 1980 = true ∧ centChk (k + 1) 1 0 336 = true ∧
      centChk (k + 1) 2 0 4 = true) := by
  intro k hk
  have h := centFull_all k hk
  simp only [centFull, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at h
  rcases h with h | ⟨⟨h0, h1⟩, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨h0, h1, h2⟩

theorem pm_ok : ∀ e ∈ PMETH, pairOK e = true := List.all_eq_true.1 pm_all

theorem dfs_ok : ∀ e ∈ PMETH, e.2.2.1 = 3 → pairChk e.1 e.2.1 = true := by
  intro e he h3
  have hmem : e ∈ PMETH.filter (fun e => e.2.2.1 == 3) := List.mem_filter.2 ⟨he, by simpa using h3⟩
  rw [DFSP_spec] at hmem
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hmem
  exact List.all_eq_true.1 dfsp_all p hp

theorem cls_ok : ∀ k < 64, clsChk (k + 1) = true := fun k hk =>
  List.all_eq_true.1 cls_all k (List.mem_range.2 hk)

theorem cen_ok : ∀ k < 64, cenOK (k + 1) = true := fun k hk =>
  List.all_eq_true.1 cen_all k (List.mem_range.2 hk)

/-- **Every element of `C(cE)` is a commutator in `J4`**, given the `J`-side facts for the two non-commutator
classes (`t·z0` and its inverse). -/
theorem c_cE_cover_special
    (hsp4 : ∃ γ : Gam, rho γ = tauC 4 ∧ (γ : J) ∈ commutatorSet J)
    (hsp5 : ∃ γ : Gam, rho γ = tauC 5 ∧ (γ : J) ∈ commutatorSet J) :
    ∀ g ∈ Subgroup.centralizer ({CFSG.Quasithin.J4M2.cE} : Set J), g ∈ commutatorSet J :=
  c_cE_cover_of cls_ok cen_ok cent_cases pm_ok cov_ok dfs_ok sum_ok hsp4 hsp5

end CFSG.LeanEval.Ore.J4C
