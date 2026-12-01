module

public import LeanEval.FiveTransitive.F4RadRoots0

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps

/-- The four roots `…` of the radical of the highest-root parabolic, other than `ρ = (2,3)`
(coordinates in the simple roots of `Tag.F4`, first long, second short). -/
@[expose] def f4Rad (i : Fin 14) : Fin Tag.F4.rank → ℤ := F4Aux.f4Rad i

/-- The highest root. -/
@[expose] def f4Rho : Fin Tag.F4.rank → ℤ := F4Aux.f4Rho

/-- The involution `β ↦ ρ - β` on the four roots. -/
@[expose] def f4Par (i : Fin 14) : Fin 14 := F4Aux.f4Par i

theorem f4Par_involutive (i : Fin 14) : f4Par (f4Par i) = i := F4Aux.f4Par_involutive i
theorem f4Par_ne (i : Fin 14) : f4Par i ≠ i := F4Aux.f4Par_ne i
theorem isRoot_f4Rad (i : Fin 14) : IsRoot .F4 (f4Rad i) := F4Aux.isRoot_f4Rad i
theorem isRoot_f4Rho : IsRoot .F4 f4Rho := F4Aux.isRoot_f4Rho
theorem f4Rad_add_par (i : Fin 14) : f4Rad i + f4Rad (f4Par i) = f4Rho := F4Aux.f4Rad_add_par i
theorem f4Rad_injective : Function.Injective f4Rad := F4Aux.f4Rad_injective
theorem f4Rad_ne_neg (i j : Fin 14) : f4Rad i ≠ -f4Rad j := F4Aux.f4Rad_ne_neg i j
theorem f4Rad_ne_rho (i : Fin 14) : f4Rad i ≠ f4Rho := F4Aux.f4Rad_ne_rho i
theorem f4Rad_ne_neg_rho (i : Fin 14) : f4Rad i ≠ -f4Rho := F4Aux.f4Rad_ne_neg_rho i
theorem f4Rho_ne_neg_rad (i : Fin 14) : f4Rho ≠ -f4Rad i := F4Aux.f4Rho_ne_neg_rad i

theorem mem_commPairs_F4 {α β : Fin Tag.F4.rank → ℤ} (hα : IsRoot .F4 α) (hβ : IsRoot .F4 β)
    (hne : α ≠ β) (hne' : α ≠ -β) (p : ℕ × ℕ) :
    p ∈ commPairs .F4 α β ↔ 0 < p.1 ∧ 0 < p.2 ∧ IsRoot .F4 (p.1 • α + p.2 • β) :=
  (root_commutator_formula.{0} .F4 hα hβ hne hne').2.1 p

theorem f4_comb_root {i j : Fin 14} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : IsRoot .F4 (a • f4Rad i + b • f4Rad j)) : a = 1 ∧ b = 1 ∧ j = f4Par i :=
  F4Aux.f4_comb_root ha hb h

theorem f4_comb_rho {i : Fin 14} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : IsRoot .F4 (a • f4Rad i + b • f4Rho)) : False := F4Aux.f4_comb_rho ha hb h

theorem f4_comb_rho' {i : Fin 14} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : IsRoot .F4 (a • f4Rho + b • f4Rad i)) : False := F4Aux.f4_comb_rho' ha hb h

theorem f4_comb_rho_rho {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : IsRoot .F4 (a • f4Rho + b • f4Rho)) : False := F4Aux.f4_comb_rho_rho ha hb h

theorem commPairs_f4_partner (i : Fin 14) :
    commPairs .F4 (f4Rad i) (f4Rad (f4Par i)) = [(1, 1)] := F4Aux.commPairs_f4_partner i

theorem commPairs_f4_nonpartner {i j : Fin 14} (hij : i ≠ j) (hj : j ≠ f4Par i) :
    commPairs .F4 (f4Rad i) (f4Rad j) = [] := F4Aux.commPairs_f4_nonpartner hij hj

theorem commPairs_f4_rho (i : Fin 14) : commPairs .F4 (f4Rad i) f4Rho = [] :=
  F4Aux.commPairs_f4_rho i

end CFSG.Applications.LeanEval.FiveTransitive
