module

public import LeanEval.FiveTransitive.G2RadRoots0

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps

/-- The four roots `(1, i)` of the radical of the highest-root parabolic, other than `ρ = (2,3)`
(coordinates in the simple roots of `Tag.G2`, first long, second short). -/
@[expose] def g2Rad (i : Fin 4) : Fin Tag.G2.rank → ℤ := G2Aux.g2Rad i

/-- The highest root. -/
@[expose] def g2Rho : Fin Tag.G2.rank → ℤ := G2Aux.g2Rho

/-- The involution `β ↦ ρ - β` on the four roots. -/
@[expose] def g2Par (i : Fin 4) : Fin 4 := G2Aux.g2Par i

theorem g2Par_involutive (i : Fin 4) : g2Par (g2Par i) = i := G2Aux.g2Par_involutive i
theorem g2Par_ne (i : Fin 4) : g2Par i ≠ i := G2Aux.g2Par_ne i
theorem isRoot_g2Rad (i : Fin 4) : IsRoot .G2 (g2Rad i) := G2Aux.isRoot_g2Rad i
theorem isRoot_g2Rho : IsRoot .G2 g2Rho := G2Aux.isRoot_g2Rho
theorem g2Rad_add_par (i : Fin 4) : g2Rad i + g2Rad (g2Par i) = g2Rho := G2Aux.g2Rad_add_par i
theorem g2Rad_injective : Function.Injective g2Rad := G2Aux.g2Rad_injective
theorem g2Rad_ne_neg (i j : Fin 4) : g2Rad i ≠ -g2Rad j := G2Aux.g2Rad_ne_neg i j
theorem g2Rad_ne_rho (i : Fin 4) : g2Rad i ≠ g2Rho := G2Aux.g2Rad_ne_rho i
theorem g2Rad_ne_neg_rho (i : Fin 4) : g2Rad i ≠ -g2Rho := G2Aux.g2Rad_ne_neg_rho i
theorem g2Rho_ne_neg_rad (i : Fin 4) : g2Rho ≠ -g2Rad i := G2Aux.g2Rho_ne_neg_rad i

theorem mem_commPairs_G2 {α β : Fin Tag.G2.rank → ℤ} (hα : IsRoot .G2 α) (hβ : IsRoot .G2 β)
    (hne : α ≠ β) (hne' : α ≠ -β) (p : ℕ × ℕ) :
    p ∈ commPairs .G2 α β ↔ 0 < p.1 ∧ 0 < p.2 ∧ IsRoot .G2 (p.1 • α + p.2 • β) :=
  (root_commutator_formula.{0} .G2 hα hβ hne hne').2.1 p

theorem g2_comb_root {i j : Fin 4} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : IsRoot .G2 (a • g2Rad i + b • g2Rad j)) : a = 1 ∧ b = 1 ∧ j = g2Par i :=
  G2Aux.g2_comb_root ha hb h

theorem g2_comb_rho {i : Fin 4} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : IsRoot .G2 (a • g2Rad i + b • g2Rho)) : False := G2Aux.g2_comb_rho ha hb h

theorem g2_comb_rho' {i : Fin 4} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : IsRoot .G2 (a • g2Rho + b • g2Rad i)) : False := G2Aux.g2_comb_rho' ha hb h

theorem g2_comb_rho_rho {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : IsRoot .G2 (a • g2Rho + b • g2Rho)) : False := G2Aux.g2_comb_rho_rho ha hb h

theorem commPairs_g2_partner (i : Fin 4) :
    commPairs .G2 (g2Rad i) (g2Rad (g2Par i)) = [(1, 1)] := G2Aux.commPairs_g2_partner i

theorem commPairs_g2_nonpartner {i j : Fin 4} (hij : i ≠ j) (hj : j ≠ g2Par i) :
    commPairs .G2 (g2Rad i) (g2Rad j) = [] := G2Aux.commPairs_g2_nonpartner hij hj

theorem commPairs_g2_rho (i : Fin 4) : commPairs .G2 (g2Rad i) g2Rho = [] :=
  G2Aux.commPairs_g2_rho i

end CFSG.Applications.LeanEval.FiveTransitive
