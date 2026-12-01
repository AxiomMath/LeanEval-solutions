module

public import CFSG.LieType.Chevalley.RootCommutator

public section

namespace CFSG.Applications.LeanEval.FiveTransitive.G2Aux

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps

/-- `G2` roots in the coordinates of `Tag.G2` (first simple root long, second short). -/
theorem isRoot_G2_iff {v : Fin 2 → ℤ} : IsRoot .G2 v ↔
    (v 0 = 1 ∧ v 1 = 0) ∨ (v 0 = 0 ∧ v 1 = 1) ∨ (v 0 = 1 ∧ v 1 = 1) ∨ (v 0 = 1 ∧ v 1 = 2) ∨
    (v 0 = 1 ∧ v 1 = 3) ∨ (v 0 = 2 ∧ v 1 = 3) ∨
    (v 0 = -1 ∧ v 1 = 0) ∨ (v 0 = 0 ∧ v 1 = -1) ∨ (v 0 = -1 ∧ v 1 = -1) ∨
    (v 0 = -1 ∧ v 1 = -2) ∨ (v 0 = -1 ∧ v 1 = -3) ∨ (v 0 = -2 ∧ v 1 = -3) := by
  refine Iff.trans (RootCertificate.isRoot_iff (C := Tag.rootCertificate .G2) (Tag.rootCertificate_check .G2) (v := v)) ?_
  constructor
  · rintro ⟨k, hk, rfl⟩
    have hk' : k < 12 := hk
    interval_cases k <;> decide
  · intro h
    have hv : ∀ a b : ℤ, v 0 = a → v 1 = b → v = ![a, b] := by
      intro a b h0 h1
      funext j; fin_cases j <;> simp [h0, h1]
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ |
      ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [hv _ _ h0 h1]
    · exact ⟨0, by decide, by funext j; fin_cases j <;> rfl⟩
    · exact ⟨1, by decide, by funext j; fin_cases j <;> rfl⟩
    · exact ⟨4, by decide, by funext j; fin_cases j <;> rfl⟩
    · exact ⟨8, by decide, by funext j; fin_cases j <;> rfl⟩
    · exact ⟨3, by decide, by funext j; fin_cases j <;> rfl⟩
    · exact ⟨7, by decide, by funext j; fin_cases j <;> rfl⟩
    · exact ⟨2, by decide, by funext j; fin_cases j <;> rfl⟩
    · exact ⟨5, by decide, by funext j; fin_cases j <;> rfl⟩
    · exact ⟨9, by decide, by funext j; fin_cases j <;> rfl⟩
    · exact ⟨11, by decide, by funext j; fin_cases j <;> rfl⟩
    · exact ⟨6, by decide, by funext j; fin_cases j <;> rfl⟩
    · exact ⟨10, by decide, by funext j; fin_cases j <;> rfl⟩

theorem G2_root_first_le {v : Fin 2 → ℤ} (h : IsRoot .G2 v) : v 0 ≤ 2 ∧ (v 0 = 2 → v 1 = 3) := by
  have := isRoot_G2_iff.1 h
  omega

/-- The four roots `(1, i)` of the radical of the highest-root parabolic, other than `ρ = (2,3)`. -/
@[expose] def g2Rad (i : Fin 4) : Fin 2 → ℤ := ![1, ((i : ℕ) : ℤ)]

/-- The highest root. -/
@[expose] def g2Rho : Fin 2 → ℤ := ![2, 3]

/-- The involution `β ↦ ρ - β` on the four roots. -/
@[expose] def g2Par (i : Fin 4) : Fin 4 := Fin.rev i

theorem g2Par_involutive (i : Fin 4) : g2Par (g2Par i) = i := Fin.rev_rev i

theorem g2Par_ne (i : Fin 4) : g2Par i ≠ i := by
  fin_cases i <;> decide

theorem isRoot_g2Rad (i : Fin 4) : IsRoot .G2 (g2Rad i) := by
  rw [isRoot_G2_iff]
  fin_cases i <;> simp [g2Rad]

theorem isRoot_g2Rho : IsRoot .G2 g2Rho := by
  rw [isRoot_G2_iff]; simp [g2Rho]

theorem g2Rad_add_par (i : Fin 4) : g2Rad i + g2Rad (g2Par i) = g2Rho := by
  funext j
  fin_cases i <;> fin_cases j <;> simp [g2Rad, g2Par, g2Rho]

theorem g2Rad_injective : Function.Injective g2Rad := by
  intro i j h
  have := congrFun h 1
  simp [g2Rad] at this
  exact Fin.ext this

theorem g2Rad_ne_neg (i j : Fin 4) : g2Rad i ≠ -g2Rad j := by
  intro h
  have := congrFun h 0
  simp [g2Rad] at this

theorem g2Rad_ne_rho (i : Fin 4) : g2Rad i ≠ g2Rho := by
  intro h
  have := congrFun h 0
  simp [g2Rad, g2Rho] at this

theorem g2Rad_ne_neg_rho (i : Fin 4) : g2Rad i ≠ -g2Rho := by
  intro h
  have := congrFun h 0
  simp [g2Rad, g2Rho] at this

theorem g2Rho_ne_neg_rad (i : Fin 4) : g2Rho ≠ -g2Rad i := by
  intro h
  have := congrFun h 0
  simp [g2Rad, g2Rho] at this

theorem mem_commPairs_G2 {α β : Fin 2 → ℤ} (hα : IsRoot .G2 α) (hβ : IsRoot .G2 β) (hne : α ≠ β)
    (hne' : α ≠ -β) (p : ℕ × ℕ) :
    p ∈ commPairs .G2 α β ↔ 0 < p.1 ∧ 0 < p.2 ∧ IsRoot .G2 (p.1 • α + p.2 • β) :=
  (root_commutator_formula.{0} .G2 hα hβ hne hne').2.1 p

theorem g2_comb_root {i j : Fin 4} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : IsRoot .G2 (a • g2Rad i + b • g2Rad j)) : a = 1 ∧ b = 1 ∧ j = g2Par i := by
  have h1 := G2_root_first_le h
  simp only [Pi.add_apply, Pi.smul_apply, g2Rad, smul_eq_mul, nsmul_eq_mul] at h1
  simp at h1
  have hab : a = 1 ∧ b = 1 := by omega
  obtain ⟨rfl, rfl⟩ := hab
  refine ⟨rfl, rfl, ?_⟩
  have h2 := h1.2 (by simp)
  simp [g2Rad] at h2
  fin_cases i <;> fin_cases j <;> simp [g2Par] at h2 ⊢ <;> omega

theorem g2_comb_rho {i : Fin 4} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : IsRoot .G2 (a • g2Rad i + b • g2Rho)) : False := by
  have h1 := G2_root_first_le h
  simp only [Pi.add_apply, Pi.smul_apply, g2Rad, g2Rho, smul_eq_mul, nsmul_eq_mul] at h1
  simp at h1
  omega

theorem g2_comb_rho' {i : Fin 4} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : IsRoot .G2 (a • g2Rho + b • g2Rad i)) : False := by
  have h1 := G2_root_first_le h
  simp only [Pi.add_apply, Pi.smul_apply, g2Rad, g2Rho, smul_eq_mul, nsmul_eq_mul] at h1
  simp at h1
  omega

theorem g2_comb_rho_rho {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : IsRoot .G2 (a • g2Rho + b • g2Rho)) : False := by
  have e : a • g2Rho + b • g2Rho = ![(2 * a + 2 * b : ℤ), 3 * a + 3 * b] := by
    funext j
    fin_cases j
    · show (a • (2:ℤ) + b • (2:ℤ)) = 2 * a + 2 * b
      simp; ring
    · show (a • (3:ℤ) + b • (3:ℤ)) = 3 * a + 3 * b
      simp; ring
  rw [e] at h
  have h1 := G2_root_first_le h
  simp at h1
  omega

theorem commPairs_g2_partner (i : Fin 4) :
    commPairs .G2 (g2Rad i) (g2Rad (g2Par i)) = [(1, 1)] := by
  have hne : g2Rad i ≠ g2Rad (g2Par i) := fun h => g2Par_ne i (g2Rad_injective h).symm
  have hmem := mem_commPairs_G2 (isRoot_g2Rad i) (isRoot_g2Rad _) hne (g2Rad_ne_neg _ _)
  refine list_eq_singleton_of_forall_eq (a := (1, 1)) (fun p hp => ?_)
    (commPairs_nodup _ _) ((hmem _).2 ⟨by norm_num, by norm_num, ?_⟩)
  · obtain ⟨h1, h2, h3⟩ := (hmem p).1 hp
    obtain ⟨h4, h5, -⟩ := g2_comb_root h1 h2 h3
    exact Prod.ext h4 h5
  · simpa [g2Rad_add_par] using isRoot_g2Rho

theorem commPairs_g2_nonpartner {i j : Fin 4} (hij : i ≠ j) (hj : j ≠ g2Par i) :
    commPairs .G2 (g2Rad i) (g2Rad j) = [] := by
  have hmem := mem_commPairs_G2 (isRoot_g2Rad i) (isRoot_g2Rad j)
    (fun h => hij (g2Rad_injective h)) (g2Rad_ne_neg _ _)
  refine List.eq_nil_iff_forall_not_mem.2 fun p hp => ?_
  obtain ⟨h1, h2, h3⟩ := (hmem p).1 hp
  obtain ⟨-, -, h4⟩ := g2_comb_root h1 h2 h3
  exact hj h4

theorem commPairs_g2_rho (i : Fin 4) : commPairs .G2 (g2Rad i) g2Rho = [] := by
  have hmem := mem_commPairs_G2 (isRoot_g2Rad i) isRoot_g2Rho (g2Rad_ne_rho i)
    (g2Rad_ne_neg_rho i)
  refine List.eq_nil_iff_forall_not_mem.2 fun p hp => ?_
  obtain ⟨h1, h2, h3⟩ := (hmem p).1 hp
  exact g2_comb_rho h1 h2 h3

end CFSG.Applications.LeanEval.FiveTransitive.G2Aux
