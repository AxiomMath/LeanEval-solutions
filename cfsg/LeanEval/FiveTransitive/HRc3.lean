module

public import LeanEval.FiveTransitive.HRc2

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

attribute [local instance] commutatorElement

namespace HRc

variable {K F I : Type} [Group K] [Field F] [DecidableEq I] (D : HRc K F I)

theorem f_X_eq (j : I) (a : F) :
    D.f (D.X j a) = Pi.single (D.par j) (D.ε j * a) := by
  funext m
  rw [D.f_X, Pi.single_apply]

/-- Coordinate vectors supported on the non-central indices. -/
@[expose] def Wz : AddSubgroup (I → F) where
  carrier := {v | ∀ k, D.ε k = 0 → v k = 0}
  zero_mem' := fun k _ => rfl
  add_mem' := fun {a b} ha hb k hk => by simp [ha k hk, hb k hk]
  neg_mem' := fun {a} ha k hk => by simp [ha k hk]

theorem mem_Wz {v : I → F} : v ∈ D.Wz ↔ ∀ k, D.ε k = 0 → v k = 0 := Iff.rfl

/-- the coordinate homomorphism `E → F^I`. -/
@[expose] noncomputable def phi : D.E →* Multiplicative (I → F) :=
  MonoidHom.mk' (fun e => Multiplicative.ofAdd (D.f e.1)) (by
    intro a b
    show Multiplicative.ofAdd (D.f (a.1 * b.1)) = Multiplicative.ofAdd (D.f a.1 + D.f b.1)
    rw [show D.f (a.1 * b.1) = D.f a.1 + D.f b.1 from funext (D.f_mul a.2 b.2)])

theorem phi_apply (e : D.E) : D.phi e = Multiplicative.ofAdd (D.f e.1) := rfl

variable [Fintype I]

theorem f_mem_Wz {e : K} (he : e ∈ D.E) : D.f e ∈ D.Wz := fun k hk => D.f_central hk he

theorem ε_par_ne {i : I} (h : D.ε i ≠ 0) : D.ε (D.par i) ≠ 0 := by
  rw [D.ε_par]; exact neg_ne_zero.2 h

theorem par_ne_of_ne {i : I} (h : D.ε i ≠ 0) : D.par i ≠ i := fun h' => by
  have h1 := D.hcomm i i 1 1
  change ⁅D.X i 1, D.X i 1⁆ = _ at h1
  rw [if_pos h'.symm] at h1
  have h2 : ⁅D.X i 1, D.X i 1⁆ = 1 := by simp
  rw [h2] at h1
  have := D.hz (h1.symm.trans (map_one D.z).symm)
  have h3 : D.ε i * 1 * 1 = 0 := Multiplicative.ofAdd.injective this
  exact h (by simpa using h3)

variable [Fintype F] [Finite K]

theorem single_mem_range (i : I) (c : F) (hc : c ≠ 0 → D.ε i ≠ 0) :
    Multiplicative.ofAdd (Pi.single i c : I → F) ∈ D.phi.range := by
  by_cases hci : c = 0
  · subst hci; simp only [Pi.single_zero]; exact D.phi.range.one_mem
  have hi := hc hci
  refine ⟨⟨D.X (D.par i) (c / D.ε (D.par i)), D.X_mem_E _ _⟩, ?_⟩
  rw [phi_apply, f_X_eq, D.hpar]
  have := D.ε_par_ne hi
  congr 2
  field_simp

theorem phi_range_eq : D.phi.range = AddSubgroup.toSubgroup D.Wz := by
  ext g
  constructor
  · rintro ⟨e, rfl⟩
    exact D.f_mem_Wz e.2
  · intro hg
    have hv : Multiplicative.toAdd g ∈ D.Wz := hg
    have key : g = Multiplicative.ofAdd (Multiplicative.toAdd g) := rfl
    rw [key, ← Finset.univ_sum_single (Multiplicative.toAdd g), ofAdd_sum]
    refine Subgroup.prod_mem _ (fun i _ => D.single_mem_range i _ ?_)
    intro hne hε0
    exact hne (hv i hε0)

end HRc

end CFSG.Applications.LeanEval.FiveTransitive
