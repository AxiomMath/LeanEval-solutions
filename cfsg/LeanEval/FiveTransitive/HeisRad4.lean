module

public import LeanEval.FiveTransitive.HeisRad3

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

attribute [local instance] commutatorElement

namespace HR

variable {K F I : Type} [Group K] [Field F] [DecidableEq I] (D : HR K F I)

theorem f_X_eq (j : I) (a : F) :
    D.f (D.X j a) = Pi.single (D.par j) (D.ε j * a) := by
  funext m
  rw [D.f_X, Pi.single_apply]

/-- the coordinate homomorphism `E → F^I`. -/
@[expose] noncomputable def phi : D.E →* Multiplicative (I → F) :=
  MonoidHom.mk' (fun e => Multiplicative.ofAdd (D.f e.1)) (by
    intro a b
    show Multiplicative.ofAdd (D.f (a.1 * b.1)) = Multiplicative.ofAdd (D.f a.1 + D.f b.1)
    rw [show D.f (a.1 * b.1) = D.f a.1 + D.f b.1 from funext (D.f_mul a.2 b.2)])

theorem phi_apply (e : D.E) : D.phi e = Multiplicative.ofAdd (D.f e.1) := rfl

variable [Fintype I] [Fintype F] [Finite K]

theorem phi_surj : Function.Surjective D.phi := by
  have hsingle : ∀ i c, Multiplicative.ofAdd (Pi.single i c : I → F) ∈ D.phi.range := by
    intro i c
    refine ⟨⟨D.X (D.par i) (c / D.ε (D.par i)), D.X_mem_E _ _⟩, ?_⟩
    rw [phi_apply, f_X_eq, D.hpar]
    have := D.hε (D.par i)
    simp only [Multiplicative.ofAdd.injective.eq_iff]
    congr 1
    field_simp
  intro v
  have key : ∀ w : I → F, Multiplicative.ofAdd w ∈ D.phi.range := by
    intro w
    rw [← Finset.univ_sum_single w, ofAdd_sum]
    exact Subgroup.prod_mem _ (fun i _ => hsingle i (w i))
  exact key (Multiplicative.toAdd v)

theorem card_ker (hcard : Nat.card D.E = Fintype.card F ^ (Fintype.card I + 1)) :
    Nat.card D.phi.ker = Fintype.card F := by
  have h := Subgroup.card_ker_mul_card_range D.phi
  have hr : Nat.card D.phi.range = Fintype.card F ^ Fintype.card I := by
    rw [MonoidHom.range_eq_top.2 D.phi_surj, Subgroup.card_top,
      Nat.card_congr (Multiplicative.toAdd : Multiplicative (I → F) ≃ (I → F)),
      Nat.card_eq_fintype_card, Fintype.card_fun]
  rw [hr, hcard, pow_succ] at h
  exact Nat.eq_of_mul_eq_mul_right (pow_pos Fintype.card_pos _) (h.trans (mul_comm _ _))

theorem Z_card : Nat.card D.Z = Fintype.card F := by
  change Nat.card D.z.range = _
  rw [← Nat.card_congr (MonoidHom.ofInjective D.hz).toEquiv,
    Nat.card_congr (Multiplicative.toAdd : Multiplicative F ≃ F), Nat.card_eq_fintype_card]

theorem map_ker (hcard : Nat.card D.E = Fintype.card F ^ (Fintype.card I + 1)) :
    D.phi.ker.map D.E.subtype = D.Z := by
  have hle : D.Z ≤ D.phi.ker.map D.E.subtype := by
    intro g hg
    obtain ⟨c, rfl⟩ := D.mem_Z_iff.1 hg
    refine ⟨⟨D.Zc c, D.Zc_mem_E c⟩, MonoidHom.mem_ker.2 ?_, rfl⟩
    rw [phi_apply]
    change Multiplicative.ofAdd (D.f (D.Zc c)) = 1
    rw [show D.f (D.Zc c) = 0 from funext (D.f_Zc c)]
    rfl
  have hcardle : Nat.card (D.phi.ker.map D.E.subtype) ≤ Nat.card D.Z := by
    rw [Subgroup.card_map_of_injective D.E.subtype_injective, D.card_ker hcard, D.Z_card]
  exact (Subgroup.eq_of_le_of_card_ge hle hcardle).symm

theorem f_eq_zero_iff (hcard : Nat.card D.E = Fintype.card F ^ (Fintype.card I + 1)) {e : K}
    (he : e ∈ D.E) : D.f e = 0 ↔ e ∈ D.Z := by
  constructor
  · intro h
    rw [← D.map_ker hcard]
    refine ⟨⟨e, he⟩, MonoidHom.mem_ker.2 ?_, rfl⟩
    rw [phi_apply]
    change Multiplicative.ofAdd (D.f e) = 1
    rw [h]; rfl
  · intro h
    obtain ⟨c, rfl⟩ := D.mem_Z_iff.1 h
    exact funext (D.f_Zc c)

end HR

end CFSG.Applications.LeanEval.FiveTransitive
