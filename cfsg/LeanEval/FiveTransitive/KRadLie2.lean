module

public import LeanEval.FiveTransitive.KRadLie1
public import LeanEval.FiveTransitive.HeisRad2Abs

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps

attribute [local instance] commutatorElement

namespace KRadData

variable {τ : Tag} (KD : KRadData τ) (F : Type) [Field F]

theorem Egens_eq : KD.Egens F = Set.range (slPin τ F KD.D.rho) ∪
    ⋃ i, Set.range (slPin τ F (KD.D.rad i)) := by
  ext g
  constructor
  · rintro ⟨α, hα | ⟨i, rfl⟩, c, rfl⟩
    · subst hα; exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Set.mem_iUnion.2 ⟨i, _, rfl⟩)
  · rintro (⟨c, rfl⟩ | hg)
    · exact ⟨KD.D.rho, Or.inl rfl, c.toAdd, rfl⟩
    · obtain ⟨i, c, rfl⟩ := Set.mem_iUnion.1 hg |>.imp fun i h => h
      exact ⟨KD.D.rad i, Or.inr ⟨i, rfl⟩, c.toAdd, rfl⟩

theorem rho_mem_K0 (c : Multiplicative F) : slPin τ F KD.D.rho c ∈ KD.K0 F :=
  E0_le_K0 (rpx_mem_E0 (Or.inl rfl) c.toAdd)

theorem rad_mem_K0 (i : Fin KD.D.n) (c : Multiplicative F) : slPin τ F (KD.D.rad i) c ∈ KD.K0 F :=
  E0_le_K0 (rpx_mem_E0 (Or.inr ⟨i, rfl⟩) c.toAdd)

/-- The root groups `x_{rad i}(F)` as homomorphisms into `K`. -/
@[expose] noncomputable def xKK (i : Fin KD.D.n) : Multiplicative F →* KD.K0 F :=
  (slPin τ F (KD.D.rad i)).codRestrict _ (KD.rad_mem_K0 F i)

/-- The central root group as a homomorphism into `K`. -/
@[expose] noncomputable def zKK : Multiplicative F →* KD.K0 F :=
  (slPin τ F KD.D.rho).codRestrict _ (KD.rho_mem_K0 F)

variable {F}

theorem coe_xKK (i : Fin KD.D.n) (c : Multiplicative F) :
    ((KD.xKK F i c : KD.K0 F) : adjointGroup τ F) = slPin τ F (KD.D.rad i) c := rfl

theorem coe_zKK (c : Multiplicative F) :
    ((KD.zKK F c : KD.K0 F) : adjointGroup τ F) = slPin τ F KD.D.rho c := rfl

variable [Fintype F]

/-- The Heisenberg radical datum inside `K`. -/
@[expose] noncomputable def hrK : HR (KD.K0 F) F (Fin KD.D.n) where
  par := KD.D.par
  hpar := KD.D.par_involutive
  x := KD.xKK F
  z := KD.zKK F
  hz := fun c d h => slPin_injective KD.D.rho (congrArg Subtype.val h)
  ε := KD.D.eps F
  hε := KD.D.eps_ne_zero
  hcomm := fun i j a b => by
    have h := congrArg (fun g : KD.D.KS F => (g : adjointGroup τ F)) (KD.D.xK_comm i j a b)
    refine Subtype.ext ?_
    rw [commutatorElement_def]
    by_cases hj : j = KD.D.par i
    · simp only [hj, if_true] at h ⊢
      exact h
    · simp only [hj, if_false] at h ⊢
      exact h
  hzc := fun i a c => Subtype.ext (KD.D.commute_slPin_rad_zG i a c).eq

theorem hrK_gens_image : (KD.K0 F).subtype '' (KD.hrK (F := F)).gens = KD.Egens F := by
  rw [Egens_eq, HR.gens, Set.image_union, Set.image_iUnion]
  congr 1
  · ext g; constructor
    · rintro ⟨_, ⟨c, rfl⟩, rfl⟩; exact ⟨c, rfl⟩
    · rintro ⟨c, rfl⟩; exact ⟨_, ⟨c, rfl⟩, rfl⟩
  · refine Set.iUnion_congr fun i => ?_
    ext g; constructor
    · rintro ⟨_, ⟨c, rfl⟩, rfl⟩; exact ⟨c, rfl⟩
    · rintro ⟨c, rfl⟩; exact ⟨_, ⟨c, rfl⟩, rfl⟩

theorem hrK_E_map : (KD.hrK (F := F)).E.map (KD.K0 F).subtype = KD.E0 F := by
  rw [HR.E, MonoidHom.map_closure, hrK_gens_image]; rfl

theorem KS_gens_image : (KD.D.KS F).subtype '' (KD.D.gens F) = KD.Egens F := by
  rw [Egens_eq, SLRadData.gens, Set.image_union, Set.image_iUnion]
  congr 1
  · ext g; constructor
    · rintro ⟨_, ⟨c, rfl⟩, rfl⟩; exact ⟨c, rfl⟩
    · rintro ⟨c, rfl⟩; exact ⟨_, ⟨c, rfl⟩, rfl⟩
  · refine Set.iUnion_congr fun i => ?_
    ext g; constructor
    · rintro ⟨_, ⟨c, rfl⟩, rfl⟩; exact ⟨c, rfl⟩
    · rintro ⟨c, rfl⟩; exact ⟨_, ⟨c, rfl⟩, rfl⟩

theorem card_hrK_E :
    Nat.card (KD.hrK (F := F)).E = Fintype.card F ^ (Fintype.card (Fin KD.D.n) + 1) := by
  classical
  have h1 : Nat.card (KD.hrK (F := F)).E = Nat.card ((KD.hrK (F := F)).E.map (KD.K0 F).subtype) :=
    (Subgroup.card_map_of_injective (KD.K0 F).subtype_injective).symm
  have h2 : Nat.card (Subgroup.closure (KD.D.gens F)) =
      Nat.card ((Subgroup.closure (KD.D.gens F)).map (KD.D.KS F).subtype) :=
    (Subgroup.card_map_of_injective (KD.D.KS F).subtype_injective).symm
  have h3 : (Subgroup.closure (KD.D.gens F)).map (KD.D.KS F).subtype = KD.E0 F := by
    rw [MonoidHom.map_closure, KS_gens_image]; rfl
  haveI : Finite (adjointGroup τ F) := by
    haveI : Finite (Module.End F (RootModule τ F)) := Module.finite_of_finite F
    infer_instance
  have h4 := KD.D.card_E (F := F)
  rw [h1, hrK_E_map, ← h3, ← h2, h4, Nat.card_eq_fintype_card, Fintype.card_fin]

end KRadData

end CFSG.Applications.LeanEval.FiveTransitive
