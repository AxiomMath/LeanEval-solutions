module

public import LeanEval.FiveTransitive.F4RadCard
public import LeanEval.FiveTransitive.HeisRad

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps

variable {F : Type} [Field F]

/-- Generators of the radical `E` inside `KfS`. -/
@[expose] noncomputable def f4Gens (F : Type) [Field F] : Set (KfS F) :=
  Set.range (zKF4 F) ∪ ⋃ i, Set.range (xKF4 F i)

/-- The embedding `KfS F → ModGL`. -/
@[expose] noncomputable def kfSub (F : Type) [Field F] : KfS F →* ModGL Tag.F4 F :=
  (adjointGroup Tag.F4 F).subtype.comp (KfS F).subtype

theorem kfSub_injective : Function.Injective (kfSub F) :=
  Subtype.val_injective.comp Subtype.val_injective

theorem kfSub_image_gens :
    kfSub F '' f4Gens F = {g | ∃ α ∈ f4RadSet, ∃ c : F, pinnedX Tag.F4 F α c = g} := by
  ext g
  constructor
  · rintro ⟨_, hx | hx, rfl⟩
    · obtain ⟨d, rfl⟩ := hx
      exact ⟨f4Rho, Or.inl rfl, d.toAdd, rfl⟩
    · obtain ⟨i, d, rfl⟩ := Set.mem_iUnion.1 hx |>.imp fun i h => h
      exact ⟨f4Rad i, Or.inr ⟨i, rfl⟩, d.toAdd, rfl⟩
  · rintro ⟨α, hα | ⟨i, rfl⟩, c, rfl⟩
    · subst hα
      exact ⟨zKF4 F (Multiplicative.ofAdd c), Or.inl ⟨_, rfl⟩, rfl⟩
    · exact ⟨xKF4 F i (Multiplicative.ofAdd c), Or.inr (Set.mem_iUnion.2 ⟨i, ⟨_, rfl⟩⟩), rfl⟩

theorem card_f4E [Finite F] : Nat.card (Subgroup.closure (f4Gens F)) = Nat.card F ^ 15 := by
  have h1 : (Subgroup.closure (f4Gens F)).map (kfSub F) = rootSpan Tag.F4 F f4RadSet := by
    rw [MonoidHom.map_closure, kfSub_image_gens, rootSpan_eq_closure]
  rw [← card_rootSpan_f4Rad, ← h1]
  exact (Subgroup.card_map_of_injective kfSub_injective).symm

theorem zKF4_range_normal : (zKF4 F).range.Normal := by
  refine ⟨fun n hn g => ?_⟩
  obtain ⟨d, rfl⟩ := hn
  have h := (Subgroup.mem_normalizer_iff.1 g.2 (zF4 F d)).1 ⟨d, rfl⟩
  obtain ⟨d', hd'⟩ := h
  refine ⟨d', Subtype.ext ?_⟩
  exact hd'

/-- **Orbit bound for `F4(q)`, `p` odd.**  Every faithful action of the adjoint group of type `F4`
over `F` (`ringChar F ≠ 2`) on a finite set has an orbit of size at least `|F|^8`. -/
theorem f4_orbit_ge [Fintype F] (h2 : ringChar F ≠ 2) {Ω : Type} [Finite Ω]
    [MulAction (adjointGroup Tag.F4 F) Ω]
    (hfaith : ∀ g : adjointGroup Tag.F4 F, (∀ y : Ω, g • y = y) → g = 1) :
    ∃ y : Ω, Fintype.card F ^ 8 ≤ (MulAction.orbit (adjointGroup Tag.F4 F) y).ncard := by
  classical
  haveI : Finite (Module.End F (RootModule Tag.F4 F)) := Module.finite_of_finite F
  haveI : Finite (adjointGroup Tag.F4 F) := inferInstance
  have hZ : Subgroup.closure (Set.range (zKF4 F)) = (zKF4 F).range := by
    rw [← MonoidHom.coe_range, Subgroup.closure_eq]
  haveI hN : (Subgroup.closure (Set.range (zKF4 F))).Normal := by
    rw [hZ]; exact zKF4_range_normal
  obtain ⟨y, hy⟩ := radical_orbit_bound (K := KfS F) (Ω := Ω) (F := F) (I := Fin 14)
    f4Par f4Par_involutive f4Par_ne (xKF4 F) (zKF4 F) zKF4_injective (f4Eps F)
    (f4Eps_ne_zero h2) (fun i j a b => xKF4_comm i j a b)
    (fun i a c => Subtype.ext (commute_pinF4_rad_zF4 i a c).eq)
    (Subgroup.closure (f4Gens F)) rfl
    (by rw [card_f4E, Nat.card_eq_fintype_card, Fintype.card_fin])
    (fun g hg => Subtype.ext (hfaith g hg))
    (fun Z0 h0 hne => by
      rw [hZ] at h0 hne
      exact card_le_card_conj_of_scaling (zKF4 F) zKF4_injective torus_scaling_F4 Z0 h0 hne)
  refine ⟨y, ?_⟩
  have h4 : (MulAction.orbit (KfS F) y).ncard ≤
      (MulAction.orbit (adjointGroup Tag.F4 F) y).ncard :=
    Set.ncard_le_ncard (by rintro _ ⟨k, rfl⟩; exact ⟨(k : adjointGroup Tag.F4 F), rfl⟩)
      (Set.toFinite _)
  have h5 : Fintype.card F ^ 8 ≤ (MulAction.orbit (KfS F) y).ncard := by
    simpa using hy
  exact h5.trans h4

end CFSG.Applications.LeanEval.FiveTransitive
