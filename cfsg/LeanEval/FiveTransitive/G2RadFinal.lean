module

public import LeanEval.FiveTransitive.G2RadCard
public import LeanEval.FiveTransitive.HeisRad

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps

variable {F : Type} [Field F]

/-- Generators of the radical `E` inside `KgS`. -/
@[expose] noncomputable def g2Gens (F : Type) [Field F] : Set (KgS F) :=
  Set.range (zK F) ∪ ⋃ i, Set.range (xK F i)

/-- The embedding `KgS F → ModGL`. -/
@[expose] noncomputable def kgSub (F : Type) [Field F] : KgS F →* ModGL Tag.G2 F :=
  (adjointGroup Tag.G2 F).subtype.comp (KgS F).subtype

theorem kgSub_injective : Function.Injective (kgSub F) :=
  Subtype.val_injective.comp Subtype.val_injective

theorem kgSub_image_gens :
    kgSub F '' g2Gens F = {g | ∃ α ∈ g2RadSet, ∃ c : F, pinnedX Tag.G2 F α c = g} := by
  ext g
  constructor
  · rintro ⟨_, hx | hx, rfl⟩
    · obtain ⟨d, rfl⟩ := hx
      exact ⟨g2Rho, Or.inl rfl, d.toAdd, rfl⟩
    · obtain ⟨i, d, rfl⟩ := Set.mem_iUnion.1 hx |>.imp fun i h => h
      exact ⟨g2Rad i, Or.inr ⟨i, rfl⟩, d.toAdd, rfl⟩
  · rintro ⟨α, hα | ⟨i, rfl⟩, c, rfl⟩
    · subst hα
      exact ⟨zK F (Multiplicative.ofAdd c), Or.inl ⟨_, rfl⟩, rfl⟩
    · exact ⟨xK F i (Multiplicative.ofAdd c), Or.inr (Set.mem_iUnion.2 ⟨i, ⟨_, rfl⟩⟩), rfl⟩

theorem card_g2E [Finite F] : Nat.card (Subgroup.closure (g2Gens F)) = Nat.card F ^ 5 := by
  have h1 : (Subgroup.closure (g2Gens F)).map (kgSub F) = rootSpan Tag.G2 F g2RadSet := by
    rw [MonoidHom.map_closure, kgSub_image_gens, rootSpan_eq_closure]
  rw [← card_rootSpan_g2Rad, ← h1]
  exact (Subgroup.card_map_of_injective kgSub_injective).symm

theorem zK_range_normal : (zK F).range.Normal := by
  refine ⟨fun n hn g => ?_⟩
  obtain ⟨d, rfl⟩ := hn
  have h := (Subgroup.mem_normalizer_iff.1 g.2 (zG F d)).1 ⟨d, rfl⟩
  obtain ⟨d', hd'⟩ := h
  refine ⟨d', Subtype.ext ?_⟩
  exact hd'

/-- **Orbit bound for `G2(q)`, `p ≠ 3`.**  Every faithful action of the adjoint group of type `G2`
over `F` (`ringChar F ≠ 3`) on a finite set has an orbit of size at least `|F|^3`. -/
theorem g2_orbit_ge' [Fintype F] (h3 : ringChar F ≠ 3) {Ω : Type} [Finite Ω]
    [MulAction (adjointGroup Tag.G2 F) Ω]
    (hfaith : ∀ g : adjointGroup Tag.G2 F, (∀ y : Ω, g • y = y) → g = 1) :
    ∃ y : Ω, Fintype.card F ^ 3 ≤ (MulAction.orbit (adjointGroup Tag.G2 F) y).ncard := by
  classical
  haveI : Finite (Module.End F (RootModule Tag.G2 F)) := Module.finite_of_finite F
  haveI : Finite (adjointGroup Tag.G2 F) := inferInstance
  have hZ : Subgroup.closure (Set.range (zK F)) = (zK F).range := by
    rw [← MonoidHom.coe_range, Subgroup.closure_eq]
  haveI hN : (Subgroup.closure (Set.range (zK F))).Normal := by
    rw [hZ]; exact zK_range_normal
  obtain ⟨y, hy⟩ := radical_orbit_bound (K := KgS F) (Ω := Ω) (F := F) (I := Fin 4)
    g2Par g2Par_involutive g2Par_ne (xK F) (zK F) zK_injective (g2Eps F)
    (g2Eps_ne_zero' h3) (fun i j a b => xK_comm i j a b)
    (fun i a c => Subtype.ext (commute_pinG_rad_zG i a c).eq)
    (Subgroup.closure (g2Gens F)) rfl
    (by rw [card_g2E, Nat.card_eq_fintype_card, Fintype.card_fin])
    (fun g hg => Subtype.ext (hfaith g hg))
    (fun Z0 h0 hne => by
      rw [hZ] at h0 hne
      exact card_le_card_conj_of_scaling (zK F) zK_injective torus_scaling Z0 h0 hne)
  refine ⟨y, ?_⟩
  have h4 : (MulAction.orbit (KgS F) y).ncard ≤
      (MulAction.orbit (adjointGroup Tag.G2 F) y).ncard :=
    Set.ncard_le_ncard (by rintro _ ⟨k, rfl⟩; exact ⟨(k : adjointGroup Tag.G2 F), rfl⟩)
      (Set.toFinite _)
  have h5 : Fintype.card F ^ 3 ≤ (MulAction.orbit (KgS F) y).ncard := by
    simpa using hy
  exact h5.trans h4

theorem g2_orbit_ge [Fintype F] (_h2 : ringChar F ≠ 2) (h3 : ringChar F ≠ 3) {Ω : Type} [Finite Ω]
    [MulAction (adjointGroup Tag.G2 F) Ω]
    (hfaith : ∀ g : adjointGroup Tag.G2 F, (∀ y : Ω, g • y = y) → g = 1) :
    ∃ y : Ω, Fintype.card F ^ 3 ≤ (MulAction.orbit (adjointGroup Tag.G2 F) y).ncard :=
  g2_orbit_ge' h3 hfaith

end CFSG.Applications.LeanEval.FiveTransitive
