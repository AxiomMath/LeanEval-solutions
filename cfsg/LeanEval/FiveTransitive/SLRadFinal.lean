module

public import LeanEval.FiveTransitive.SLRadK
public import LeanEval.FiveTransitive.HeisRad

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps

namespace SLRadData

variable {τ : Tag} (D : SLRadData τ) {F : Type} [Field F]

/-- Generators of the radical `E` inside `KS`. -/
@[expose] noncomputable def gens (F : Type) [Field F] : Set (D.KS F) :=
  Set.range (D.zK F) ∪ ⋃ i, Set.range (D.xK F i)

/-- The embedding `KS F → ModGL`. -/
@[expose] noncomputable def kSub (F : Type) [Field F] : D.KS F →* ModGL τ F :=
  (adjointGroup τ F).subtype.comp (D.KS F).subtype

theorem kSub_injective : Function.Injective (D.kSub F) :=
  Subtype.val_injective.comp Subtype.val_injective

theorem kSub_image_gens :
    D.kSub F '' D.gens F = {g | ∃ α ∈ D.radSet, ∃ c : F, pinnedX τ F α c = g} := by
  ext g
  constructor
  · rintro ⟨_, hx | hx, rfl⟩
    · obtain ⟨d, rfl⟩ := hx
      exact ⟨D.rho, Or.inl rfl, d.toAdd, rfl⟩
    · obtain ⟨i, d, rfl⟩ := Set.mem_iUnion.1 hx |>.imp fun i h => h
      exact ⟨D.rad i, Or.inr ⟨i, rfl⟩, d.toAdd, rfl⟩
  · rintro ⟨α, hα | ⟨i, rfl⟩, c, rfl⟩
    · subst hα
      exact ⟨D.zK F (Multiplicative.ofAdd c), Or.inl ⟨_, rfl⟩, rfl⟩
    · exact ⟨D.xK F i (Multiplicative.ofAdd c), Or.inr (Set.mem_iUnion.2 ⟨i, ⟨_, rfl⟩⟩), rfl⟩

theorem card_E [Finite F] : Nat.card (Subgroup.closure (D.gens F)) = Nat.card F ^ (D.n + 1) := by
  have h1 : (Subgroup.closure (D.gens F)).map (D.kSub F) = rootSpan τ F D.radSet := by
    rw [MonoidHom.map_closure, kSub_image_gens, rootSpan_eq_closure]
  rw [← D.radSet_ncard, ← card_rootSpan D.radSet_pos D.radSet_closed, ← h1]
  exact (Subgroup.card_map_of_injective D.kSub_injective).symm

theorem zK_range_normal : (D.zK F).range.Normal := by
  refine ⟨fun n hn g => ?_⟩
  obtain ⟨d, rfl⟩ := hn
  have h := (Subgroup.mem_normalizer_iff.1 g.2 (D.zG F d)).1 ⟨d, rfl⟩
  obtain ⟨d', hd'⟩ := h
  refine ⟨d', Subtype.ext ?_⟩
  exact hd'

/-- **Orbit bound for simply laced radical data.**  Every faithful action of the adjoint group of
type `τ` over `F` on a finite set has an orbit of size at least `|F|^(n/2+1)`. -/
theorem orbit_ge [Fintype F] {Ω : Type} [Finite Ω]
    [MulAction (adjointGroup τ F) Ω]
    (hfaith : ∀ g : adjointGroup τ F, (∀ y : Ω, g • y = y) → g = 1) :
    ∃ y : Ω, Fintype.card F ^ (D.n / 2 + 1) ≤ (MulAction.orbit (adjointGroup τ F) y).ncard := by
  classical
  haveI : Finite (Module.End F (RootModule τ F)) := Module.finite_of_finite F
  haveI : Finite (adjointGroup τ F) := inferInstance
  have hZ : Subgroup.closure (Set.range (D.zK F)) = (D.zK F).range := by
    rw [← MonoidHom.coe_range, Subgroup.closure_eq]
  haveI hN : (Subgroup.closure (Set.range (D.zK F))).Normal := by
    rw [hZ]; exact D.zK_range_normal
  obtain ⟨y, hy⟩ := radical_orbit_bound (K := D.KS F) (Ω := Ω) (F := F) (I := Fin D.n)
    D.par D.par_involutive D.par_ne (D.xK F) (D.zK F) D.zK_injective (D.eps F)
    D.eps_ne_zero (fun i j a b => D.xK_comm i j a b)
    (fun i a c => Subtype.ext (D.commute_slPin_rad_zG i a c).eq)
    (Subgroup.closure (D.gens F)) rfl
    (by rw [D.card_E, Nat.card_eq_fintype_card, Fintype.card_fin])
    (fun g hg => Subtype.ext (hfaith g hg))
    (fun Z0 h0 hne => by
      rw [hZ] at h0 hne
      exact card_le_card_conj_of_scaling (D.zK F) D.zK_injective D.torus_scaling Z0 h0 hne)
  refine ⟨y, ?_⟩
  have h4 : (MulAction.orbit (D.KS F) y).ncard ≤
      (MulAction.orbit (adjointGroup τ F) y).ncard :=
    Set.ncard_le_ncard (by rintro _ ⟨k, rfl⟩; exact ⟨(k : adjointGroup τ F), rfl⟩)
      (Set.toFinite _)
  have h5 : Fintype.card F ^ (D.n / 2 + 1) ≤ (MulAction.orbit (D.KS F) y).ncard := by
    simpa using hy
  exact h5.trans h4

end SLRadData

end CFSG.Applications.LeanEval.FiveTransitive
