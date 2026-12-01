module

public import LeanEval.FiveTransitive.LeviRadK
public import LeanEval.FiveTransitive.LeviRadAbs

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps

namespace LeviRadData

variable {τ : Tag} (D : LeviRadData τ) {F : Type} [Field F]

/-- Generators of the radical `E` inside `KS`. -/
@[expose] noncomputable def gens (F : Type) [Field F] : Set (D.KS F) :=
  Set.range (D.zK F) ∪ ⋃ i, Set.range (D.xK F i)

/-- The embedding `KS F → ModGL`. -/
@[expose] noncomputable def kSub (F : Type) [Field F] : D.KS F →* ModGL τ F :=
  (adjointGroup τ F).subtype.comp ((Levi τ D.k F).subtype.comp (D.KS F).subtype)

theorem kSub_injective : Function.Injective (D.kSub F) :=
  Subtype.val_injective.comp (Subtype.val_injective.comp Subtype.val_injective)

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
  have h := (Subgroup.mem_normalizer_iff.1 g.2 (D.zL F d)).1 ⟨d, rfl⟩
  obtain ⟨d', hd'⟩ := h
  refine ⟨d', Subtype.ext ?_⟩
  exact hd'

/-- **Orbit bound for the Levi of a simply laced radical datum.**  If the highest root group of
the Levi acts faithfully on a finite set `Ω`, some orbit of the Levi has size at least
`|F|^(n/2+1)`. -/
theorem orbit_ge [Fintype F] {Ω : Type} [Finite Ω]
    [MulAction (Levi τ D.k F) Ω]
    (hfaithZ : ∀ c : F, (∀ y : Ω, D.zL F (Multiplicative.ofAdd c) • y = y) → c = 0) :
    ∃ y : Ω, Fintype.card F ^ (D.n / 2 + 1) ≤ (MulAction.orbit (Levi τ D.k F) y).ncard := by
  classical
  haveI : Finite (Module.End F (RootModule τ F)) := Module.finite_of_finite F
  haveI : Finite (adjointGroup τ F) := inferInstance
  have hZ : Subgroup.closure (Set.range (D.zK F)) = (D.zK F).range := by
    rw [← MonoidHom.coe_range, Subgroup.closure_eq]
  haveI hN : (Subgroup.closure (Set.range (D.zK F))).Normal := by
    rw [hZ]; exact D.zK_range_normal
  obtain ⟨y, hy⟩ := radical_orbit_bound_Z (K := D.KS F) (Ω := Ω) (F := F) (I := Fin D.n)
    D.par D.par_involutive D.par_ne (D.xK F) (D.zK F) D.zK_injective (D.eps F)
    D.eps_ne_zero (fun i j a b => D.xK_comm i j a b)
    (fun i a c => Subtype.ext (D.commute_xL_zL i a c).eq)
    (Subgroup.closure (D.gens F)) rfl
    (by rw [D.card_E, Nat.card_eq_fintype_card, Fintype.card_fin])
    (fun g hg h => by
      rw [hZ] at hg
      obtain ⟨c, rfl⟩ := hg
      have h0 := hfaithZ c.toAdd (fun y => h y)
      have hc : c = 1 := Multiplicative.toAdd.injective (by simpa using h0)
      rw [hc, map_one])
    (fun Z0 h0 hne => by
      rw [hZ] at h0 hne
      exact card_le_card_conj_of_scaling (D.zK F) D.zK_injective D.torus_scaling Z0 h0 hne)
  refine ⟨y, ?_⟩
  have h4 : (MulAction.orbit (D.KS F) y).ncard ≤
      (MulAction.orbit (Levi τ D.k F) y).ncard :=
    Set.ncard_le_ncard (by rintro _ ⟨k, rfl⟩; exact ⟨(k : Levi τ D.k F), rfl⟩)
      (Set.toFinite _)
  have h5 : Fintype.card F ^ (D.n / 2 + 1) ≤ (MulAction.orbit (D.KS F) y).ncard := by
    simpa using hy
  exact h5.trans h4

end LeviRadData

end CFSG.Applications.LeanEval.FiveTransitive
