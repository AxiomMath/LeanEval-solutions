module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.LayerAProofs.Orbits

set_option maxSynthPendingDepth 3

/-!
# Layer A: finiteness of orbits of sections with prescribed zero set

Sections with zero set inside a closed set `B` disjoint from `Σ(Y)` are, up to association
(`AssocSec`, differing by a global unit), determined by their valuations at the finite set `Jset B`
of codimension-one generic points of `B`. This yields finitely many association classes of such sections
for `Y` reduced, proper over a field (book 8.3.7/8.3.10).

## Main results
* `KLOS.Lsim.Jset` : the codimension-one generic points of `B`.
* `KLOS.Lsim.Jset_finite` : `Jset B` is finite.
* `KLOS.Lsim.nuAt` : a chosen valuation on the stalk at `b`.
* `KLOS.Lsim.assoc_of_nuAt_le` : comparable valuations at all of `Jset B` imply `AssocSec M s s'`.
* `KLOS.Lsim.finite_orbits` : a finite set of representatives, up to `AssocSec`, of sections with zero set inside `B`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Order

universe u

namespace KLOS.Lsim

variable {Y : Scheme.{u}} (M : Y.Modules) [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 M]

/-- The finite set of codimension-one generic points of `B`. -/
def Jset (B : Set Y) : Set Y := {b | IsMinPt B b ∧ ringKrullDim (Y.presheaf.stalk b) = 1}

theorem Jset_finite [TopologicalSpace.NoetherianSpace Y] (B : Set Y) (hB : IsClosed B) : (Jset B).Finite :=
  (finite_isMinPt B hB).subset fun _ hb => hb.1

/-- Every minimal point of the zero set of a section with zero set inside `B` (disjoint from
`Σ`) is in `Jset B`. -/
theorem minPt_mem_Jset [IsLocallyNoetherian Y] (B : Set Y) (hB : IsClosed B)
    (hSig : Disjoint B (Sigma Y)) (s : Γ(M, ⊤)) (hs : zeroSetOf M s ⊆ B) {b : Y}
    (hb : IsMinPt (zeroSetOf M s) b) : b ∈ Jset B := by
  have hd : Disjoint (zeroSetOf M s) (Sigma Y) := hSig.mono_left hs
  obtain ⟨hdim, -⟩ := minPt_dim_one_regular M s hd b hb
  obtain ⟨j, hj, hjb⟩ := exists_isMinPt_specializes_of_mem B hB (hs hb.1)
  refine ⟨?_, hdim⟩
  have hjb' : j = b := by
    by_contra hne
    have hjS : j ∉ Sigma Y := Set.disjoint_left.1 hSig hj.1
    have hlt : b < j := lt_of_le_not_ge (show b ≤ j from hjb) (fun h => hne (hjb.antisymm h).eq)
    rw [ringKrullDim_stalk_eq_coheight] at hdim
    have hb1 : coheight b = 1 := by exact_mod_cast hdim
    have hjc : coheight j = 0 ∨ 1 ≤ coheight j := by
      by_cases h : coheight j = 0
      · exact Or.inl h
      · exact Or.inr (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 h))
    have hfin : coheight j < ⊤ := lt_of_le_of_lt (coheight_anti hlt.le) (by rw [hb1]; exact ENat.one_lt_top)
    have h2 := coheight_strictAnti hlt hfin
    rcases hjc with h0 | h1
    · exact hjS (Or.inl ((ringKrullDim_stalk_eq_zero_iff j).2 ((coheight_eq_zero_iff_isMinPt j).1 h0)))
    · rw [hb1] at h2
      -- coheight j < 1 contradicts 1 ≤ coheight j
      exact absurd h2 (not_lt.2 h1)
  rwa [hjb'] at hj

open Classical in
/-- A chosen "valuation" on the stalk at `b`. -/
def nuAt [IsLocallyNoetherian Y] (b : Y) : Y.presheaf.stalk b → ℕ :=
  if h : ringKrullDim (Y.presheaf.stalk b) = 1 ∧ IsRegularLocalRing (Y.presheaf.stalk b) then
    Classical.choose (exists_ord M b h.1 h.2) else fun _ => 0

theorem nuAt_spec [IsLocallyNoetherian Y] {b : Y} (h1 : ringKrullDim (Y.presheaf.stalk b) = 1)
    (h2 : IsRegularLocalRing (Y.presheaf.stalk b)) (s₁ s₂ : Γ(M, ⊤)) (c₁ : coef M b s₁ ≠ 0)
    (c₂ : coef M b s₂ ≠ 0) (h : nuAt M b (coef M b s₁) ≤ nuAt M b (coef M b s₂)) :
    LocDvd M s₁ s₂ b := by
  have hc : (⟨h1, h2⟩ : ringKrullDim (Y.presheaf.stalk b) = 1 ∧
      IsRegularLocalRing (Y.presheaf.stalk b)) = ⟨h1, h2⟩ := rfl
  have := Classical.choose_spec (exists_ord M b h1 h2) s₁ s₂ c₁ c₂
  unfold nuAt at h
  rw [dif_pos ⟨h1, h2⟩] at h
  exact this h

theorem isUnit_of_smul_eq' {k : Type u} [Field k] [IsReduced Y] [IsLocallyNoetherian Y]
    (g : Y ⟶ Spec (.of k)) [IsProper g] {s₁ s₂ : Γ(M, ⊤)}
    (h₂ : Disjoint (zeroSetOf M s₂) (Sigma Y)) (r : Γ(Y, ⊤)) (hr : r • s₁ = s₂) : IsUnit r := by
  refine isUnit_of_isUnit_at_minPts g r fun y hy => ?_
  have hyB : y ∉ zeroSetOf M s₂ := fun h => Set.disjoint_left.1 h₂ h
    (Or.inl ((ringKrullDim_stalk_eq_zero_iff y).2 hy))
  have : y ∈ Stacks.Ample.nonvanishingLocus M s₂ := by
    by_contra h; exact hyB h
  rw [← hr, Stacks.Ample.nonvanishingLocus_smul] at this
  exact this.1

theorem assoc_of_nuAt_le {k : Type u} [Field k] [IsReduced Y] [IsLocallyNoetherian Y]
    (g : Y ⟶ Spec (.of k)) [IsProper g] (B : Set Y) (hB : IsClosed B)
    (hSig : Disjoint B (Sigma Y)) (s s' : Γ(M, ⊤)) (hs : zeroSetOf M s ⊆ B)
    (hs' : zeroSetOf M s' ⊆ B)
    (hle : ∀ b ∈ Jset B, nuAt M b (coef M b s) ≤ nuAt M b (coef M b s')) : AssocSec M s s' := by
  have hd : Disjoint (zeroSetOf M s) (Sigma Y) := hSig.mono_left hs
  have hd' : Disjoint (zeroSetOf M s') (Sigma Y) := hSig.mono_left hs'
  obtain ⟨r, hr⟩ := exists_global_coeff M s s' hd fun b hb => by
    have hbJ := minPt_mem_Jset M B hB hSig s hs hb
    obtain ⟨h1, h2⟩ := minPt_dim_one_regular M s hd b hb
    exact nuAt_spec M h1 h2 s s' (coef_ne_zero M b s hd) (coef_ne_zero M b s' hd') (hle b hbJ)
  exact ⟨(isUnit_of_smul_eq' M g hd' r hr).unit, hr.symm⟩

theorem finite_orbits {k : Type u} [Field k] [IsReduced Y] [IsLocallyNoetherian Y]
    [CompactSpace Y] (g : Y ⟶ Spec (.of k)) [IsProper g] (B : Set Y) (hB : IsClosed B)
    (hSig : Disjoint B (Sigma Y)) :
    ∃ T : Finset Γ(M, ⊤), ∀ s : Γ(M, ⊤), zeroSetOf M s ⊆ B → ∃ t ∈ T, AssocSec M t s := by
  classical
  haveI : IsNoetherian Y := ⟨⟩
  haveI : Finite (Jset B) := (Jset_finite B hB).to_subtype
  let ν : Γ(M, ⊤) → (Jset B → ℕ) := fun s b => nuAt M b.1 (coef M b.1 s)
  let S : Set Γ(M, ⊤) := {s | zeroSetOf M s ⊆ B}
  let N : Set (Jset B → ℕ) := ν '' S
  let Min : Set (Jset B → ℕ) := {m | m ∈ N ∧ ∀ n ∈ N, n ≤ m → n = m}
  have hanti : IsAntichain (· ≤ ·) Min := by
    intro m₁ h₁ m₂ h₂ hne hle
    exact hne (h₂.2 m₁ h₁.1 hle)
  have hfin : Min.Finite := hanti.finite_of_partiallyWellOrderedOn (Set.isPWO_of_wellQuasiOrderedLE Min)
  have hmin : ∀ n ∈ N, ∃ m ∈ Min, m ≤ n := by
    intro n hn
    obtain ⟨m, ⟨hmN, hmn⟩, hmmin⟩ := (wellFounded_lt (α := Jset B → ℕ)).has_min
      {x | x ∈ N ∧ x ≤ n} ⟨n, hn, le_rfl⟩
    refine ⟨m, ⟨hmN, fun n' hn' hle => ?_⟩, hmn⟩
    by_contra hne
    exact hmmin n' ⟨hn', hle.trans hmn⟩ (lt_of_le_of_ne hle hne)
  have hsec : ∀ m ∈ N, ∃ t : Γ(M, ⊤), t ∈ S ∧ ν t = m := fun m hm => by
    obtain ⟨t, ht, rfl⟩ := hm; exact ⟨t, ht, rfl⟩
  choose! f hfS hfν using hsec
  refine ⟨hfin.toFinset.image f, fun s hs => ?_⟩
  obtain ⟨m, hmMin, hmle⟩ := hmin (ν s) ⟨s, hs, rfl⟩
  refine ⟨f m, Finset.mem_image.2 ⟨m, hfin.mem_toFinset.2 hmMin, rfl⟩, ?_⟩
  refine assoc_of_nuAt_le M g B hB hSig (f m) s (hfS m hmMin.1) hs fun b hb => ?_
  have := hmle ⟨b, hb⟩
  rw [← hfν m hmMin.1] at this
  exact this

end KLOS.Lsim

end
