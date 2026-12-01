module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.CartierRestriction
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.CycleStepHeight
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.LeafProofs.IntercompsHeight
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Jouanolou.GeometryProofs.Misc

set_option maxSynthPendingDepth 3

/-!
# The vertical-divisor condition: deterministic part

`vertical_free`: if `Z ∩ V(σ)` is irreducible, `σ` avoids the points of height `s - 1` of `Z ∩ B`
and `σ` has a zero on every `s`-dimensional `closure {w'} ⊆ Z ∩ D'`, then no component of
`Z ∩ V(σ)` lies in a member of `𝒟`.  (The irreducibility is Bertini, the zero is ampleness.)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Lift6410.CS

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X]

theorem noeth' (f : X ⟶ Spec (.of k)) [IsProper f] : TopologicalSpace.NoetherianSpace X := by
  exact KLOS.Bertini.Jouanolou.Misc.noetherianSpace_of_isProper (f := f)

theorem finite_aux [TopologicalSpace.NoetherianSpace X] (S : Set X) (hS : IsClosed S) :
    {w : X | Maximal (fun T : Set X => IsIrreducible T ∧ T ⊆ S) (closure ({w} : Set X))}.Finite := by
  obtain ⟨F, hF, hFc, hFi, hSF⟩ := TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hS
  refine Set.Finite.of_finite_image (f := fun w : X => closure ({w} : Set X)) (hF.subset ?_) ?_
  · rintro _ ⟨w, hw, rfl⟩
    have hsub : closure ({w} : Set X) ⊆ ⋃₀ F := hSF ▸ hw.1.2
    obtain ⟨t, htF, hwt⟩ := (isIrreducible_iff_sUnion_isClosed.mp hw.1.1 hF.toFinset (fun t ht => hFc t (hF.mem_toFinset.1 ht)) (by simpa using hsub))
    rw [hF.mem_toFinset] at htF
    have : t ⊆ closure ({w} : Set X) := hw.2 ⟨hFi t htF, hSF ▸ Set.subset_sUnion_of_mem htF⟩ hwt
    show closure ({w} : Set X) ∈ F
    rw [Set.Subset.antisymm hwt this]; exact htF
  · intro a _ b _ h
    exact (specializes_iff_closure_subset.2 h.le).antisymm (specializes_iff_closure_subset.2 h.ge) |>.eq.symm
/-- Points of `closure {z} ∩ B` have height `≤ s - 1` (as `height b + 2 ≤ s + 1`). -/
theorem height_add_two_le (B : Set X) (s : ℕ) (z : X) (hz : height z = ((s + 1 : ℕ) : ℕ∞))
    (hzB : ∀ b ∈ closure {z} ∩ (B : Set X), ∃ w : X, z ⤳ w ∧ w ⤳ b ∧ w ≠ z ∧ w ≠ b)
    (b : X) (hb : b ∈ closure {z} ∩ B) : height b + 2 ≤ ((s + 1 : ℕ) : ℕ∞) := by
  obtain ⟨v, hzv, hvb, hvz, hvb'⟩ := hzB b hb
  have h1 : v < z := lt_of_le_not_ge (show v ≤ z from hzv)
    (fun h => hvz ((hzv.antisymm (show v ⤳ z from h)).symm.eq))
  have h2 : b < v := lt_of_le_not_ge (show b ≤ v from hvb)
    (fun h => hvb' ((show v ⤳ b from hvb).antisymm (show b ⤳ v from h)).eq)
  have hzlt : height z < ⊤ := by rw [hz]; exact ENat.coe_lt_top _
  have hvlt : height v < ⊤ := lt_of_le_of_lt (Order.height_mono h1.le) hzlt
  have hblt : height b < ⊤ := lt_of_le_of_lt (Order.height_mono h2.le) hvlt
  have e1 : height v < height z := Order.height_strictMono h1 hvlt
  have e2 : height b < height v := Order.height_strictMono h2 hblt
  have a1 : height b + 1 ≤ height v := Order.add_one_le_of_lt e2
  have a2 : height v + 1 ≤ height z := Order.add_one_le_of_lt e1
  rw [← hz]
  calc height b + 2 = (height b + 1) + 1 := by rw [add_assoc]; rfl
    _ ≤ height v + 1 := add_le_add_left a1 _
    _ ≤ height z := a2


/-- Existence of a generic point of a component of a nonempty closed set. -/
theorem exists_comp [TopologicalSpace.NoetherianSpace X] (S : Set X) (hS : IsClosed S)
    (hne : S.Nonempty) :
    ∃ w : X, Maximal (fun T : Set X => IsIrreducible T ∧ T ⊆ S) (closure ({w} : Set X)) := by
  obtain ⟨F, hF, hFc, hFi, hSF⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hS
  obtain ⟨x, hx⟩ := hne
  have hFne : F.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h] at hSF
    simp [hSF] at hx
  obtain ⟨t, htF, htmax⟩ := hF.exists_maximalFor id F hFne
  obtain ⟨w, hw⟩ := QuasiSober.sober (hFi t htF) (hFc t htF)
  have hcl : closure ({w} : Set X) = t := hw.def
  refine ⟨w, ?_⟩
  rw [hcl]
  refine ⟨⟨hFi t htF, hSF ▸ Set.subset_sUnion_of_mem htF⟩, fun T hT hle => ?_⟩
  have hTs : T ⊆ ⋃₀ F := hSF ▸ hT.2
  obtain ⟨a, haF, hTa⟩ := (isIrreducible_iff_sUnion_isClosed.mp hT.1) hF.toFinset
    (fun a ha => hFc a (hF.mem_toFinset.1 ha)) (by simpa using hTs)
  rw [hF.mem_toFinset] at haF
  have := htmax haF (hle.trans hTa)
  exact hTa.trans this

/-- `tSupp D` is closed for finite `D`. -/
theorem isClosed_tSupp {D : Set (CodimOne X)} (hD : D.Finite) : IsClosed (tSupp D) :=
  hD.isClosed_biUnion fun _ _ => isClosed_closure


variable [IsProper f]

/-- **Deterministic vertical-freeness.**  Let `σ` be a section of an invertible `N` such that
`Z ∩ V(σ)` is irreducible, `σ` is nonzero at the points of height `s - 1` of `Z ∩ B`, and `σ` has a
zero on every `s`-dimensional `closure {w'}` (on which it is not identically zero; this is
ampleness).  Then no component of `Z ∩ V(σ)` lies in a member of `𝒟`.

Proof: if `Z ∩ V(σ) ⊆ tSupp D`, pick a closed point of `Z` off `D` and off the finitely many
exceptional members, and a member `D' ≠ D` through it; `T` an `s`-dimensional component of
`Z ∩ D'`.  Then `V(σ) ∩ T ⊆ tSupp D ∩ tSupp D' ⊆ B` is nonempty with a component of height
`≥ s - 1` (Krull), i.e. a point of `Z ∩ B` of height `s - 1` (height `s` is impossible since
`Z ∩ B` has codimension `≥ 2` in `Z`) where `σ` vanishes: contradiction. -/
theorem vertical_free (hX : NPVar X k f) (𝒟 : Set (Set (CodimOne X)))
    (hQ : IsQCartierPencilCof f 𝒟) (B : Set X) (hB : IsTPencilWith 𝒟 B) (s : ℕ) (hs : 1 ≤ s)
    (z : X) (hz : height z = ((s + 1 : ℕ) : ℕ∞)) (hzD : ∀ D ∈ 𝒟, z ∉ tSupp D)
    (hzB : ∀ b ∈ closure {z} ∩ B, ∃ w : X, z ⤳ w ∧ w ⤳ b ∧ w ≠ z ∧ w ≠ b)
    (N : InvMod X) (σ : Γ(N.M, ⊤))
    (hbσ : ∀ t ∈ closure ({z} : Set X) ∩ B, height t + 1 = (s : ℕ∞) →
      t ∉ ((Stacks.Chow.zeroSchemeOfSection X N.M σ).support : Set X))
    (hirr : IsIrreducible (closure ({z} : Set X) ∩
      ((Stacks.Chow.zeroSchemeOfSection X N.M σ).support : Set X)))
    (hE2 : ∀ w' : X, height w' = (s : ℕ∞) →
      w' ∉ ((Stacks.Chow.zeroSchemeOfSection X N.M σ).support : Set X) →
      ∃ u ∈ closure ({w'} : Set X), u ∈ ((Stacks.Chow.zeroSchemeOfSection X N.M σ).support : Set X)) :
    ∀ w ∈ CR.interCompsI (Stacks.Chow.zeroSchemeOfSection X N.M σ) z,
      ∀ D ∈ 𝒟, w ∉ tSupp D := by
  classical
  haveI := noeth' f
  set I := Stacks.Chow.zeroSchemeOfSection X N.M σ with hI
  intro w hw D hD hwD
  have hGP : InGeneralPosition 𝒟 B z := ⟨fun _ => hzD, hzB⟩
  -- `Z ∩ V(σ) ⊆ tSupp D`
  have hSsub : closure ({z} : Set X) ∩ (I.support : Set X) ⊆ closure ({w} : Set X) :=
    hw.2 ⟨hirr, subset_rfl⟩ hw.1.2
  have hDcl : IsClosed (tSupp D) := isClosed_tSupp (hB.finite_nonempty D hD).1
  have hS : closure ({z} : Set X) ∩ (I.support : Set X) ⊆ tSupp D :=
    hSsub.trans (closure_minimal (Set.singleton_subset_iff.2 hwD) hDcl)
  -- the exceptional members
  obtain ⟨Ex, hEx, hExh⟩ := KLOS.Pdeg.interComps_height_aux hX 𝒟 hQ B hB
  let C : Set X := tSupp D ∪ ⋃ E ∈ Ex, tSupp E.1
  have hCcl : IsClosed C := by
    refine hDcl.union (hEx.isClosed_biUnion fun E _ => isClosed_tSupp (hB.finite_nonempty E.1 E.2).1)
  have hzC : z ∉ C := by
    rintro (h | h)
    · exact hzD D hD h
    · simp only [Set.mem_iUnion] at h
      obtain ⟨E, -, hE⟩ := h
      exact hzD E.1 E.2 hE
  haveI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  obtain ⟨x, ⟨hxZ, hxC⟩, hxcl⟩ := nonempty_inter_closedPoints
    (X := X) (Z := closure ({z} : Set X) ∩ Cᶜ) ⟨z, subset_closure rfl, hzC⟩
    (isClosed_closure.isLocallyClosed.inter hCcl.isOpen_compl.isLocallyClosed)
  obtain ⟨D', hD', hxD'⟩ := hB.cover x hxcl
  have hD'D : D' ≠ D := fun h => hxC (Or.inl (h ▸ hxD'))
  have hD'Ex : (⟨D', hD'⟩ : 𝒟) ∉ Ex := fun h => hxC (Or.inr (by
    simp only [Set.mem_iUnion]; exact ⟨⟨D', hD'⟩, h, hxD'⟩))
  have hD'cl : IsClosed (tSupp D') := isClosed_tSupp (hB.finite_nonempty D' hD').1
  obtain ⟨w', hw'⟩ := exists_comp (X := X) (closure ({z} : Set X) ∩ tSupp D')
    (isClosed_closure.inter hD'cl) ⟨x, hxZ, hxD'⟩
  have hw'D' : w' ∈ interComps D' z := hw'
  have hh : height w' = (s : ℕ∞) := hExh ⟨D', hD'⟩ hD'Ex s z hs hz hGP w' hw'D'
  have hw'sub : closure ({w'} : Set X) ⊆ closure ({z} : Set X) ∩ tSupp D' := hw'.1.2
  -- a point `u` of `closure w' ∩ V(σ)` of height `≥ s - 1`
  obtain ⟨u, huT, huV, huh⟩ : ∃ u ∈ closure ({w'} : Set X), u ∈ (I.support : Set X) ∧
      (s : ℕ∞) ≤ height u + 1 := by
    by_cases h' : w' ∈ (I.support : Set X)
    · exact ⟨w', subset_closure rfl, h', by rw [hh]; exact le_self_add⟩
    · obtain ⟨u₀, hu₀T, hu₀V⟩ := hE2 w' hh h'
      obtain ⟨u, hu⟩ := exists_comp (X := X) (closure ({w'} : Set X) ∩ (I.support : Set X))
        (isClosed_closure.inter I.support.isClosed) ⟨u₀, hu₀T, hu₀V⟩
      have huI : u ∈ CR.interCompsI I w' := hu
      have hhu := interCompsI_height (f := f) I (s - 1) w' (by rw [hh]; congr 1; omega) h'
        ⟨N, σ, rfl⟩ u huI
      have hmem := hu.1.2 (subset_closure rfl)
      refine ⟨u, hmem.1, hmem.2, ?_⟩
      rw [hhu]
      have : ((s - 1 : ℕ) : ℕ∞) + 1 = (s : ℕ∞) := by
        rw [← Nat.cast_succ]; congr 1; omega
      exact this.ge
  have huZ : u ∈ closure ({z} : Set X) := (hw'sub huT).1
  have huD' : u ∈ tSupp D' := (hw'sub huT).2
  have huD : u ∈ tSupp D := hS ⟨huZ, huV⟩
  have huB : u ∈ B := hB.inter_subset D hD D' hD' (Ne.symm hD'D) ⟨huD, huD'⟩
  have h2 := height_add_two_le B s z hz hzB u ⟨huZ, huB⟩
  -- `height u + 2 ≤ s + 1` and `s ≤ height u + 1`: so `height u + 1 = s`
  obtain ⟨nu, hnu⟩ := ENat.ne_top_iff_exists.1 (show height u ≠ ⊤ by
    intro h; rw [h] at h2; simp at h2)
  rw [← hnu] at h2 huh
  have h2' : nu + 2 ≤ s + 1 := by exact_mod_cast h2
  have huh' : s ≤ nu + 1 := by exact_mod_cast huh
  have hheq : height u + 1 = (s : ℕ∞) := by
    rw [← hnu]; exact_mod_cast (by omega : nu + 1 = s)
  exact hbσ u ⟨huZ, huB⟩ hheq huV


end KLOS.Lift6410.CS

end
