module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.TrueMembers.Ext.ConicCP
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.TrueMembers.Ext.ConicBridge

set_option maxSynthPendingDepth 3

/-!
# `exists_conic_places` in the ambient-field language

`conic_places_ambient` is the statement of `KLOS.exists_conic_places` for an arbitrary field
`K ⊇ k` and subfield `F`, proved from the intrinsic `conic_places` (`ConicCP`) and the bridge from
order functions on `K` to normalized places on `F` (`ConicBridge`).
-/

@[expose] public noncomputable section

open KLOS.TrueMembers

namespace KLOS.ConicExt

universe u v

variable {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K] {F : IntermediateField k K}

/-- If `F = k(x, y)` is a conic inside `K`, then `↥F` is a conic function field. -/
theorem isConicField_of_rational
    (hrat : ∃ (a b : k) (x y : K), a ≠ 0 ∧ b ≠ 0 ∧ Transcendental k x ∧
      algebraMap k K a * x ^ 2 + algebraMap k K b * y ^ 2 = 1 ∧
      F = IntermediateField.adjoin k {x, y}) : IsConicField k F := by
  obtain ⟨a, b, x, y, ha, hb, hx, hrel, hF⟩ := hrat
  have hxF : x ∈ F := by rw [hF]; exact IntermediateField.subset_adjoin k _ (by simp)
  have hyF : y ∈ F := by rw [hF]; exact IntermediateField.subset_adjoin k _ (by simp)
  refine ⟨a, b, ⟨x, hxF⟩, ⟨y, hyF⟩, ha, hb, ?_, ?_, ?_⟩
  · intro hal
    exact hx ((isAlgebraic_algebraMap_iff (a := (⟨x, hxF⟩ : F)) Subtype.val_injective).2 hal)
  · apply Subtype.val_injective
    simpa using hrel
  · rw [eq_top_iff]
    intro z _
    have hz : (z : K) ∈ IntermediateField.adjoin k {x, y} := hF ▸ z.2
    have hmap : (IntermediateField.adjoin k ({⟨x, hxF⟩, ⟨y, hyF⟩} : Set F)).map F.val =
        IntermediateField.adjoin k {x, y} := by
      rw [IntermediateField.adjoin_map]
      congr 1
      ext t
      simp [eq_comm]
    rw [← hmap] at hz
    obtain ⟨s, hs, hsz⟩ := hz
    have : s = z := Subtype.val_injective hsz
    rw [← this]; exact hs


/-- If no normalized place of `F` with the ring of `v` sees `g'`, then `v g' = 0`. -/
theorem val_zero_of_forall {v : K → ℤ} (hv : IsOrd k v) {g' : F} (hg0 : g' ≠ 0)
    (H : ∀ w : F → ℤ, NPlace k w → rset w = rset (resF F v) → w g' = 0) : v (g' : K) = 0 := by
  by_cases hne : ringOf F v = (F : Set K)
  · exact (ringOf_eq_top_iff hv).1 hne g' g'.2 (fun h => hg0 (Subtype.ext h))
  · obtain ⟨w, e, hw, he, hr, hwv⟩ := exists_nplace_resF hv hne
    rw [hwv g' hg0, H w hw hr, mul_zero]

open Classical in
/-- **`exists_conic_places` in the ambient-field language.** -/
theorem conic_places_ambient [CharZero k] (h1 : Algebra.trdeg k F = 1)
    (hkK : ∀ a : K, IsAlgebraic k a → a ∈ Set.range (algebraMap k K))
    (hrat : ∃ (a b : k) (x y : K), a ≠ 0 ∧ b ≠ 0 ∧ Transcendental k x ∧
      algebraMap k K a * x ^ 2 + algebraMap k K b * y ^ 2 = 1 ∧
      F = IntermediateField.adjoin k {x, y}) :
    ∃ (𝒮 : Set (Set K)) (π : Set K → K), 𝒮.Infinite ∧
      (∀ R ∈ 𝒮, R ≠ (F : Set K) ∧ π R ∈ R ∧ π R ≠ 0 ∧
        ∀ g ∈ F, g ≠ 0 → ∃ n : ℤ, ∀ v : K → ℤ, IsOrd k v → ringOf F v = R →
          v g = n * v (π R)) ∧
      ∀ R₀ ∈ 𝒮,
        (∀ R ∈ 𝒮, R ≠ R₀ → ∃ g ∈ F, g ≠ 0 ∧ Transcendental k g ∧
          ∀ v : K → ℤ, IsOrd k v →
            (ringOf F v = R → v g = v (π R)) ∧ (ringOf F v = R₀ → v g = - v (π R₀)) ∧
            (ringOf F v ≠ R → ringOf F v ≠ R₀ → v g = 0)) ∧
        (∀ π' ∈ F, π' ≠ 0 → ∀ v₀ : K → ℤ, IsOrd k v₀ → v₀ π' = 1 →
          ringOf F v₀ ≠ (F : Set K) → ringOf F v₀ ≠ R₀ →
          ∃ m : ℕ, 1 ≤ m ∧ ∃ g ∈ F, g ≠ 0 ∧ ∀ v : K → ℤ, IsOrd k v →
            (ringOf F v = ringOf F v₀ → v g = v π') ∧
            (ringOf F v = R₀ → v g = - m * v (π R₀)) ∧
            (ringOf F v ≠ ringOf F v₀ → ringOf F v ≠ R₀ → v g = 0)) := by
  have hconic := isConicField_of_rational hrat
  have hk : ∀ a : F, IsAlgebraic k a → a ∈ Set.range (algebraMap k F) := by
    intro a ha
    have : IsAlgebraic k (a : K) :=
      (isAlgebraic_algebraMap_iff (a := a) Subtype.val_injective).2 ha
    obtain ⟨c, hc⟩ := hkK _ this
    exact ⟨c, Subtype.ext hc⟩
  obtain ⟨𝒮₀, hinf, hnp, hA, hB⟩ := conic_places hconic h1 hk
  have hpex : ∀ u : F → ℤ, ∃ p : F, NPlace k u → p ≠ 0 ∧ u p = 1 := by
    intro u
    by_cases hu : NPlace k u
    · obtain ⟨p, hp⟩ := hu.2.2
      exact ⟨p, fun _ => hp⟩
    · exact ⟨0, fun h => absurd h hu⟩
  choose p hp using hpex
  have hinj : Set.InjOn (Rset (F := F)) 𝒮₀ := by
    intro u hu u' hu' h
    exact eq_of_rset_eq (hnp u hu) (hnp u' hu') ((Rset_eq_iff u u').1 h)
  let π : Set K → K := fun R =>
    if h : ∃ u ∈ 𝒮₀, Rset u = R then ((p h.choose : F) : K) else 0
  have hπ : ∀ u ∈ 𝒮₀, π (Rset u) = (p u : K) := by
    intro u hu
    have h : ∃ u' ∈ 𝒮₀, Rset u' = Rset u := ⟨u, hu, rfl⟩
    simp only [π, dif_pos h]
    have := hinj h.choose_spec.1 hu h.choose_spec.2
    rw [this]
  have hT : ∀ u ∈ 𝒮₀, ∀ v : K → ℤ, IsOrd k v → ringOf F v = Rset u → ∀ g : F, g ≠ 0 →
      v (g : K) = v (p u : K) * u g := by
    intro u hu v hv hr g hg
    exact eq_mul_of_rset_eq (resF_isOrd (F := F) hv) (hnp u hu).1 (hp u (hnp u hu)).1
      (hp u (hnp u hu)).2 ((ringOf_eq_Rset_iff v u).1 hr) hg
  refine ⟨Rset '' 𝒮₀, π, hinf.image hinj, ?_, ?_⟩
  · rintro R ⟨u, hu, rfl⟩
    obtain ⟨hp0, hpu⟩ := hp u (hnp u hu)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      have hmem : (((p u : F) : K))⁻¹ ∈ (F : Set K) := F.inv_mem (p u).2
      rw [← h] at hmem
      obtain ⟨z, hz, hzv⟩ := hmem
      have hzp : z = (p u)⁻¹ := Subtype.ext (by simpa using hzv)
      have hzne : z ≠ 0 := by rw [hzp]; exact inv_ne_zero hp0
      have := hz.resolve_left hzne
      rw [hzp, (hnp u hu).1.inv hp0, hpu] at this
      omega
    · rw [hπ u hu]
      exact ⟨p u, Or.inr (by rw [hpu]; omega), rfl⟩
    · rw [hπ u hu]
      intro h
      exact hp0 (Subtype.ext h)
    · intro g hgF hg0
      refine ⟨u ⟨g, hgF⟩, fun v hv hr => ?_⟩
      rw [hπ u hu]
      have := hT u hu v hv hr ⟨g, hgF⟩ (fun h => hg0 (congrArg Subtype.val h))
      rw [this]; ring
  · rintro R₀ ⟨u₀, hu₀, rfl⟩
    refine ⟨?_, ?_⟩
    · rintro R ⟨u, hu, rfl⟩ hne
      have hne' : u ≠ u₀ := fun h => hne (h ▸ rfl)
      obtain ⟨g', hg0, hgt, hug, hu₀g, hrest⟩ := hA u hu u₀ hu₀ hne'
      refine ⟨(g' : K), g'.2, fun h => hg0 (Subtype.ext h), ?_, fun v hv => ⟨?_, ?_, ?_⟩⟩
      · intro hal
        exact hgt ((isAlgebraic_algebraMap_iff (a := g') Subtype.val_injective).1 hal)
      · intro hr
        rw [hπ u hu]
        have := hT u hu v hv hr g' hg0
        rw [hug] at this
        simpa using this
      · intro hr
        rw [hπ u₀ hu₀]
        have := hT u₀ hu₀ v hv hr g' hg0
        rw [hu₀g] at this
        simpa using this
      · intro hv1 hv2
        refine val_zero_of_forall hv hg0 fun w hw hwr => hrest w hw ?_ ?_
        · rintro rfl
          exact hv1 ((ringOf_eq_Rset_iff v w).2 hwr.symm)
        · rintro rfl
          exact hv2 ((ringOf_eq_Rset_iff v w).2 hwr.symm)
    · intro π' hπ'F hπ'0 v₀ hv₀ hv₀π' hF0 hR0
      obtain ⟨w₀, e, hw₀, he, hr0, hwv⟩ := exists_nplace_resF hv₀ hF0
      have hπ'0' : (⟨π', hπ'F⟩ : F) ≠ 0 := fun h => hπ'0 (congrArg Subtype.val h)
      have hev := hwv ⟨π', hπ'F⟩ hπ'0'
      rw [hv₀π'] at hev
      have he1 : e = 1 := Int.eq_one_of_mul_eq_one_right he.le hev.symm
      have hw₀π : w₀ ⟨π', hπ'F⟩ = 1 := by
        rw [he1, one_mul] at hev; exact hev.symm
      have hne : w₀ ≠ u₀ := by
        rintro rfl
        exact hR0 ((ringOf_eq_Rset_iff v₀ w₀).2 hr0.symm)
      obtain ⟨m, hm1, g', hg0, hw₀g, hu₀g, hrest⟩ := hB u₀ hu₀ w₀ hw₀ hne
      refine ⟨m, hm1, (g' : K), g'.2, fun h => hg0 (Subtype.ext h), fun v hv => ⟨?_, ?_, ?_⟩⟩
      · intro hr
        have hr' : rset (resF F v) = rset w₀ := by
          rw [ringOf_eq_ringOf_iff] at hr
          rw [hr, hr0]
        have := eq_mul_of_rset_eq (resF_isOrd (F := F) hv) hw₀.1 hπ'0' hw₀π hr' hg0
        have h2 : v (g' : K) = v π' * w₀ g' := this
        rw [h2, hw₀g]; ring
      · intro hr
        rw [hπ u₀ hu₀]
        have := hT u₀ hu₀ v hv hr g' hg0
        rw [hu₀g] at this
        rw [this]; ring
      · intro hv1 hv2
        refine val_zero_of_forall hv hg0 fun w hw hwr => hrest w hw ?_ ?_
        · rintro rfl
          exact hv1 ((ringOf_eq_ringOf_iff v v₀).2 (by rw [← hwr, hr0]))
        · rintro rfl
          exact hv2 ((ringOf_eq_Rset_iff v w).2 hwr.symm)

end KLOS.ConicExt

end
