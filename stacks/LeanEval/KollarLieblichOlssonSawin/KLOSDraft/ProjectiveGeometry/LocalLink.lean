module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.LocalSigma
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.Transfer

set_option maxSynthPendingDepth 3

/-!
# Independence of the coordinate map from the line

For a good pair `(u, w)` we have the coordinate function `s` with `φ [a u + w] = [s a u' + w']`.
Two good pairs sharing a vector have the same coordinate function (transfer through a generic
auxiliary vector); with swapping and an auxiliary line this gives one global `σ`.
-/

@[expose] public noncomputable section

universe u u' v v'

namespace KLOS

open Projectivization Module

variable {k₁ : Type u} {k₂ : Type u'} {V₁ : Type v} {V₂ : Type v'} [Field k₁] [Field k₂]
  [AddCommGroup V₁] [Module k₁ V₁] [AddCommGroup V₂] [Module k₂ V₂]
  {φ : Projectivization k₁ V₁ → Projectivization k₂ V₂} {L : Set (Submodule k₁ V₁)}

/-- `s` is the coordinate function of the good pair `(u, w)` with respect to the images
`u', w'`. -/
def SpecOn (φ : Projectivization k₁ V₁ → Projectivization k₂ V₂) (u w : V₁) (u' w' : V₂)
    (s : k₁ → k₂) : Prop :=
  Corr φ u u' ∧ Corr φ w w' ∧ Corr φ (u + w) (u' + w') ∧
    ∀ a : k₁, Corr φ (a • u + w) (s a • u' + w')

/-- The open conditions on an auxiliary vector `z` for the frame `(u, z, w)`. -/
def frameSets (L : Set (Submodule k₁ V₁)) (u w : V₁) (a : k₁) (f : V₁ →ₗ[k₁] k₁) :
    List (Set V₁) :=
  [Om L u 1 0, Om' L w 1 u, Om L (u + w) 1 0, Om' L u 1 (u + w), Om' L w 1 0,
   Om' L (u + w) 1 u, Om L (a • u + w) 1 (-w), {z | f z ≠ 0}]

section
variable [Infinite k₁] [FiniteDimensional k₁ V₁]

lemma frameSets_ok (hLo : IsOpenLines L) {u w : V₁} (g : GoodPair L u w) (a : k₁)
    {f : V₁ →ₗ[k₁] k₁} (hf0 : f ≠ 0) :
    ∀ S ∈ frameSets L u w a f, IsZariskiOpen (k := k₁) S ∧ S.Nonempty := by
  have hnz : ∀ α : k₁, α • u + w ≠ 0 := fun α h => by
    have := g.1 α 1 (by simpa using h); simp at this
  have hpart : ∀ α : k₁, ∃ y, GoodPair L (α • u + w) y := fun α =>
    g.exists_partner (by simpa using mem_span_comb u w α 1) (hnz α)
  obtain ⟨y1, hy1⟩ := hpart 1
  obtain ⟨y2, hy2⟩ := hpart a
  intro S hS
  simp only [frameSets, List.mem_cons, List.not_mem_nil, or_false] at hS
  have hy1' : GoodPair L (u + w) y1 := by simpa using hy1
  rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨Om_open hLo _ _ _, Om_nonempty g one_ne_zero _⟩
  · exact ⟨Om'_open hLo _ _ _, Om'_nonempty g.symm one_ne_zero _⟩
  · exact ⟨Om_open hLo _ _ _, Om_nonempty hy1' one_ne_zero _⟩
  · exact ⟨Om'_open hLo _ _ _, Om'_nonempty g one_ne_zero _⟩
  · exact ⟨Om'_open hLo _ _ _, Om'_nonempty g.symm one_ne_zero _⟩
  · exact ⟨Om'_open hLo _ _ _, Om'_nonempty hy1' one_ne_zero _⟩
  · exact ⟨Om_open hLo _ _ _, Om_nonempty hy2 one_ne_zero _⟩
  · exact ⟨isZariskiOpen_ne_zero f, nonempty_ne_zero hf0⟩

/-- Transfer of the coordinate function along a generic auxiliary vector. -/
lemma transfer_of_generic (D : LineData φ L) {u w : V₁} {u' w' : V₂} {s : k₁ → k₂}
    (g : GoodPair L u w) (hs : SpecOn φ u w u' w' s) (a : k₁) {f : V₁ →ₗ[k₁] k₁}
    (hfu : f u = 0) (hfw : f w = 0) {z : V₁} {z' : V₂}
    (hz : ∀ S ∈ frameSets L u w a f, z ∈ S) (hz1 : Corr φ z z')
    (hz2 : Corr φ (u + z) (u' + z')) : Corr φ (a • u + z) (s a • u' + z') := by
  obtain ⟨hu, hw, huw, hσ⟩ := hs
  have m1 : z ∈ Om L u 1 0 := hz _ (by simp [frameSets])
  have m2 : z ∈ Om' L w 1 u := hz _ (by simp [frameSets])
  have m3 : z ∈ Om L (u + w) 1 0 := hz _ (by simp [frameSets])
  have m4 : z ∈ Om' L u 1 (u + w) := hz _ (by simp [frameSets])
  have m5 : z ∈ Om' L w 1 0 := hz _ (by simp [frameSets])
  have m6 : z ∈ Om' L (u + w) 1 u := hz _ (by simp [frameSets])
  have m7 : z ∈ Om L (a • u + w) 1 (-w) := hz _ (by simp [frameSets])
  have m8' : z ∈ {z | f z ≠ 0} := hz _ (by simp [frameSets])
  have m8 : f z ≠ 0 := m8'
  have li : LI3 k₁ u z w := li3_of_functional g hfu hfw m8
  have gUZ : GoodPair L u z := m1.cr (by module)
  have g1 : GoodPair L (u + z) w := m2.cl (by module)
  have g2 : GoodPair L (u + w) z := m3.cr (by module)
  have g3 : GoodPair L (u + z + w) u := m4.cl (by module)
  have g4 : GoodPair L z w := m5.cl (by module)
  have F := LFrame.of_hub D hu hz1 hw hz2 huw li g g1 g2 g3 g4
  exact F.transfer D hσ a (m6.cl (by module)) g4 (m7.cr (by module)) gUZ

/-- Two good pairs sharing the first vector have the same coordinate function. -/
theorem spec_link (hdim : 3 ≤ finrank k₁ V₁) (hLo : IsOpenLines L) (D : LineData φ L)
    {u w v : V₁} {u' w' v' : V₂} {s t : k₁ → k₂} (g : GoodPair L u w) (g' : GoodPair L u v)
    (hs : SpecOn φ u w u' w' s) (ht : SpecOn φ u v u' v' t) : s = t := by
  funext a
  obtain ⟨f1, hf1, hfu1, hfw1⟩ := exists_functional_good hdim g
  obtain ⟨f2, hf2, hfu2, hfw2⟩ := exists_functional_good hdim g'
  obtain ⟨z, hz⟩ := exists_mem_of_list (k := k₁) (frameSets L u w a f1 ++ frameSets L u v a f2)
    (by
      intro S hS
      rcases List.mem_append.1 hS with h | h
      · exact frameSets_ok hLo g a hf1 S h
      · exact frameSets_ok hLo g' a hf2 S h)
  have hz1 : ∀ S ∈ frameSets L u w a f1, z ∈ S := fun S h => hz S (List.mem_append_left _ h)
  have hz2 : ∀ S ∈ frameSets L u v a f2, z ∈ S := fun S h => hz S (List.mem_append_right _ h)
  have m1 : z ∈ Om L u 1 0 := hz1 _ (by simp [frameSets])
  have gUZ : GoodPair L u z := m1.cr (by module)
  obtain ⟨z', hzz', huz⟩ := D.exists_hub_image hs.1 gUZ
  have e1 := transfer_of_generic D g hs a hfu1 hfw1 hz1 hzz' huz
  have e2 := transfer_of_generic D g' ht a hfu2 hfw2 hz2 hzz' huz
  have hli : LI2 k₂ u' z' := hs.1.li2_of_inj D.inj hzz' gUZ.1
  exact Corr.unique_pair (p := u) (q := z) hli e1 e2

end

lemma exists_spec (D : LineData φ L) {u w : V₁} (g : GoodPair L u w) :
    ∃ u' w' s, SpecOn φ u w u' w' s := by
  have hu0 : u ≠ 0 := g.1.ne_zero_left
  obtain ⟨u', hu'⟩ : ∃ u', Corr φ u u' :=
    ⟨(φ (Projectivization.mk k₁ u hu0)).rep, hu0, rep_nonzero _, (mk_rep _).symm⟩
  obtain ⟨w', hw', huw⟩ := D.exists_hub_image hu' g
  have hex : ∀ a : k₁, ∃ s : k₂, Corr φ (a • u + w) (s • u' + w') := by
    intro a
    have hx : a • u + w ≠ 0 := fun h => by
      have := g.1 a 1 (by simpa using h); simp at this
    obtain ⟨α, β, hc, -, hβ⟩ := D.linePar (x := a • u + w) g hu' hw' hx (a := a) (b := 1)
      (by module)
    have hβ' := hβ one_ne_zero
    refine ⟨β⁻¹ * α, ?_⟩
    have := hc.smul_right (inv_ne_zero hβ')
    rwa [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hβ', one_smul] at this
  choose s hs using hex
  exact ⟨u', w', s, hu', hw', huw, hs⟩

lemma SpecOn.rescale {u w : V₁} {u' w' : V₂} {s : k₁ → k₂} (h : SpecOn φ u w u' w' s) {c : k₂}
    (hc : c ≠ 0) : SpecOn φ u w (c • u') (c • w') s := by
  obtain ⟨hu, hw, huw, hs⟩ := h
  refine ⟨hu.smul_right hc, hw.smul_right hc, ?_, fun a => ?_⟩
  · have := huw.smul_right hc
    rwa [smul_add] at this
  · have := (hs a).smul_right hc
    have e : c • (s a • u' + w') = s a • c • u' + c • w' := by module
    rwa [e] at this

lemma SpecOn.normalize_left {u w : V₁} {u1 w1 u2 : V₂} {s : k₁ → k₂}
    (h : SpecOn φ u w u1 w1 s) (hu : Corr φ u u2) : ∃ w2, SpecOn φ u w u2 w2 s := by
  obtain ⟨c, hc, hcu⟩ := hu.eq_smul h.1
  exact ⟨c • w1, hcu ▸ h.rescale hc⟩

lemma SpecOn.exists_ringHom [Infinite k₁] [FiniteDimensional k₁ V₁] (hdim : 3 ≤ finrank k₁ V₁)
    (hLo : IsOpenLines L) (D : LineData φ L) {u w : V₁} {u' w' : V₂} {s : k₁ → k₂}
    (g : GoodPair L u w) (h : SpecOn φ u w u' w' s) : ∃ ρ : k₁ →+* k₂, ∀ a, ρ a = s a := by
  obtain ⟨hu, hw, huw, hs⟩ := h
  have hadd := sigma_add_good hdim hLo D g hu hw huw hs
  have hmul := sigma_mul_good hdim hLo D g hu hw huw hs
  have hone := sigma_one_good D g hu hw huw hs
  exact ⟨{ toFun := s
           map_one' := hone
           map_mul' := hmul
           map_zero' := by simpa using hadd 0 0
           map_add' := hadd }, fun _ => rfl⟩

lemma SpecOn.swap {u w : V₁} {u' w' : V₂} {s : k₁ → k₂} (h : SpecOn φ u w u' w' s)
    (ρ : k₁ →+* k₂) (hρ : ∀ a, ρ a = s a) : SpecOn φ w u w' u' s := by
  obtain ⟨hu, hw, huw, hs⟩ := h
  refine ⟨hw, hu, by rw [add_comm w u, add_comm w' u']; exact huw, fun a => ?_⟩
  have := Corr.swap_coord hu ρ (fun a => by rw [hρ]; exact hs a) a
  rwa [hρ] at this

section
variable [Infinite k₁] [FiniteDimensional k₁ V₁]

lemma exists_common_partner (hLo : IsOpenLines L) {u1 w1 u2 w2 : V₁} (g1 : GoodPair L u1 w1)
    (g2 : GoodPair L u2 w2) : ∃ r, GoodPair L u1 r ∧ GoodPair L u2 r := by
  obtain ⟨r, hr⟩ := exists_mem_of_list (k := k₁) [Om L u1 1 0, Om L u2 1 0] (by
    intro S hS
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl
    · exact ⟨Om_open hLo _ _ _, Om_nonempty g1 one_ne_zero _⟩
    · exact ⟨Om_open hLo _ _ _, Om_nonempty g2 one_ne_zero _⟩)
  have m1 : r ∈ Om L u1 1 0 := hr _ (by simp)
  have m2 : r ∈ Om L u2 1 0 := hr _ (by simp)
  exact ⟨r, m1.cr (by module), m2.cr (by module)⟩

/-- The coordinate function of a good pair does not depend on the pair. -/
theorem spec_unique (hdim : 3 ≤ finrank k₁ V₁) (hLo : IsOpenLines L) (D : LineData φ L)
    {u1 w1 u2 w2 : V₁} {a1 b1 a2 b2 : V₂} {s1 s2 : k₁ → k₂}
    (g1 : GoodPair L u1 w1) (g2 : GoodPair L u2 w2)
    (h1 : SpecOn φ u1 w1 a1 b1 s1) (h2 : SpecOn φ u2 w2 a2 b2 s2) : s1 = s2 := by
  obtain ⟨r, hr1, hr2⟩ := exists_common_partner hLo g1 g2
  -- (u1, r)
  obtain ⟨c1, d1, t1, ht1⟩ := exists_spec D hr1
  obtain ⟨d1', ht1'⟩ := ht1.normalize_left h1.1
  have e1 : s1 = t1 := spec_link hdim hLo D g1 hr1 h1 ht1'
  obtain ⟨ρ1, hρ1⟩ := ht1'.exists_ringHom hdim hLo D hr1
  have ht1s := ht1'.swap ρ1 hρ1
  -- (r, u2)
  obtain ⟨c2, d2, t2, ht2⟩ := exists_spec D hr2.symm
  obtain ⟨d2', ht2'⟩ := ht2.normalize_left ht1s.1
  have e2 : t1 = t2 := spec_link hdim hLo D hr1.symm hr2.symm ht1s ht2'
  obtain ⟨ρ2, hρ2⟩ := ht2'.exists_ringHom hdim hLo D hr2.symm
  have ht2s := ht2'.swap ρ2 hρ2
  obtain ⟨b2', h2'⟩ := h2.normalize_left ht2s.1
  have e3 : t2 = s2 := spec_link hdim hLo D hr2 g2 ht2s h2'
  rw [e1, e2, e3]

/-- The global coordinate field homomorphism. -/
theorem exists_global_ringHom (hdim : 3 ≤ finrank k₁ V₁) (hLo : IsOpenLines L)
    (D : LineData φ L) {u0 w0 : V₁} (g0 : GoodPair L u0 w0) :
    ∃ ρ : k₁ →+* k₂, ∀ {u w : V₁}, GoodPair L u w → ∃ u' w', SpecOn φ u w u' w' ρ := by
  obtain ⟨a0, b0, s0, h0⟩ := exists_spec D g0
  obtain ⟨ρ, hρ⟩ := h0.exists_ringHom hdim hLo D g0
  refine ⟨ρ, fun {u w} g => ?_⟩
  obtain ⟨a, b, s, h⟩ := exists_spec D g
  have : s = s0 := spec_unique hdim hLo D g g0 h h0
  subst this
  exact ⟨a, b, by
    have : (ρ : k₁ → k₂) = s := funext hρ
    rw [this]; exact h⟩

/-- Surjectivity of the coordinate map. -/
theorem spec_surjective (D : LineData φ L) {u w : V₁} {u' w' : V₂} {s : k₁ → k₂}
    (g : GoodPair L u w) (h : SpecOn φ u w u' w' s) : Function.Surjective s := by
  obtain ⟨hu, hw, huw, hs⟩ := h
  have hli : LI2 k₂ u' w' := hu.li2_of_inj D.inj hw g.1
  intro y
  have hy : y • u' + w' ≠ 0 := fun h0 => by
    have := hli y 1 (by rw [one_smul]; exact h0); simp at this
  obtain ⟨x, hx, hxm⟩ := D.backward g hu hw hy (mem_span_pair_iff.2 ⟨y, 1, by module⟩)
  obtain ⟨α, β, hxab⟩ := mem_span_pair_iff.1 hxm
  have hβ : β ≠ 0 := by
    rintro rfl
    simp only [zero_smul, add_zero] at hxab
    have hα : α ≠ 0 := by
      rintro rfl; simp at hxab; exact hx.ne_left hxab
    have h1 : Corr φ x u' := by
      rw [hxab]; exact hu.smul_left hα
    obtain ⟨c, hc, hce⟩ := hx.eq_smul h1
    have := hli (y - c) 1 (by
      rw [sub_smul, one_smul]
      calc y • u' - c • u' + w' = (y • u' + w') - c • u' := by abel
        _ = 0 := by rw [hce]; exact sub_self _)
    simp at this
  have hx2 : Corr φ ((α / β) • u + w) (y • u' + w') := by
    have := hx.smul_left (inv_ne_zero hβ)
    have e : β⁻¹ • x = (α / β) • u + w := by
      rw [hxab]; match_scalars <;> field_simp
    rwa [e] at this
  exact ⟨α / β, (Corr.unique_pair (p := u) (q := w) hli (hs _) hx2)⟩

end

end KLOS

end
