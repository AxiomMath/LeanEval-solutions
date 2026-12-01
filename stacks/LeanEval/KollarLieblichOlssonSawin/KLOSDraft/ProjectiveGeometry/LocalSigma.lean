module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.LocalRing

set_option maxSynthPendingDepth 3

/-!
# The coordinate map of a good line is a ring homomorphism
-/

@[expose] public noncomputable section

universe u u' v v'

namespace KLOS

open Projectivization Module

variable {k₁ : Type u} {k₂ : Type u'} {V₁ : Type v} {V₂ : Type v'} [Field k₁] [Field k₂]
  [AddCommGroup V₁] [Module k₁ V₁] [AddCommGroup V₂] [Module k₂ V₂]
  {φ : Projectivization k₁ V₁ → Projectivization k₂ V₂} {L : Set (Submodule k₁ V₁)}

lemma GoodPair.cl {k : Type*} {V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {L : Set (Submodule k V)} {x x' y : V} (h : GoodPair L x y) (e : x' = x) : GoodPair L x' y :=
  e ▸ h

lemma GoodPair.cr {k : Type*} {V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {L : Set (Submodule k V)} {x y y' : V} (h : GoodPair L x y) (e : y' = y) : GoodPair L x y' :=
  e ▸ h

lemma exists_functional_good [FiniteDimensional k₁ V₁] (hdim : 3 ≤ finrank k₁ V₁) {u w : V₁}
    (g : GoodPair L u w) : ∃ f : V₁ →ₗ[k₁] k₁, f ≠ 0 ∧ f u = 0 ∧ f w = 0 := by
  have hlt : Submodule.span k₁ {u, w} < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro h
    have := finrank_span_pair g.1
    rw [h, finrank_top] at this
    omega
  obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  exact ⟨f, hf0, hf (Submodule.subset_span (by simp)), hf (Submodule.subset_span (by simp))⟩

lemma li3_of_functional {u w v : V₁} (g : GoodPair L u w) {f : V₁ →ₗ[k₁] k₁} (hu : f u = 0)
    (hw : f w = 0) (hv : f v ≠ 0) : LI3 k₁ u v w := by
  intro a b c h
  have h1 := congrArg f h
  simp only [map_add, map_smul, hu, hw, smul_eq_mul, mul_zero, zero_add, add_zero, map_zero] at h1
  have hb : b = 0 := (mul_eq_zero.1 h1).resolve_right hv
  subst hb
  simp only [zero_smul, add_zero] at h
  have := g.1 a c h
  exact ⟨this.1, rfl, this.2⟩

lemma nonempty_ne_zero {f : V₁ →ₗ[k₁] k₁} (hf : f ≠ 0) : {v : V₁ | f v ≠ 0}.Nonempty := by
  by_contra h
  apply hf
  ext v
  by_contra hv
  exact h ⟨v, hv⟩

lemma GoodPair.mem_left {u w : V₁} : u ∈ Submodule.span k₁ {u, w} := Submodule.subset_span (by simp)
lemma GoodPair.mem_right {u w : V₁} : w ∈ Submodule.span k₁ {u, w} := Submodule.subset_span (by simp)

lemma mem_span_comb (u w : V₁) (a b : k₁) : a • u + b • w ∈ Submodule.span k₁ {u, w} :=
  mem_span_pair_iff.2 ⟨a, b, rfl⟩

lemma sigma_one_good (D : LineData φ L) {u w : V₁} {u' w' : V₂} {σ : k₁ → k₂}
    (g : GoodPair L u w) (hu : Corr φ u u') (hw : Corr φ w w') (huw : Corr φ (u + w) (u' + w'))
    (hσ : ∀ a : k₁, Corr φ (a • u + w) (σ a • u' + w')) : σ 1 = 1 := by
  have h1 := hσ 1
  rw [one_smul] at h1
  exact Corr.unique_pair (p := u) (q := w) (hu.li2_of_inj D.inj hw g.1) h1 (by simpa using huw)

section
variable [Infinite k₁] [FiniteDimensional k₁ V₁]

/-- Additivity of the coordinate map of a good line. -/
theorem sigma_add_good (hdim : 3 ≤ finrank k₁ V₁) (hLo : IsOpenLines L) (D : LineData φ L)
    {u w : V₁} {u' w' : V₂} {σ : k₁ → k₂} (g : GoodPair L u w) (hu : Corr φ u u')
    (hw : Corr φ w w') (huw : Corr φ (u + w) (u' + w'))
    (hσ : ∀ a : k₁, Corr φ (a • u + w) (σ a • u' + w')) (a b : k₁) :
    σ (a + b) = σ a + σ b := by
  have hnz : ∀ α : k₁, α • u + w ≠ 0 := fun α h => by
    have := g.1 α 1 (by simpa using h); simp at this
  have hpart : ∀ α : k₁, ∃ y, GoodPair L (α • u + w) y := fun α =>
    g.exists_partner (by simpa using mem_span_comb u w α 1) (hnz α)
  obtain ⟨f, hf0, hfu, hfw⟩ := exists_functional_good hdim g
  have p1 := hpart 1
  have p2 := hpart b
  have p3 := hpart a
  have p4 := hpart (a + b)
  obtain ⟨y1, hy1⟩ := p1
  obtain ⟨y2, hy2⟩ := p2
  obtain ⟨y3, hy3⟩ := p3
  obtain ⟨y4, hy4⟩ := p4
  let sets : List (Set V₁) :=
    [Om L u 1 0, Om' L w 1 u, Om L ((1 : k₁) • u + w) 1 0, Om' L u 1 (u + w), Om' L w 1 0,
     Om' L u 1 w, Om' L (b • u + w) 1 0, Om' L (a • u + w) 1 w,
     Om L ((a + b) • u + w) 1 (-(a • u)), {z | f z ≠ 0}]
  obtain ⟨v, hv⟩ := exists_mem_of_list (k := k₁) sets (by
    intro S hS
    simp only [sets, List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Om_open hLo _ _ _, Om_nonempty g one_ne_zero _⟩
    · exact ⟨Om'_open hLo _ _ _, Om'_nonempty g.symm one_ne_zero _⟩
    · exact ⟨Om_open hLo _ _ _, Om_nonempty hy1 one_ne_zero _⟩
    · exact ⟨Om'_open hLo _ _ _, Om'_nonempty g one_ne_zero _⟩
    · exact ⟨Om'_open hLo _ _ _, Om'_nonempty g.symm one_ne_zero _⟩
    · exact ⟨Om'_open hLo _ _ _, Om'_nonempty g one_ne_zero _⟩
    · exact ⟨Om'_open hLo _ _ _, Om'_nonempty hy2 one_ne_zero _⟩
    · exact ⟨Om'_open hLo _ _ _, Om'_nonempty hy3 one_ne_zero _⟩
    · exact ⟨Om_open hLo _ _ _, Om_nonempty hy4 one_ne_zero _⟩
    · exact ⟨isZariskiOpen_ne_zero f, nonempty_ne_zero hf0⟩)
  have m1 : v ∈ Om L u 1 0 := hv _ (by simp [sets])
  have m2 : v ∈ Om' L w 1 u := hv _ (by simp [sets])
  have m3 : v ∈ Om L ((1 : k₁) • u + w) 1 0 := hv _ (by simp [sets])
  have m4 : v ∈ Om' L u 1 (u + w) := hv _ (by simp [sets])
  have m5 : v ∈ Om' L w 1 0 := hv _ (by simp [sets])
  have m6 : v ∈ Om' L u 1 w := hv _ (by simp [sets])
  have m7 : v ∈ Om' L (b • u + w) 1 0 := hv _ (by simp [sets])
  have m8 : v ∈ Om' L (a • u + w) 1 w := hv _ (by simp [sets])
  have m9 : v ∈ Om L ((a + b) • u + w) 1 (-(a • u)) := hv _ (by simp [sets])
  have m10' : v ∈ {z | f z ≠ 0} := hv _ (by simp [sets])
  have m10 : f v ≠ 0 := m10'
  have li : LI3 k₁ u v w := li3_of_functional g hfu hfw m10
  have gUV : GoodPair L u v := m1.cr (by module)
  have g1 : GoodPair L (u + v) w := m2.cl (by module)
  have g2 : GoodPair L (u + w) v := m3.cl (by module) |>.cr (by module)
  have g3 : GoodPair L (u + v + w) u := m4.cl (by module)
  have g4 : GoodPair L v w := m5.cl (by module)
  obtain ⟨v', F⟩ := LFrame.exists_of_hub D hu hw huw li g gUV g1 g2 g3 g4
  refine F.sigma_add D hσ a b (m6.cl (by module)) (m7.cl (by module)) (m8.cl (by module)) gUV ?_ g
  have hL2 : LI2 k₁ (b • u + v + w) (v - a • u) :=
    li.li2_of b 1 1 (-a) 1 0 (by module) (by module) (by norm_num)
  have m9' : GoodPair L ((a + b) • u + w) (v - a • u) := m9.cr (by module)
  refine m9'.of_mem_span (x := b • u + v + w) (y := v - a • u) ?_ ?_ hL2
  · exact mem_span_pair_iff.2 ⟨1, 1, by module⟩
  · exact mem_span_pair_iff.2 ⟨0, 1, by module⟩

/-- Multiplicativity of the coordinate map of a good line. -/
theorem sigma_mul_good (hdim : 3 ≤ finrank k₁ V₁) (hLo : IsOpenLines L) (D : LineData φ L)
    {u w : V₁} {u' w' : V₂} {σ : k₁ → k₂} (g : GoodPair L u w) (hu : Corr φ u u')
    (hw : Corr φ w w') (huw : Corr φ (u + w) (u' + w'))
    (hσ : ∀ a : k₁, Corr φ (a • u + w) (σ a • u' + w')) (a b : k₁) :
    σ (a * b) = σ a * σ b := by
  by_cases ha0 : a = 0
  · subst ha0
    have h0 : σ 0 = 0 := by
      have := sigma_add_good hdim hLo D g hu hw huw hσ 0 0
      simpa using this
    simp [h0]
  have hnz : ∀ α : k₁, α • u + w ≠ 0 := fun α h => by
    have := g.1 α 1 (by simpa using h); simp at this
  have hpart : ∀ α : k₁, ∃ y, GoodPair L (α • u + w) y := fun α =>
    g.exists_partner (by simpa using mem_span_comb u w α 1) (hnz α)
  obtain ⟨f, hf0, hfu, hfw⟩ := exists_functional_good hdim g
  obtain ⟨y1, hy1⟩ := hpart 1
  obtain ⟨y2, hy2⟩ := hpart b
  obtain ⟨y3, hy3⟩ := hpart a
  obtain ⟨y4, hy4⟩ := hpart (a * b)
  let sets : List (Set V₁) :=
    [Om L u 1 0, Om' L w 1 u, Om L ((1 : k₁) • u + w) 1 0, Om' L u 1 (u + w), Om' L w 1 0,
     Om' L u 1 w, Om' L (b • u + w) 1 0, Om' L ((1 : k₁) • u + w) 1 0,
     Om' L (a • u + w) 1 (u + w), Om L ((a * b) • u + w) a ((a - 1) • w), {z | f z ≠ 0}]
  obtain ⟨v, hv⟩ := exists_mem_of_list (k := k₁) sets (by
    intro S hS
    simp only [sets, List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Om_open hLo _ _ _, Om_nonempty g one_ne_zero _⟩
    · exact ⟨Om'_open hLo _ _ _, Om'_nonempty g.symm one_ne_zero _⟩
    · exact ⟨Om_open hLo _ _ _, Om_nonempty hy1 one_ne_zero _⟩
    · exact ⟨Om'_open hLo _ _ _, Om'_nonempty g one_ne_zero _⟩
    · exact ⟨Om'_open hLo _ _ _, Om'_nonempty g.symm one_ne_zero _⟩
    · exact ⟨Om'_open hLo _ _ _, Om'_nonempty g one_ne_zero _⟩
    · exact ⟨Om'_open hLo _ _ _, Om'_nonempty hy2 one_ne_zero _⟩
    · exact ⟨Om'_open hLo _ _ _, Om'_nonempty hy1 one_ne_zero _⟩
    · exact ⟨Om'_open hLo _ _ _, Om'_nonempty hy3 one_ne_zero _⟩
    · exact ⟨Om_open hLo _ _ _, Om_nonempty hy4 ha0 _⟩
    · exact ⟨isZariskiOpen_ne_zero f, nonempty_ne_zero hf0⟩)
  have m1 : v ∈ Om L u 1 0 := hv _ (by simp [sets])
  have m2 : v ∈ Om' L w 1 u := hv _ (by simp [sets])
  have m3 : v ∈ Om L ((1 : k₁) • u + w) 1 0 := hv _ (by simp [sets])
  have m4 : v ∈ Om' L u 1 (u + w) := hv _ (by simp [sets])
  have m5 : v ∈ Om' L w 1 0 := hv _ (by simp [sets])
  have m6 : v ∈ Om' L u 1 w := hv _ (by simp [sets])
  have m7 : v ∈ Om' L (b • u + w) 1 0 := hv _ (by simp [sets])
  have m8 : v ∈ Om' L ((1 : k₁) • u + w) 1 0 := hv _ (by simp [sets])
  have m9 : v ∈ Om' L (a • u + w) 1 (u + w) := hv _ (by simp [sets])
  have m10 : v ∈ Om L ((a * b) • u + w) a ((a - 1) • w) := hv _ (by simp [sets])
  have m11' : v ∈ {z | f z ≠ 0} := hv _ (by simp [sets])
  have m11 : f v ≠ 0 := m11'
  have li : LI3 k₁ u v w := li3_of_functional g hfu hfw m11
  have gUV : GoodPair L u v := m1.cr (by module)
  have g1 : GoodPair L (u + v) w := m2.cl (by module)
  have g2 : GoodPair L (u + w) v := m3.cl (by module) |>.cr (by module)
  have g3 : GoodPair L (u + v + w) u := m4.cl (by module)
  have g4 : GoodPair L v w := m5.cl (by module)
  obtain ⟨v', F⟩ := LFrame.exists_of_hub D hu hw huw li g gUV g1 g2 g3 g4
  have hL2 : LI2 k₁ (b • u + v + w) (a • v + (a - 1) • w) :=
    li.li2_of b 1 1 0 a (a - 1) (by module) (by module) (by ring_nf; simp)
  have g5 : GoodPair L (b • u + v + w) (a • v + (a - 1) • w) := by
    have this : GoodPair L ((a * b) • u + w) (a • v + (a - 1) • w) := m10
    refine this.of_mem_span (x := b • u + v + w) (y := a • v + (a - 1) • w) ?_ ?_ hL2
    · refine mem_span_pair_iff.2 ⟨a⁻¹, a⁻¹, ?_⟩
      match_scalars <;> field_simp <;> ring
    · exact mem_span_pair_iff.2 ⟨0, 1, by module⟩
  exact F.sigma_mul D hσ a b (m6.cl (by module)) (m7.cl (by module))
    (fun _ => ⟨m6.cl (by module), m8.cl (by module), m9.cl (by module), m5.cl (by module)⟩) g5 g

end

end KLOS

end
