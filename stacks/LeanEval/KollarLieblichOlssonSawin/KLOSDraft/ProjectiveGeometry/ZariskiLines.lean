module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.ZariskiBasic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.Lines

set_option maxSynthPendingDepth 3

/-!
# Open sets of lines, sweeps, and genericity

`IsOpenLines L`, `projPoints`, `sweep` as in KLOS §2.1, and the genericity toolkit (KLOS blueprint
Z1–Z3): finite families of anchored line-conditions can be satisfied simultaneously.
-/

@[expose] public noncomputable section

universe u v

open Module

namespace KLOS

section Zariski

variable {k : Type u} {V : Type v} [Field k] [AddCommGroup V] [Module k V]

/-- A set `L` of (two-dimensional) subspaces of `V` is Zariski open if the set of linearly independent
pairs spanning a member of `L` is Zariski open in `V × V`. -/
def IsOpenLines (L : Set (Submodule k V)) : Prop :=
  IsZariskiOpen (k := k) {p : V × V | LinearIndependent k ![p.1, p.2] ∧ Submodule.span k {p.1, p.2} ∈ L}

/-- The points of `ℙ(V)` lying on the subspace `T`. -/
def projPoints (T : Submodule k V) : Set (Projectivization k V) := {p | p.submodule ≤ T}

/-- The sweep of a set of lines: the points lying on one of them. -/
def sweep (L : Set (Submodule k V)) : Set (Projectivization k V) := {p | ∃ l ∈ L, p.submodule ≤ l}

end Zariski

variable {k : Type u} {V : Type v} [Field k] [AddCommGroup V] [Module k V]

/-- A good pair: independent vectors spanning a line of `L`. -/
def GoodPair (L : Set (Submodule k V)) (u w : V) : Prop :=
  LI2 k u w ∧ Submodule.span k {u, w} ∈ L

lemma GoodPair.li2 {L : Set (Submodule k V)} {u w : V} (h : GoodPair L u w) : LI2 k u w := h.1

lemma GoodPair.symm {L : Set (Submodule k V)} {u w : V} (h : GoodPair L u w) : GoodPair L w u :=
  ⟨h.1.symm, by rw [Set.pair_comm]; exact h.2⟩

lemma goodPair_iff_mem {L : Set (Submodule k V)} {u w : V} :
    GoodPair L u w ↔ (u, w) ∈ {p : V × V | LinearIndependent k ![p.1, p.2] ∧
      Submodule.span k {p.1, p.2} ∈ L} := by
  simp only [GoodPair, Set.mem_setOf_eq, li2_iff_linearIndependent]

/-- Membership in `L` depends only on the span. -/
lemma GoodPair.congr_span {L : Set (Submodule k V)} {u w u' w' : V} (h : GoodPair L u w)
    (h' : LI2 k u' w') (hs : Submodule.span k {u', w'} = Submodule.span k {u, w}) :
    GoodPair L u' w' := ⟨h', hs ▸ h.2⟩

lemma GoodPair.smul_left {L : Set (Submodule k V)} {u w : V} (h : GoodPair L u w) {c : k}
    (hc : c ≠ 0) : GoodPair L (c • u) w := by
  refine ⟨?_, ?_⟩
  · intro a b hab
    have := h.1 (a * c) b (by rw [mul_smul]; exact hab)
    exact ⟨(mul_eq_zero.1 this.1).resolve_right hc, this.2⟩
  · have : Submodule.span k {c • u, w} = Submodule.span k {u, w} := by
      simp only [Submodule.span_insert, Submodule.span_singleton_smul_eq (Ne.isUnit hc)]
    rw [this]; exact h.2

lemma GoodPair.smul_right {L : Set (Submodule k V)} {u w : V} (h : GoodPair L u w) {c : k}
    (hc : c ≠ 0) : GoodPair L u (c • w) :=
  (h.symm.smul_left hc).symm

variable [FiniteDimensional k V]

lemma isZariskiOpen_goodPair {L : Set (Submodule k V)} (hL : IsOpenLines L) (p : V) (d : k)
    (c : V) : IsZariskiOpen (k := k) {z : V | GoodPair L p (d • z + c)} := by
  have := IsZariskiOpen.preimage_affine hL
    (LinearMap.prod (0 : V →ₗ[k] V) (d • LinearMap.id)) (p, c)
  convert this using 1
  ext z
  simp [goodPair_iff_mem]

lemma isZariskiOpen_goodPair' {L : Set (Submodule k V)} (hL : IsOpenLines L) (p : V) (d : k)
    (c : V) : IsZariskiOpen (k := k) {z : V | GoodPair L (d • z + c) p} := by
  have := isZariskiOpen_goodPair hL p d c
  convert this using 2
  ext z
  exact ⟨GoodPair.symm, GoodPair.symm⟩

lemma goodPair_nonempty {L : Set (Submodule k V)} {p w0 : V} (h : GoodPair L p w0) {d : k}
    (hd : d ≠ 0) (c : V) : ∃ z, GoodPair L p (d • z + c) :=
  ⟨d⁻¹ • (w0 - c), by rwa [smul_smul, mul_inv_cancel₀ hd, one_smul, sub_add_cancel]⟩

lemma isZariskiOpen_univ' : IsZariskiOpen (k := k) (Set.univ : Set V) := by
  refine ⟨_, Module.finBasis k V, {1}, ?_⟩
  ext x; simp

lemma isZariskiOpen_ne_zero (f : V →ₗ[k] k) : IsZariskiOpen (k := k) {v : V | f v ≠ 0} := by
  refine ⟨_, Module.finBasis k V, {(∑ i, MvPolynomial.C (f (Module.finBasis k V i)) *
    MvPolynomial.X i)}, ?_⟩
  ext v
  simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_not, Set.mem_singleton_iff,
    forall_eq, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  have : f v = ∑ i, (Module.finBasis k V).repr v i * f (Module.finBasis k V i) := by
    calc f v = f (∑ i, (Module.finBasis k V).repr v i • Module.finBasis k V i) := by
          rw [(Module.finBasis k V).sum_repr]
      _ = _ := by rw [map_sum]; simp [map_smul, smul_eq_mul]
  rw [this]
  simp only [mul_comm]

/-- Finitely many nonempty open sets have a common point. -/
theorem exists_mem_iInter_of_isZariskiOpen [Infinite k] {ι : Type*} (s : Finset ι)
    (U : ι → Set V) (hU : ∀ i ∈ s, IsZariskiOpen (k := k) (U i)) (hne : ∀ i ∈ s, (U i).Nonempty) :
    ∃ x : V, ∀ i ∈ s, x ∈ U i := by
  classical
  have key : IsZariskiOpen (k := k) {x | ∀ i ∈ s, x ∈ U i} ∧ {x | ∀ i ∈ s, x ∈ U i}.Nonempty := by
    induction s using Finset.induction_on with
    | empty => exact ⟨by simpa using isZariskiOpen_univ' (k := k) (V := V), ⟨0, by simp⟩⟩
    | insert a s ha ih =>
      obtain ⟨ih1, ih2⟩ := ih (fun i hi => hU i (Finset.mem_insert_of_mem hi))
        (fun i hi => hne i (Finset.mem_insert_of_mem hi))
      have hset : {x | ∀ i ∈ insert a s, x ∈ U i} = U a ∩ {x | ∀ i ∈ s, x ∈ U i} := by
        ext x; simp
      rw [hset]
      exact ⟨(hU a (Finset.mem_insert_self _ _)).inter ih1,
        IsZariskiOpen.nonempty_inter (hU a (Finset.mem_insert_self _ _)) ih1
          (hne a (Finset.mem_insert_self _ _)) ih2⟩
  obtain ⟨x, hx⟩ := key.2
  exact ⟨x, hx⟩

/-- A finite list of nonempty open sets has a common point. -/
theorem exists_mem_of_list [Infinite k] (l : List (Set V))
    (h : ∀ S ∈ l, IsZariskiOpen (k := k) S ∧ S.Nonempty) : ∃ x : V, ∀ S ∈ l, x ∈ S := by
  classical
  obtain ⟨x, hx⟩ := exists_mem_iInter_of_isZariskiOpen (k := k) (l.toFinset) (fun S => S)
    (fun S hS => (h S (List.mem_toFinset.1 hS)).1) (fun S hS => (h S (List.mem_toFinset.1 hS)).2)
  exact ⟨x, fun S hS => hx S (List.mem_toFinset.2 hS)⟩

/-- The set of `z` with `(p, d z + c)` good. -/
def Om (L : Set (Submodule k V)) (p : V) (d : k) (c : V) : Set V := {z | GoodPair L p (d • z + c)}

/-- The set of `z` with `(d z + c, p)` good. -/
def Om' (L : Set (Submodule k V)) (p : V) (d : k) (c : V) : Set V := {z | GoodPair L (d • z + c) p}

lemma Om_open {L : Set (Submodule k V)} (hL : IsOpenLines L) (p : V) (d : k) (c : V) :
    IsZariskiOpen (k := k) (Om L p d c) := isZariskiOpen_goodPair hL p d c

lemma Om'_open {L : Set (Submodule k V)} (hL : IsOpenLines L) (p : V) (d : k) (c : V) :
    IsZariskiOpen (k := k) (Om' L p d c) := isZariskiOpen_goodPair' hL p d c

lemma Om_nonempty {L : Set (Submodule k V)} {p y : V} (h : GoodPair L p y) {d : k} (hd : d ≠ 0)
    (c : V) : (Om L p d c).Nonempty := goodPair_nonempty h hd c

lemma Om'_nonempty {L : Set (Submodule k V)} {p y : V} (h : GoodPair L p y) {d : k} (hd : d ≠ 0)
    (c : V) : (Om' L p d c).Nonempty := by
  obtain ⟨z, hz⟩ := goodPair_nonempty h hd c
  exact ⟨z, hz.symm⟩

omit [FiniteDimensional k V] in
/-- A pair of vectors spanning the same line as a good pair is good. -/
lemma GoodPair.of_mem_span {L : Set (Submodule k V)} {u w x y : V} (h : GoodPair L u w)
    (hx : x ∈ Submodule.span k {u, w}) (hy : y ∈ Submodule.span k {u, w}) (hxy : LI2 k x y) :
    GoodPair L x y := by
  refine ⟨hxy, ?_⟩
  have hle : Submodule.span k {x, y} ≤ Submodule.span k {u, w} := by
    apply Submodule.span_le.2
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl <;> assumption
  haveI : FiniteDimensional k (Submodule.span k {u, w}) :=
    FiniteDimensional.span_of_finite k (Set.toFinite _)
  have := Submodule.eq_of_le_of_finrank_eq hle
    (by rw [finrank_span_pair hxy, finrank_span_pair h.1])
  rw [this]; exact h.2

omit [FiniteDimensional k V] in
/-- Every nonzero vector of a good line is part of a good pair. -/
lemma GoodPair.exists_partner {L : Set (Submodule k V)} {u w x : V} (h : GoodPair L u w)
    (hx : x ∈ Submodule.span k {u, w}) (hx0 : x ≠ 0) : ∃ y, GoodPair L x y := by
  obtain ⟨α, β, rfl⟩ := mem_span_pair_iff.1 hx
  by_cases hβ : β = 0
  · subst hβ
    have hα : α ≠ 0 := by rintro rfl; simp at hx0
    refine ⟨w, h.of_mem_span hx (Submodule.subset_span (by simp)) ?_⟩
    intro s t hst
    have := h.1 (s * α) t (by rw [← hst]; module)
    simp only [zero_smul, add_zero] at *
    exact ⟨(mul_eq_zero.1 this.1).resolve_right hα, this.2⟩
  · refine ⟨u, h.of_mem_span hx (Submodule.subset_span (by simp)) ?_⟩
    intro s t hst
    have := h.1 (s * α + t) (s * β) (by rw [← hst]; module)
    have hs : s = 0 := (mul_eq_zero.1 this.2).resolve_right hβ
    subst hs
    simp only [zero_mul, zero_add] at this
    exact ⟨rfl, this.1⟩

end KLOS

end
