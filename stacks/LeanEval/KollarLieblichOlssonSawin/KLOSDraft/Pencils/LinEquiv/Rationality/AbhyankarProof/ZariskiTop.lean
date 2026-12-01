module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.AbhyankarProof.Zariski

set_option maxSynthPendingDepth 3

/-!
# Zariski's theorem (assembly, node D): proved from the nodes A1, B, C

`residueField_ruled`: a discrete valuation ring `W` dominating a two-dimensional regular local subring
`S ⊆ K` such that some `t ∈ W` has residue transcendental over the image of `κ(S)` has residue field
`κ(W)` ruled over a field algebraic over the image of `κ(S)`.
-/

@[expose] public noncomputable section

universe u v

namespace KLOS.Abh

open IsLocalRing

variable {K : Type v} [Field K]

/-- Transitivity of algebraicity for nested subfields. -/
theorem isAlgebraic_trans_subfield {N : Type*} [Field N] {B A : Subfield N} (hBA : B ≤ A)
    (h : ∀ a ∈ A, IsAlgebraic B a) {z : N} (hz : IsAlgebraic A z) : IsAlgebraic B z := by
  letI : Algebra B A := (Subfield.inclusion hBA).toAlgebra
  haveI : IsScalarTower B A N := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.IsAlgebraic B A := ⟨fun a => by
    have := h a a.2
    exact (isAlgebraic_algebraMap_iff (R := B) (S := A) (A := N) (a := a)
      Subtype.val_injective).mp this⟩
  exact hz.restrictScalars B

theorem exists_fin_gen {S : Type*} [CommRing S] [IsNoetherianRing S] (I : Ideal S) :
    ∃ s : Finset S, Submodule.span S (s : Set S) = I ∧ s.card = I.spanFinrank := by
  have hne : Nonempty {s : Finset S // Submodule.span S (s : Set S) = I} := by
    obtain ⟨s, hs⟩ := (IsNoetherian.noetherian I)
    exact ⟨⟨s, hs⟩⟩
  rw [Submodule.spanFinrank_eq_iInf, ← sInf_range]
  obtain ⟨⟨s, hs⟩, h⟩ := Nat.sInf_mem (Set.range_nonempty
    (fun s : {s : Finset S // Submodule.span S (s : Set S) = I} => s.1.card))
  exact ⟨s, hs, h⟩

/-- A two-dimensional regular local ring has a regular system of parameters of two nonzero elements. -/
theorem exists_two_params {S : Type*} [CommRing S] [IsLocalRing S] [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 2) :
    ∃ a b : S, a ≠ 0 ∧ b ≠ 0 ∧ maximalIdeal S = Ideal.span {a, b} := by
  classical
  have h := IsRegularLocalRing.spanFinrank_maximalIdeal (R := S)
  rw [hdim] at h
  have h2 : (maximalIdeal S).spanFinrank = 2 := by exact_mod_cast h
  obtain ⟨s, hs, hc⟩ := exists_fin_gen (maximalIdeal S)
  rw [h2] at hc
  obtain ⟨a, b, hab, hsab⟩ := Finset.card_eq_two.mp hc
  subst hsab
  have hm : maximalIdeal S = Ideal.span {a, b} := by
    rw [← hs]; simp [Ideal.span]
  have hle : ∀ c : S, maximalIdeal S = Ideal.span {c} → False := by
    intro c hc
    have : (maximalIdeal S).spanFinrank ≤ 1 := by
      have := Submodule.spanFinrank_span_le_ncard_of_finite (R := S) (s := ({c} : Set S))
        (Set.finite_singleton c)
      rw [hc]; simpa using this
    omega
  refine ⟨a, b, ?_, ?_, hm⟩
  · rintro rfl
    exact hle b (by rw [hm]; simp)
  · rintro rfl
    exact hle a (by rw [hm]; simp)

/-- Build a germ from the bare data. -/
def QGerm.ofData {W : ValuationSubring K} (S : Subring K) [IsLocalRing S] [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 2) (hfrac : ∀ z : K, ∃ a b : S, b ≠ 0 ∧ z * (b : K) = a)
    (hd : Dominated S W) (x y : S) (hx : (x : K) ≠ 0) (hspan : maximalIdeal S = Ideal.span {x, y})
    (hyx : (y : K) / x ∈ W) : QGerm W :=
  { S := S, dim_two := hdim, frac := hfrac, dom := hd, x := x, y := y, x_ne := hx, span := hspan,
    yx := hyx }

/-- Reachability by quadratic transforms. -/
def Reach {W : ValuationSubring K} : QGerm W → QGerm W → Prop :=
  Relation.ReflTransGen QGerm.Next

theorem Reach.props {W : ValuationSubring K} {g g' : QGerm W} (h : Reach g g') :
    g.dom.resImage ≤ g'.dom.resImage ∧ ∀ z ∈ g'.dom.resImage, IsAlgebraic g.dom.resImage z := by
  induction h with
  | refl => exact ⟨le_rfl, fun z hz => isAlgebraic_algebraMap (⟨z, hz⟩ : g.dom.resImage)⟩
  | tail _ hn ih =>
    obtain ⟨_, hle, hle2, halg⟩ := hn
    exact ⟨ih.1.trans hle2, fun z hz =>
      isAlgebraic_trans_subfield ih.1 ih.2 (halg z hz)⟩

theorem ruled_of_reach {W : ValuationSubring K} {g g' : QGerm W} (h : Reach g g')
    (hr : RuledOver g'.dom.resImage) : RuledOver g.dom.resImage := by
  obtain ⟨L', s, hle, halg, hs, hadj⟩ := hr
  exact ⟨L', s, h.props.1.trans hle, fun z hz =>
    isAlgebraic_trans_subfield h.props.1 h.props.2 (halg z hz), hs, hadj⟩

/-- **D. Zariski's theorem.**  See the module docstring.  Proved from `quadTransform_step` (B) and
`chain_exhausts` (C) (which itself relies on A1 through B). -/
theorem residueField_ruled (S : Subring K) [IsLocalRing S] [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 2) (hfrac : ∀ z : K, ∃ a b : S, b ≠ 0 ∧ z * (b : K) = a)
    (W : ValuationSubring K) [IsDiscreteValuationRing W] (hd : Dominated S W) (t : K) (ht : t ∈ W)
    (hres : Transcendental hd.resImage (residue W ⟨t, ht⟩)) : RuledOver hd.resImage := by
  obtain ⟨a, b, ha, hb, hm⟩ := exists_two_params hdim
  have hg : ∃ g₀ : QGerm W, g₀.S = S ∧ g₀.dom.resImage = hd.resImage := by
    rcases W.mem_or_inv_mem ((b : K) / a) with h | h
    · exact ⟨QGerm.ofData S hdim hfrac hd a b (by simpa using ha) hm h, rfl, rfl⟩
    · refine ⟨QGerm.ofData S hdim hfrac hd b a (by simpa using hb)
        (by rw [hm, Set.pair_comm]) ?_, rfl, rfl⟩
      simpa using h
  obtain ⟨g₀, hS, hres0⟩ := hg
  have hnot0 : ¬ RuledOver hd.resImage → ¬ RuledOver g₀.dom.resImage := by
    rw [hres0]; exact id
  have hres' : Transcendental g₀.dom.resImage (residue W ⟨t, ht⟩) := by
    rw [hres0]; exact hres
  by_contra hnot
  have hnot' := hnot0 hnot
  have key : ∀ g, Reach g₀ g → ∃ g', g.Next g' := by
    intro g hg
    rcases quadTransform_step g with h | h
    · exact absurd (ruled_of_reach hg h) hnot'
    · exact h
  let seq : ℕ → {g : QGerm W // Reach g₀ g} := fun n =>
    Nat.rec ⟨g₀, Relation.ReflTransGen.refl⟩
      (fun _ x => ⟨(key x.1 x.2).choose, x.2.tail (key x.1 x.2).choose_spec⟩) n
  have hnext : ∀ n, (seq n).1.Next (seq (n + 1)).1 := fun n => (key _ (seq n).2).choose_spec
  obtain ⟨n, hn⟩ := chain_exhausts (fun n => (seq n).1) hnext t ht
  have hmem : residue W ⟨t, ht⟩ ∈ (seq n).1.dom.resImage := by
    refine ⟨residue _ (⟨t, hn⟩ : (seq n).1.S), ?_⟩
    simp only [Dominated.resMap, ResidueField.map_residue]
    rfl
  exact hres' ((seq n).2.props.2 _ hmem)

end KLOS.Abh

end
