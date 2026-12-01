module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.AbhyankarProof.ZariskiGerm
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.AbhyankarProof.ZariskiA1
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.AbhyankarProof.ZariskiStep
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.Polynomial.Basic

set_option maxSynthPendingDepth 3

/-!
# Abhyankar, step 5: Zariski's theorem on divisorial valuations over a two-dimensional regular local ring

Let `S` be a two-dimensional regular local ring with fraction field `K` and (arbitrary) residue field
`L = κ(S)`, and `W` a discrete valuation ring of `K` dominating `S` whose residue field is
*not algebraic over `L`*.  Then `κ(W) = L'(s)` is a rational function field over a field `L'` algebraic
over `L`  (`RuledOver`).

Proof (Zariski; Abhyankar 1956; Zariski–Samuel II, Ch. VI §14): the *quadratic transform along `W`*.
Choose a regular system of parameters `x, y` of `S` with `y/x ∈ W`.  Then `S₁ = S[y/x] ⊆ W`,
`S₁/xS₁ ≅ κ(S)[T]` (`T ↦ y/x`; node A1), so `P = 𝔪_W ∩ S₁` is either `xS₁` — then `(S₁)_P` is a DVR
contained in `W`, hence `= W`, and `κ(W) = κ(S)(T)`: *terminal* — or a maximal ideal `(x, f(y/x))` with
`f` a monic lift of an irreducible polynomial over `κ(S)`: then `S' = (S₁)_P` is again a two-dimensional
regular local ring dominated by `W`, with `κ(S')` finite over `κ(S)` and new parameters
`(x, f(y/x))` (node B).  If the process never stops, we get a chain `S = S₀ ⊆ S₁ ⊆ …` with `W ⊆ ⋃ S_n`
(node C, uses that `W` is discrete: dividing a nonunit `f ∈ S_n` by `x_n` lowers its `W`-value by
`≥ 1`), whence `κ(W)` would be algebraic over `κ(S)`, contradiction (node D, assembly).
-/

@[expose] public noncomputable section

universe u v

namespace KLOS.Abh

open IsLocalRing

variable {K : Type v} [Field K]

/-- **A1.** (Algebra of the quadratic transform.)  For a two-dimensional regular local subring `S ⊆ K`
with regular parameters `x, y`, the ring `S₁ = S[y/x] ⊆ K` satisfies: `x` is a prime element and
`S₁/xS₁ ≅ κ(S)[T]` with `T ↔ y/x` and the residue map of `S` becoming the constants.
(`S₁ ≅ S[T]/(xT − y)` since `x, y` is a regular sequence; then reduce mod `x`.  See
`Koszul.exists_affineBlowup_algEquiv_mvPolynomial_quotient_of_isH1Regular` in StacksDraft.) -/
theorem quadTransform_quotient (S : Subring K) [IsLocalRing S] [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 2) (x y : S) (hx : (x : K) ≠ 0)
    (hspan : maximalIdeal S = Ideal.span {x, y}) :
    ∃ (hx1 : (x : K) ∈ Subring.closure ((S : Set K) ∪ {(y : K) / x}))
      (hy1 : (y : K) / x ∈ Subring.closure ((S : Set K) ∪ {(y : K) / x}))
      (hS1 : ∀ z : S, (z : K) ∈ Subring.closure ((S : Set K) ∪ {(y : K) / x})),
      Ideal.IsPrime (Ideal.span {(⟨x, hx1⟩ : Subring.closure ((S : Set K) ∪ {(y : K) / x}))}) ∧
      ∃ e : (Subring.closure ((S : Set K) ∪ {(y : K) / x}) ⧸
            Ideal.span {(⟨x, hx1⟩ : Subring.closure ((S : Set K) ∪ {(y : K) / x}))}) ≃+*
          Polynomial (ResidueField S),
        (∀ z : S, e (Ideal.Quotient.mk _ ⟨z, hS1 z⟩) = Polynomial.C (residue S z)) ∧
        e (Ideal.Quotient.mk _ ⟨(y : K) / x, hy1⟩) = Polynomial.X :=
  quadTransform_A1 S hdim x y hx hspan

/-- **B.** (One step of the quadratic transform along `W`.)  Given a germ `g` and a valuation ring `W`
dominating it, either `κ(W)` is already rational over a field algebraic over `κ(S)` (the case
`𝔪_W ∩ S[y/x] = x S[y/x]`, `W = S[y/x]_{(x)}`, `κ(W) = κ(S)(y/x)`), or there is a quadratic transform
(the case `𝔪_W ∩ S[y/x]` maximal, `S' = S[y/x]_{𝔪_W ∩ S[y/x]}` with parameters among `x, f(y/x)`, ordered
so that the one of smaller `W`-value comes first).  Uses A1, regularity of `S[y/x]` at the maximal
primes over `x` (a regular local ring modulo ... : `S[y/x]_P` has `𝔪 = (x, f(y/x))`, dimension `2`
because `0 ⊂ xS₁ ⊂ P`), and that a valuation ring of `K` containing a DVR of `K` equals it. -/
theorem quadTransform_step {W : ValuationSubring K} (g : QGerm W) :
    RuledOver g.dom.resImage ∨ ∃ g' : QGerm W, g.Next g' :=
  Step.step_main g (Step.A1Concl.toData (hx := g.x_ne)
    (quadTransform_quotient g.S g.dim_two g.x g.y g.x_ne g.span)).some

theorem enat_lt_add_of_one_le {a b : ℕ∞} (ha : a ≠ ⊤) (hb : 1 ≤ b) : a < a + b := by
  obtain ⟨a', rfl⟩ := ENat.ne_top_iff_exists.mp ha
  induction b using ENat.recTopCoe with
  | top => simp
  | coe b' =>
    have : 1 ≤ b' := by exact_mod_cast hb
    exact_mod_cast (by omega : a' < a' + b')

/-- **C.** (An infinite chain of quadratic transforms exhausts `W`.)  If `W` is a discrete valuation
ring and `g₀ ⊆ g₁ ⊆ …` is an infinite chain of quadratic transforms, then `W ⊆ ⋃ S_n`.
Proof: for `f ≠ 0` in `S₀`, set `f₀ = f`, `f_{j+1} = f_j / x_j ∈ S_{j+1}` as long as `f_j` is a non-unit of
`S_j` (non-units lie in `𝔪_j = (x_j, y_j)` and `y_j/x_j ∈ S_{j+1}`).  Since `x_j` is a non-unit of
`S_j ⊆ W` we have `addVal x_j ≥ 1`, so `addVal f_{j+1} ≤ addVal f_j − 1` and the process stops at some
`N_f ≤ addVal f` with `f = unit · x_0 ⋯ x_{N_f−1}` in `S_{N_f}`.  For `z = f/g ∈ W` with
`N_f ≥ N_g` one gets `z = unit · ∏_{N_g ≤ j < N_f} x_j ∈ S_{N_f}`; and `N_f < N_g` is impossible because
then `addVal z < 0`. -/
theorem chain_exhausts {W : ValuationSubring K} [IsDiscreteValuationRing W] (g : ℕ → QGerm W)
    (hg : ∀ n, (g n).Next (g (n + 1))) : ∀ z ∈ W, ∃ n, z ∈ (g n).S := by
  classical
  have hSW : ∀ n, ∀ f : K, f ∈ (g n).S → f ∈ W := fun n f hf => (g n).dom.le hf
  have hmono : ∀ n m, n ≤ m → (g n).S ≤ (g m).S := by
    intro n m hnm
    induction hnm with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (hg _).1
  -- `x_n` lies in `S_N` for `n ≤ N`
  have hxmem : ∀ n N, n ≤ N → ((g n).x : K) ∈ (g N).S := fun n N h => hmono n N h (g n).x.2
  -- `x_n` is a non-unit of `W`
  have hxnon : ∀ n, ((g n).x : K) ∈ W.nonunits := by
    intro n
    refine (g n).dom.nonunit (g n).x ?_
    intro hu
    have : (g n).x ∈ maximalIdeal (g n).S := by
      rw [(g n).span]; exact Ideal.subset_span (by simp)
    exact (IsLocalRing.mem_maximalIdeal _).1 this hu
  -- the `y/x` of step `n` lies in `S_{n+1}`
  have hyx : ∀ n, ((g n).y : K) / (g n).x ∈ (g (n + 1)).S := fun n => (hg n).2.1
  -- dividing a non-unit of `S_n` by `x_n` stays in `S_{n+1}`
  have hdiv : ∀ n (f : (g n).S), ¬ IsUnit f →
      ∃ f' ∈ (g (n + 1)).S, (f : K) = f' * ((g n).x : K) := by
    intro n f hf
    have hm : f ∈ maximalIdeal (g n).S := (IsLocalRing.mem_maximalIdeal _).2 hf
    rw [(g n).span, Ideal.mem_span_pair] at hm
    obtain ⟨c, d, hcd⟩ := hm
    refine ⟨(c : K) + (d : K) * (((g n).y : K) / (g n).x), ?_, ?_⟩
    · exact add_mem (hmono n (n + 1) (Nat.le_succ n) c.2)
        (mul_mem (hmono n (n + 1) (Nat.le_succ n) d.2) (hyx n))
    · have hx0 : ((g n).x : K) ≠ 0 := (g n).x_ne
      have := congrArg (fun a : (g n).S => (a : K)) hcd
      simp only [Subring.coe_add, Subring.coe_mul] at this
      rw [← this]
      field_simp
  have key : ∀ m : ℕ∞, ∀ (n : ℕ) (f : K) (hf : f ∈ (g n).S), f ≠ 0 →
      IsDiscreteValuationRing.addVal W ⟨f, hSW n f hf⟩ = m →
      ∃ N, n ≤ N ∧ ∃ u : (g N).S, IsUnit u ∧
        f = (u : K) * ∏ j ∈ Finset.Ico n N, ((g j).x : K) := by
    intro m
    induction m using WellFoundedLT.induction with
    | _ m ih =>
      intro n f hf hf0 hv
      by_cases hu : IsUnit (⟨f, hf⟩ : (g n).S)
      · exact ⟨n, le_rfl, ⟨f, hf⟩, hu, by simp⟩
      · obtain ⟨f', hf', hff'⟩ := hdiv n ⟨f, hf⟩ hu
        have hf'0 : f' ≠ 0 := by
          rintro rfl
          simp at hff'
          exact hf0 hff'
        have hx0 : ((g n).x : K) ≠ 0 := (g n).x_ne
        -- valuations
        have hxW : ((g n).x : K) ∈ W := hSW n _ (g n).x.2
        have hmul : (⟨f, hSW n f hf⟩ : W) = ⟨f', hSW (n + 1) f' hf'⟩ * ⟨(g n).x, hxW⟩ :=
          Subtype.ext hff'
        have hvx : 1 ≤ IsDiscreteValuationRing.addVal W ⟨(g n).x, hxW⟩ := by
          have hne0 : IsDiscreteValuationRing.addVal W ⟨(g n).x, hxW⟩ ≠ 0 := by
            rw [Ne, IsDiscreteValuationRing.addVal_eq_zero_iff]
            intro hu'
            obtain ⟨hw, hnu⟩ := ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.1 (hxnon n)
            exact hnu hu'
          exact ENat.one_le_iff_ne_zero.2 hne0
        have hvf : IsDiscreteValuationRing.addVal W ⟨f, hSW n f hf⟩ =
            IsDiscreteValuationRing.addVal W ⟨f', hSW (n + 1) f' hf'⟩ +
              IsDiscreteValuationRing.addVal W ⟨(g n).x, hxW⟩ := by
          rw [hmul, AddValuation.map_mul]
        have hf'top : IsDiscreteValuationRing.addVal W ⟨f', hSW (n + 1) f' hf'⟩ ≠ ⊤ := by
          intro h
          have := IsDiscreteValuationRing.addVal_eq_top_iff.1 h
          exact hf'0 (congrArg Subtype.val this)
        have hlt : IsDiscreteValuationRing.addVal W ⟨f', hSW (n + 1) f' hf'⟩ < m := by
          rw [← hv, hvf]
          exact enat_lt_add_of_one_le hf'top hvx
        obtain ⟨N, hN, u, hu', hf'eq⟩ := ih _ hlt (n + 1) f' hf' hf'0 rfl
        refine ⟨N, Nat.le_of_succ_le hN, u, hu', ?_⟩
        have hff'' : f = f' * ((g n).x : K) := hff'
        rw [hff'', hf'eq, Finset.prod_eq_prod_Ico_succ_bot (by omega : n < N)]
        ring
  -- nonunits of `W` absorb multiplication by elements of `W`
  have hnonmul : ∀ a b : K, a ∈ W → b ∈ W.nonunits → a * b ∈ W.nonunits := by
    intro a b ha hb
    obtain ⟨hbW, hbm⟩ := ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.1 hb
    refine ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.2
      ⟨mul_mem ha hbW, ?_⟩
    exact Ideal.mul_mem_left _ (⟨a, ha⟩ : W) hbm
  -- a unit of some `S_N` is not a non-unit of `W`
  have hunit : ∀ N (u : (g N).S), IsUnit u → (u : K) ∉ W.nonunits := by
    intro N u hu hmem
    obtain ⟨hw, hnu⟩ := ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.1 hmem
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    refine hnu (IsUnit.of_mul_eq_one (⟨(v : K), hSW N _ v.2⟩ : W) ?_)
    apply Subtype.ext
    simpa using congrArg (fun a : (g N).S => (a : K)) hv
  intro z hz
  obtain ⟨a, b, hb, hzb⟩ := (g 0).frac z
  have hb0 : (b : K) ≠ 0 := fun h => hb (Subtype.ext h)
  by_cases ha0 : (a : K) = 0
  · have hz0 : z = 0 := by
      have : z * (b : K) = 0 := by rw [hzb, ha0]
      exact (mul_eq_zero.mp this).resolve_right hb0
    exact ⟨0, hz0 ▸ zero_mem _⟩
  · obtain ⟨Na, -, ua, hua, hxa⟩ := key _ 0 a a.2 ha0 rfl
    obtain ⟨Nb, -, ub, hub, hxb⟩ := key _ 0 b b.2 hb0 rfl
    have hprod0 : ∀ N, ∏ j ∈ Finset.Ico 0 N, ((g j).x : K) ≠ 0 := fun N =>
      Finset.prod_ne_zero_iff.2 (fun j _ => (g j).x_ne)
    rcases le_or_gt Nb Na with hle | hlt
    · refine ⟨Na, ?_⟩
      obtain ⟨w, hw⟩ := hub.exists_right_inv
      have hw' : (ub : K) * (w : K) = 1 := by simpa using congrArg (fun a : (g Nb).S => (a : K)) hw
      have hsplit := Finset.prod_Ico_consecutive (fun j => ((g j).x : K)) (Nat.zero_le Nb) hle
      have hub0 : (ub : K) ≠ 0 := left_ne_zero_of_mul_eq_one hw'
      have hz' : z * (ub : K) = (ua : K) * ∏ j ∈ Finset.Ico Nb Na, ((g j).x : K) := by
        have h1 : z * ((ub : K) * ∏ j ∈ Finset.Ico 0 Nb, ((g j).x : K)) =
            (ua : K) * (∏ j ∈ Finset.Ico 0 Nb, ((g j).x : K)) *
              ∏ j ∈ Finset.Ico Nb Na, ((g j).x : K) := by
          rw [← hxb, hzb, hxa, ← hsplit]; ring
        have h2 := hprod0 Nb
        apply mul_right_cancel₀ h2
        linear_combination h1
      have hz'' : z = (ua : K) * (w : K) * ∏ j ∈ Finset.Ico Nb Na, ((g j).x : K) := by
        calc z = z * ((ub : K) * (w : K)) := by rw [hw', mul_one]
          _ = (z * (ub : K)) * (w : K) := by ring
          _ = _ := by rw [hz']; ring
      rw [hz'']
      refine mul_mem (mul_mem ua.2 (hmono Nb Na hle w.2)) (prod_mem fun j hj => ?_)
      exact hxmem j Na (Finset.mem_Ico.1 hj).2.le
    · exfalso
      have hsplit := Finset.prod_Ico_consecutive (fun j => ((g j).x : K)) (Nat.zero_le Na) hlt.le
      have hz' : (ua : K) = z * (ub : K) * ∏ j ∈ Finset.Ico Na Nb, ((g j).x : K) := by
        have h1 : z * ((ub : K) * (∏ j ∈ Finset.Ico 0 Na, ((g j).x : K)) *
              ∏ j ∈ Finset.Ico Na Nb, ((g j).x : K)) =
            (ua : K) * ∏ j ∈ Finset.Ico 0 Na, ((g j).x : K) := by
          rw [← hsplit] at hxb
          rw [← hxa, ← hzb, hxb]; ring
        have h2 := hprod0 Na
        apply mul_right_cancel₀ h2
        linear_combination -h1
      have hQ : (∏ j ∈ Finset.Ico Na Nb, ((g j).x : K)) ∈ W.nonunits := by
        rw [Finset.prod_eq_prod_Ico_succ_bot hlt, mul_comm]
        exact hnonmul _ _ (prod_mem fun j _ => hSW j _ (g j).x.2) (hxnon Na)
      have hzub : z * (ub : K) ∈ W := mul_mem hz (hSW Nb _ ub.2)
      exact hunit Na ua hua (hz' ▸ hnonmul _ _ hzub hQ)
