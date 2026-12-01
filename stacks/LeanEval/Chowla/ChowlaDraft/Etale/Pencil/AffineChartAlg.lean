module

public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.Family
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.Linear
public import LeanEval.Chowla.ChowlaDraft.ShortInterval.RootEvaluation

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Algebra of the SNC charts of the pencil away from `H_∞` (Sawin–Shusterman, Lemma 2.4)

This file contains the commutative-algebra half of `exists_pencilChartPre_affine` (in `ULA.lean`):
for a prime `P` of `FibreRing = B[h₁, …, h_t]` (a point of the standard chart `𝔸^t_B`) lying over the good
open `V ⊂ B`, a linear change of variables `τ : R[z] ≃ R[h]` over `R = B_b` in which the norm
`N = ∏_{α ∈ roots g} ℓ_α` is `u₀ · ∏_{i ∈ K} z_i^{m_i}`, where `K` indexes the roots `α` with `ℓ_α(P) = 0`
(there are at most `t` of them, by goodness of `V`), `m_i` is the multiplicity of the root, and `u₀` is a
unit near the point.

It also contains the definitions `baseClosedPoint`, `IsGoodOpen` of the good open.
-/

@[expose] public noncomputable section

open Polynomial

namespace ChowlaDraft.Pencil

universe u

section GoodOpen

variable (k : Type u) [Field k] [DecidableEq k] (f g : k[X]) (t : ℕ)

/-- The geometric closed point `(c₁, c₂)` of the base `B`. -/
def baseClosedPoint (c : k × k) : pencilBase k :=
  (⟨RingHom.ker (MvPolynomial.eval ![c.1, c.2] : BaseRing k →+* k), RingHom.ker_isPrime _⟩ :
    PrimeSpectrum (BaseRing k))

/-- `V ⊂ B` is the good open: its closed points are exactly the good parameters `B°`. -/
def IsGoodOpen (V : (pencilBase k).Opens) : Prop :=
  ∀ c : k × k, baseClosedPoint k c ∈ V ↔ c ∈ goodLocus f g t

end GoodOpen

section AffineChart

variable {k : Type u} [Field k] [DecidableEq k] {f g : k[X]} {t : ℕ}

/-- Algebraic data of an SNC chart at a point `P ∈ 𝔸^t_B` over the good open `V`: with `R = B_b`
(`D(b) ⊆ V`, `b ∉ P ∩ B`) and `τ : R[z] ≃ₐ[R] R[h]` a change of variables, the norm is
`u₀ · ∏_{i∈K} τ(z_i)^{m_i}` (`m_i ≥ 1` on `K`) with `u₀ · ∏_{i∉K} τ(z_i)` not vanishing at (a prime over) `P`. -/
structure AffineChartAlgData (V : (pencilBase k).Opens) (P : PrimeSpectrum (FibreRing k t)) where
  b : BaseRing k
  hbP : b ∉ P.asIdeal.comap (algebraMap (BaseRing k) (FibreRing k t))
  hbV : ∀ p : PrimeSpectrum (BaseRing k), b ∉ p.asIdeal → p ∈ V
  τ : MvPolynomial (Fin t) (Localization.Away b) ≃ₐ[Localization.Away b]
    MvPolynomial (Fin t) (Localization.Away b)
  K : Finset (Fin t)
  m : Fin t → ℕ
  hm : ∀ i ∈ K, 1 ≤ m i
  u₀ : MvPolynomial (Fin t) (Localization.Away b)
  hN : MvPolynomial.map (algebraMap (BaseRing k) (Localization.Away b)) (pencilNorm k f g t) =
    u₀ * τ (∏ i ∈ K, MvPolynomial.X i ^ m i)
  Q : PrimeSpectrum (MvPolynomial (Fin t) (Localization.Away b))
  hQ : Q.asIdeal.comap (MvPolynomial.map (algebraMap (BaseRing k) (Localization.Away b))) = P.asIdeal
  hQa : u₀ * τ (∏ i ∈ Kᶜ, MvPolynomial.X i) ∉ Q.asIdeal

/-- The affine-linear form `ℓ_α = c₁ f(α) + c₂ α^t + ∑_i α^i h_i` in `B[h] = FibreRing`
(the value at the root `α` of `g` of the pencil element `c₁ f + c₂ T^t + ∑ h_i T^i`). -/
def pencilLin (f : k[X]) (t : ℕ) (α : k) : FibreRing k t :=
  MvPolynomial.C (MvPolynomial.X 0 * MvPolynomial.C (f.eval α) + MvPolynomial.X 1 * MvPolynomial.C (α ^ t)) +
    ∑ i : Fin t, MvPolynomial.C (MvPolynomial.C (α ^ (i : ℕ))) * MvPolynomial.X i

/-- **Factorisation of the norm form**: for `g` monic over an algebraically closed field,
`N = ∏_{α ∈ roots g} ℓ_α` (with multiplicities). Proof: base change to `Frac(B)`, where this is the
multiset version of `ChowlaAndTwinPrimeOverFqT.intervalNormPoly_eq_prod` (drop `Squarefree`: use
`Polynomial.resultant_eq_prod_eval`, a product over the multiset of roots, `AdjoinRoot.norm_mk_eq_resultant`),
and `MvPolynomial.map` is injective. -/
theorem pencilNorm_eq_prod [IsAlgClosed k] (hg : g.Monic) :
    pencilNorm k f g t = (g.roots.map (pencilLin f t)).prod := by
  classical
  let K := FractionRing (BaseRing k)
  let ι : BaseRing k →+* K := algebraMap (BaseRing k) K
  have hι : Function.Injective ι := FaithfulSMul.algebraMap_injective _ _
  haveI : Infinite k := inferInstance
  haveI : Infinite K := Infinite.of_injective (fun a : k => algebraMap k K a)
    (algebraMap k K).injective
  refine (MvPolynomial.map_injective ι hι) ?_
  have hgm : (g.map (algebraMap k (BaseRing k))).Monic := hg.map _
  have hsp : (g.map (algebraMap k K)).Splits := (IsAlgClosed.splits g).map _
  have hgK : (g.map (algebraMap k K)).Monic := hg.map _
  have hcomp : (algebraMap (BaseRing k) K).comp (algebraMap k (BaseRing k)) = algebraMap k K :=
    (IsScalarTower.algebraMap_eq k (BaseRing k) K).symm
  have hE : (g.map (algebraMap k (BaseRing k))).map ι = g.map (algebraMap k K) := by
    rw [Polynomial.map_map, hcomp]
  have h1 : MvPolynomial.map ι (pencilNorm k f g t) = ChowlaAndTwinPrimeOverFqT.intervalNormPoly
      (g.map (algebraMap k K)) ((pencilBaseElt k f t).map ι) t := by
    rw [pencilNorm, ChowlaAndTwinPrimeOverFqT.map_intervalNormPoly hgm, hE]
  rw [h1, map_multiset_prod, Multiset.map_map]
  -- multiset analogue over the infinite field `K`
  have h2 : ChowlaAndTwinPrimeOverFqT.intervalNormPoly (g.map (algebraMap k K))
      ((pencilBaseElt k f t).map ι) t =
      ((g.map (algebraMap k K)).roots.map fun α => MvPolynomial.C (((pencilBaseElt k f t).map ι).eval α) +
        ∑ i : Fin t, MvPolynomial.C (α ^ (i : ℕ)) * MvPolynomial.X i).prod := by
    refine MvPolynomial.funext fun v => ?_
    rw [ChowlaAndTwinPrimeOverFqT.eval_intervalNormPoly hgK]
    set p : K[X] := (pencilBaseElt k f t).map ι + ∑ i, C (v i) * Polynomial.X ^ (i : ℕ) with hp
    have hn : Algebra.norm K (AdjoinRoot.mk (g.map (algebraMap k K)) p) = _ :=
      AdjoinRoot.norm_mk_eq_resultant hgK p
    change Algebra.norm K (AdjoinRoot.mk (g.map (algebraMap k K)) p) = _
    rw [hn,
      Polynomial.resultant_eq_prod_eval _ _ _ le_rfl hsp, hgK.leadingCoeff, one_pow, one_mul,
      map_multiset_prod, Multiset.map_map]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun α _ => ?_)
    rw [hp]
    simp only [eval_add, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X, map_add, map_sum,
      map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    simp only [Function.comp_apply, map_add, map_sum, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hev : ∀ α : k, ((pencilBaseElt k f t).map ι).eval (algebraMap k K α) =
      ι (MvPolynomial.X 0) * algebraMap k K (f.eval α) + ι (MvPolynomial.X 1) * algebraMap k K (α ^ t) := by
    intro α
    simp only [pencilBaseElt, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_map, hcomp, eval_add, eval_mul, eval_C,
      eval_pow, eval_X, map_pow]
    have hcomp' : ι.comp (algebraMap k (BaseRing k)) = algebraMap k K := hcomp
    rw [hcomp', Polynomial.eval_map, Polynomial.eval₂_at_apply]
  rw [h2, (IsAlgClosed.splits g).roots_map (algebraMap k K), Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun α _ => ?_
  simp only [hev, Function.comp_apply, pencilLin, map_add, map_mul, map_sum, MvPolynomial.map_C,
    MvPolynomial.map_X, map_pow]
  have hC : ∀ a : k, ι (MvPolynomial.C a) = algebraMap k K a := fun a =>
    RingHom.congr_fun hcomp a
  simp only [hC]

open scoped Classical in
/-- A prime `p` of `B` in `V` containing `ρ` yields a closed point `c ∈ k²` in `V` with `ρ(c) = 0`
(Jacobson property of `B` and the Nullstellensatz). -/
theorem exists_closed_point_of_mem [IsAlgClosed k] {V : (pencilBase k).Opens}
    {R : Type*} [CommRing R] (φ : BaseRing k →+* R) (P : PrimeSpectrum R)
    (hP : PrimeSpectrum.comap φ P ∈ V) (ρ : BaseRing k)
    (hρ : ρ ∈ (PrimeSpectrum.comap φ P).asIdeal) :
    ∃ c : k × k, MvPolynomial.eval ![c.1, c.2] ρ = 0 ∧ baseClosedPoint k c ∈ V := by
  obtain ⟨_, ⟨b, rfl⟩, hpb, hbV⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    hP V.isOpen
  set p := PrimeSpectrum.comap φ P with hp
  have hb : b ∉ p.asIdeal := hpb
  have hrad : p.asIdeal.IsRadical := p.isPrime.isRadical
  have hj := IsJacobsonRing.out inferInstance hrad
  have hbj : b ∉ p.asIdeal.jacobson := by rwa [hj]
  rw [Ideal.jacobson, Ideal.mem_sInf] at hbj
  push Not at hbj
  obtain ⟨m, ⟨hpm, hm⟩, hbm⟩ := hbj
  obtain ⟨x, hx⟩ := (MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton (K := k)).1 hm
  have hxc : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
  have hker : m = RingHom.ker (MvPolynomial.eval ![x 0, x 1] : BaseRing k →+* k) := by
    rw [hx, ← hxc]
    ext q
    rw [MvPolynomial.mem_vanishingIdeal_singleton_iff, RingHom.mem_ker]
    rfl
  refine ⟨(x 0, x 1), ?_, ?_⟩
  · have : ρ ∈ RingHom.ker (MvPolynomial.eval ![x 0, x 1] : BaseRing k →+* k) := hker ▸ hpm hρ
    exact this
  · refine hbV ?_
    show b ∉ (baseClosedPoint k (x 0, x 1)).asIdeal
    exact fun h => hbm (by rw [hker]; exact h)

open scoped Classical in
/-- **At most `t` boundary components through a point over the good open**: if `P` is a prime of
`B[h]` lying over the good open `V`, then at most `t` distinct roots `α` of `g` have `ℓ_α ∈ P`.
Proof: if `S` is a set of `t+1` such roots, pick `α₀ ∈ S`, `S' = S ∖ {α₀}`; Lagrange interpolation on `S'`
gives `ℓ_{α₀} = ∑_{α∈S'} L_α(α₀) ℓ_α + ρ` with `ρ = c₁ D₁ + c₂ D₂ ∈ B` (`D_i ∈ k`), so `ρ ∈ P ∩ B`.
`V(ρ) ∩ V` is a nonempty locally closed subset of `Spec k[c₁,c₂]` (Jacobson), so contains a closed point
`c ∈ k²` (`MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton`), `c ∈ goodLocus` by `IsGoodOpen` while
`ρ(c) = 0` makes `h := -∑_{S'} (c₁ f(α) + c₂ α^t) L_α` satisfy `∏_S (T - α) ∣ c₁ f + h + c₂ T^t`, so `c` is
bad (`IsBadParam`, `gcd` of degree `≥ t + 1`): contradiction. -/
theorem card_filter_pencilLin_mem_le [IsAlgClosed k] (hg : g ≠ 0) (V : (pencilBase k).Opens)
    (hV : IsGoodOpen k f g t V) (P : PrimeSpectrum (FibreRing k t))
    (hP : PrimeSpectrum.comap (algebraMap (BaseRing k) (FibreRing k t)) P ∈ V) :
    (g.roots.toFinset.filter (fun α => pencilLin f t α ∈ P.asIdeal)).card ≤ t := by
  by_contra hlt
  push Not at hlt
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (n := t + 1) hlt
  obtain ⟨α₀, hα₀⟩ : S.Nonempty := by rw [← Finset.card_pos]; omega
  set S' : Finset k := S.erase α₀ with hS'
  have hS'card : S'.card = t := by rw [hS', Finset.card_erase_of_mem hα₀]; omega
  have hinj : Set.InjOn (id : k → k) (S' : Set k) := Function.injective_id.injOn
  set w : k → k := fun a => (Lagrange.basis S' id a).eval α₀ with hwdef
  have hw : ∀ i : ℕ, i < t → α₀ ^ i = ∑ a ∈ S', a ^ i * w a := by
    intro i hi
    have hdeg : ((X : k[X]) ^ i).degree < S'.card := by
      rw [degree_X_pow, hS'card]; exact_mod_cast hi
    have := congrArg (Polynomial.eval α₀) (Lagrange.eq_interpolate hinj hdeg)
    simpa [Lagrange.interpolate_apply, eval_finset_sum, w] using this
  -- the element `ρ ∈ B`
  set E : k → BaseRing k := fun a =>
    MvPolynomial.X 0 * MvPolynomial.C (f.eval a) + MvPolynomial.X 1 * MvPolynomial.C (a ^ t) with hE
  set ρ : BaseRing k := E α₀ - ∑ a ∈ S', MvPolynomial.C (w a) * E a with hρ
  have hX : ∑ i : Fin t, (MvPolynomial.C (MvPolynomial.C (α₀ ^ (i : ℕ))) : FibreRing k t) *
        MvPolynomial.X i =
      ∑ a ∈ S', (MvPolynomial.C (MvPolynomial.C (w a)) : FibreRing k t) *
        ∑ i : Fin t, MvPolynomial.C (MvPolynomial.C (a ^ (i : ℕ))) * MvPolynomial.X i := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hw i i.2, map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [map_mul]
    ring
  have hℓ : pencilLin f t α₀ = MvPolynomial.C ρ +
      ∑ a ∈ S', (MvPolynomial.C (MvPolynomial.C (w a)) : FibreRing k t) * pencilLin f t a := by
    simp only [pencilLin, mul_add, Finset.sum_add_distrib, ← hX, hρ, map_sub, map_sum, map_mul]
    simp only [hE]
    ring
  have hmem : ∀ a ∈ S, pencilLin f t a ∈ P.asIdeal := fun a ha =>
    (Finset.mem_filter.1 (hSsub ha)).2
  have hρP : MvPolynomial.C ρ ∈ P.asIdeal := by
    have : MvPolynomial.C ρ = pencilLin f t α₀ - ∑ a ∈ S', (MvPolynomial.C (MvPolynomial.C (w a)) :
        FibreRing k t) * pencilLin f t a := by rw [hℓ]; ring
    rw [this]
    refine P.asIdeal.sub_mem (hmem _ hα₀) (P.asIdeal.sum_mem fun a ha => ?_)
    exact P.asIdeal.mul_mem_left _ (hmem a (Finset.mem_of_mem_erase ha))
  have hρp : ρ ∈ (PrimeSpectrum.comap (algebraMap (BaseRing k) (FibreRing k t)) P).asIdeal := hρP
  obtain ⟨c, hc1, hc2⟩ := exists_closed_point_of_mem (V := V) (algebraMap (BaseRing k) (FibreRing k t)) P hP ρ hρp
  have hgood := ((hV c).1 hc2)
  have hρc : MvPolynomial.eval ![c.1, c.2] ρ = 0 := hc1
  have H : c.1 * f.eval α₀ + c.2 * α₀ ^ t -
      ∑ a ∈ S', w a * (c.1 * f.eval a + c.2 * a ^ t) = 0 := by
    simpa [hρ, hE, map_sum] using hρc
  set r : k → k := fun a => c.1 * f.eval a + c.2 * a ^ t with hr
  refine hgood.2 ⟨-Lagrange.interpolate S' id r, ?_, ?_⟩
  · rw [degree_neg]
    have := Lagrange.degree_interpolate_lt (s := S') (v := id) r hinj
    rwa [hS'card] at this
  · unfold IsBadHom
    set e : k[X] := pencilElt f t c (-Lagrange.interpolate S' id r) with he
    have hev : ∀ α ∈ S, e.eval α = 0 := by
      intro α hα
      by_cases h0 : α = α₀
      · subst h0
        simp only [he, pencilElt, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_neg,
          Lagrange.interpolate_apply, eval_finset_sum]
        have h2 : ∑ x ∈ S', r x * eval α (Lagrange.basis S' id x) =
            ∑ a ∈ S', w a * (c.1 * eval a f + c.2 * a ^ t) :=
          Finset.sum_congr rfl fun a _ => mul_comm _ _
        linear_combination H - h2
      · have hα' : α ∈ S' := Finset.mem_erase.2 ⟨h0, hα⟩
        have := Lagrange.eval_interpolate_at_node (s := S') (v := id) r hinj hα'
        simp only [id] at this
        simp only [he, pencilElt, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_neg, this]
        simp only [hr]
        ring
    have hgev : ∀ α ∈ S, g.eval α = 0 := fun α hα =>
      (mem_roots hg).1 (Multiset.mem_toFinset.1 (Finset.mem_filter.1 (hSsub hα)).1)
    have hd1 := (prod_X_sub_C_dvd_iff S e).2 hev
    have hd2 := (prod_X_sub_C_dvd_iff S g).2 hgev
    have hd := EuclideanDomain.dvd_gcd hd1 hd2
    have hg0 : EuclideanDomain.gcd e g ≠ 0 := fun h =>
      hg (zero_dvd_iff.1 (h ▸ EuclideanDomain.gcd_dvd_right e g))
    have := natDegree_le_of_dvd hd hg0
    rwa [natDegree_prod_of_monic _ _ fun α _ => monic_X_sub_C α, Finset.sum_congr rfl
      (fun α _ => natDegree_X_sub_C α), Finset.sum_const, hScard, smul_eq_mul, mul_one] at this

open scoped Classical in
/-- The Vandermonde vectors `(α^j)_j`, `α ∈ S`, are linearly independent in `k^t` when `|S| ≤ t`. -/
lemma linearIndependent_vandermonde_rows {k : Type*} [Field k] (t : ℕ) (S : Finset k)
    (hS : S.card ≤ t) :
    LinearIndependent k (fun α : S => (fun j : Fin t => (α : k) ^ (j : ℕ))) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc α₀
  obtain ⟨h, hh⟩ := evalLM_surjective S t hS (Pi.single α₀ 1)
  have hmem := (Polynomial.mem_degreeLT).1 h.2
  have key : ∀ α : S, (h : k[X]).eval (α : k) =
      ∑ j : Fin t, (h : k[X]).coeff j * (α : k) ^ (j : ℕ) := by
    intro α
    rcases eq_or_ne (h : k[X]) 0 with h0 | h0
    · simp [h0]
    · rw [Polynomial.eval_eq_sum_range' ((natDegree_lt_iff_degree_lt h0).2 hmem), Finset.sum_range]
  have hz : ∀ j : Fin t, ∑ α : S, c α * (α : k) ^ (j : ℕ) = 0 := fun j => by
    have := congrFun hc j
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using this
  have : ∑ α : S, c α * (h : k[X]).eval (α : k) = 0 := by
    calc ∑ α : S, c α * (h : k[X]).eval (α : k)
        = ∑ α : S, ∑ j : Fin t, (h : k[X]).coeff j * (c α * (α : k) ^ (j : ℕ)) := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [key, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : Fin t, (h : k[X]).coeff j * ∑ α : S, c α * (α : k) ^ (j : ℕ) := by
          rw [Finset.sum_comm]
          simp [Finset.mul_sum]
      _ = 0 := Finset.sum_eq_zero fun j _ => by rw [hz j, mul_zero]
  have h2 : ∀ α : S, (h : k[X]).eval (α : k) = (Pi.single α₀ (1 : k) : S → k) α := fun α => by
    rw [← hh]; rfl
  simpa [h2, Pi.single_apply] using this

open scoped Classical in
/-- An invertible `t × t` matrix whose rows at `ι α` are the Vandermonde vectors `(α^j)_j`. -/
lemma exists_matrix_vandermonde_rows {k : Type*} [Field k] (t : ℕ) (S : Finset k) (ι : S ↪ Fin t) :
    ∃ M : Matrix (Fin t) (Fin t) k, IsUnit M.det ∧
      ∀ (α : S) (j : Fin t), M (ι α) j = (α : k) ^ (j : ℕ) := by
  have hS : S.card ≤ t := by simpa using Fintype.card_le_of_embedding ι
  have hli := linearIndependent_vandermonde_rows t S hS
  let b := Module.Basis.sumExtend hli
  have hb : ∀ α : S, b (Sum.inl α) = fun j : Fin t => (α : k) ^ (j : ℕ) := fun α => by
    simp only [b, Module.Basis.sumExtend, Module.Basis.reindex_apply, Equiv.symm_symm,
      Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.Set.sumDiffSubset_apply_inl,
      Equiv.ofInjective_apply, Module.Basis.coe_extend]
    rfl
  haveI : Finite (S ⊕ Module.Basis.sumExtendIndex hli) := Module.Finite.finite_basis b
  haveI : Finite (Module.Basis.sumExtendIndex hli) :=
    Finite.of_injective (Sum.inr : Module.Basis.sumExtendIndex hli → S ⊕ _) Sum.inr_injective
  haveI : Fintype (Module.Basis.sumExtendIndex hli) := Fintype.ofFinite _
  have hcard : Fintype.card (S ⊕ Module.Basis.sumExtendIndex hli) = t := by
    have := Module.finrank_eq_card_basis b
    simpa using this.symm
  have hcT : Fintype.card (Module.Basis.sumExtendIndex hli) = Fintype.card (↥(Set.range ι)ᶜ) := by
    rw [Fintype.card_compl_set, Set.card_range_of_injective ι.injective]
    rw [Fintype.card_sum] at hcard
    simp only [Fintype.card_fin]
    simp only [Fintype.card_coe] at hcard ⊢
    omega
  let eT := Fintype.equivOfCardEq hcT
  let e : S ⊕ Module.Basis.sumExtendIndex hli ≃ Fin t :=
    ((Equiv.ofInjective ι ι.injective).sumCongr eT).trans (Equiv.Set.sumCompl (Set.range ι))
  have he : ∀ α : S, e (Sum.inl α) = ι α := fun α => by
    simp [e]
  let b' := b.reindex e
  have hb' : ∀ α : S, b' (ι α) = fun j : Fin t => (α : k) ^ (j : ℕ) := fun α => by
    rw [← he α]; simp [b', hb]
  refine ⟨Matrix.transpose ((Pi.basisFun k (Fin t)).toMatrix b'), ?_, fun α j => ?_⟩
  · rw [Matrix.det_transpose]
    exact (Pi.basisFun k (Fin t)).isUnit_det b'
  · simp [Module.Basis.toMatrix_apply, hb']

/-- Linear substitution `z_i ↦ ∑_j M_ij h_j` as an `R`-algebra endomorphism. -/
noncomputable def linSubst {k R : Type*} [Field k] [CommRing R] (κ : k →+* R) {t : ℕ}
    (M : Matrix (Fin t) (Fin t) k) : MvPolynomial (Fin t) R →ₐ[R] MvPolynomial (Fin t) R :=
  MvPolynomial.aeval fun i => ∑ j, MvPolynomial.C (κ (M i j)) * MvPolynomial.X j

lemma linSubst_X {k R : Type*} [Field k] [CommRing R] (κ : k →+* R) {t : ℕ}
    (M : Matrix (Fin t) (Fin t) k) (i : Fin t) :
    linSubst κ M (MvPolynomial.X i) = ∑ j, MvPolynomial.C (κ (M i j)) * MvPolynomial.X j := by
  simp [linSubst]

lemma linSubst_comp {k R : Type*} [Field k] [CommRing R] (κ : k →+* R) {t : ℕ}
    (M N : Matrix (Fin t) (Fin t) k) :
    (linSubst κ M).comp (linSubst κ N) = linSubst κ (N * M) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, linSubst_X, map_sum, map_mul, MvPolynomial.algHom_C,
    Matrix.mul_apply, map_sum]
  simp only [MvPolynomial.algebraMap_eq, linSubst_X, Finset.mul_sum, map_mul, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul, mul_assoc]

lemma linSubst_one {k R : Type*} [Field k] [CommRing R] (κ : k →+* R) {t : ℕ} :
    linSubst κ (1 : Matrix (Fin t) (Fin t) k) = AlgHom.id R _ := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [linSubst_X, Matrix.one_apply]

/-- Translation `z_i ↦ z_i + c_i`. -/
noncomputable def transSubst {R : Type*} [CommRing R] {t : ℕ} (c : Fin t → R) :
    MvPolynomial (Fin t) R →ₐ[R] MvPolynomial (Fin t) R :=
  MvPolynomial.aeval fun i => MvPolynomial.X i + MvPolynomial.C (c i)

lemma transSubst_comp_neg {R : Type*} [CommRing R] {t : ℕ} (c : Fin t → R) :
    (transSubst c).comp (transSubst (-c)) = AlgHom.id R _ := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [transSubst]

/-- **Linear change of coordinates**: over a ring `R ⊇ k` (`k` infinite) and `S ⊂ k` with an injection
`ι : S ↪ Fin t` (so `|S| ≤ t`), there is an `R`-algebra automorphism `τ` of `R[h₀, …, h_{t-1}]` with
`τ(z_{ι α}) = a_α + ∑_j α^j h_j` (`α ∈ S`, `a_α ∈ R` arbitrary constants) and `τ(z_i) ∉ Q` for the remaining
`i` (`Q` a prime ideal). Proof: the vectors `(α^j)_j`, `α ∈ S` (`|S| ≤ t`) are linearly independent in `k^t`
(Vandermonde, `Linear.lean`/`Mathlib.LinearAlgebra.Vandermonde`); extend to a basis, giving `M ∈ GL_t(k)`;
`τ(z_i) = ∑_j M_{ij} h_j + c_i` with `c_{ι α} = a_α` and `c_i ∈ k` for `i ∉ ι(S)` chosen such that `τ(z_i) ∉ Q`
(at most one bad value of `c_i` since `Q ≠ ⊤`, `k` infinite); the inverse is given by `M⁻¹`. -/
theorem exists_affine_coord_change {k R : Type*} [Field k] [Infinite k] [CommRing R] (κ : k →+* R) (t : ℕ)
    (S : Finset k) (ι : S ↪ Fin t) (a : k → R)
    (Q : Ideal (MvPolynomial (Fin t) R)) [Q.IsPrime] :
    ∃ τ : MvPolynomial (Fin t) R ≃ₐ[R] MvPolynomial (Fin t) R,
      (∀ α : S, τ (MvPolynomial.X (ι α)) =
        MvPolynomial.C (a α) + ∑ j : Fin t, MvPolynomial.C (κ ((α : k) ^ (j : ℕ))) * MvPolynomial.X j) ∧
      ∀ i, i ∉ Set.range ι → τ (MvPolynomial.X i) ∉ Q := by
  classical
  obtain ⟨M, hM, hMrows⟩ := exists_matrix_vandermonde_rows t S ι
  have hdet : IsUnit M.det := hM
  -- good constants
  have hc : ∀ i : Fin t, ∃ c : k,
      linSubst κ M (MvPolynomial.X i) + MvPolynomial.C (κ c) ∉ Q := by
    intro i
    by_contra hcon
    push Not at hcon
    have h0 := hcon 0
    have h1 := hcon 1
    have := Q.sub_mem h1 h0
    simp only [map_one, map_zero, add_sub_add_left_eq_sub, sub_zero] at this
    exact (Ideal.IsPrime.ne_top ‹Q.IsPrime›) ((Ideal.eq_top_iff_one _).2 (by simpa using this))
  choose cc hcc using hc
  let c : Fin t → R := Function.extend ι (fun α => a α) (fun i => κ (cc i))
  have hc1 : ∀ α : S, c (ι α) = a α := fun α => ι.injective.extend_apply _ _ _
  have hc2 : ∀ i, i ∉ Set.range ι → c i = κ (cc i) := fun i hi => by
    simp only [c]; exact Function.extend_apply' _ _ _ (by simpa using hi)
  let e1 : MvPolynomial (Fin t) R ≃ₐ[R] MvPolynomial (Fin t) R :=
    AlgEquiv.ofAlgHom (transSubst c) (transSubst (-c)) (by
      exact transSubst_comp_neg c) (by simpa using transSubst_comp_neg (-c))
  let e2 : MvPolynomial (Fin t) R ≃ₐ[R] MvPolynomial (Fin t) R :=
    AlgEquiv.ofAlgHom (linSubst κ M) (linSubst κ M⁻¹) (by
      rw [linSubst_comp, Matrix.nonsing_inv_mul _ hdet, linSubst_one])
      (by rw [linSubst_comp, Matrix.mul_nonsing_inv _ hdet, linSubst_one])
  have hτ : ∀ i, (e1.trans e2) (MvPolynomial.X i) =
      linSubst κ M (MvPolynomial.X i) + MvPolynomial.C (c i) := by
    intro i
    simp [e1, e2, transSubst]
  refine ⟨e1.trans e2, fun α => ?_, fun i hi => ?_⟩
  · rw [hτ, linSubst_X, hc1, add_comm]
    simp [hMrows]
  · rw [hτ, hc2 i hi]; exact hcc i

attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- A prime of `B[h]` not containing `b` is the contraction of a prime of `B_b[h]`. -/
lemma exists_prime_over_map {B : Type*} [CommRing B] (b : B) {σ : Type*}
    (P : PrimeSpectrum (MvPolynomial σ B)) (hb : MvPolynomial.C b ∉ P.asIdeal) :
    ∃ Q : PrimeSpectrum (MvPolynomial σ (Localization.Away b)),
      PrimeSpectrum.comap (MvPolynomial.map (algebraMap B (Localization.Away b))) Q = P := by
  haveI : IsLocalization.Away (MvPolynomial.C b : MvPolynomial σ B)
      (MvPolynomial σ (Localization.Away b)) := by
    have := MvPolynomial.isLocalization (σ := σ) (Submonoid.powers b) (Localization.Away b)
    rwa [Submonoid.map_powers] at this
  have hP : P ∈ Set.range (PrimeSpectrum.comap (algebraMap (MvPolynomial σ B)
      (MvPolynomial σ (Localization.Away b)))) := by
    rw [PrimeSpectrum.localization_away_comap_range (MvPolynomial σ (Localization.Away b))
      (MvPolynomial.C b : MvPolynomial σ B)]
    exact hb
  obtain ⟨Q, hQ⟩ := hP
  exact ⟨Q, by rw [← hQ]; rfl⟩

/-- **Algebraic SNC chart.** -/
theorem exists_affineChartAlgData [IsAlgClosed k] (hg : g.Monic) (V : (pencilBase k).Opens)
    (hV : IsGoodOpen k f g t V) (P : PrimeSpectrum (FibreRing k t))
    (hP : PrimeSpectrum.comap (algebraMap (BaseRing k) (FibreRing k t)) P ∈ V) :
    Nonempty (AffineChartAlgData (f := f) (g := g) V P) := by
  classical
  -- the basic open `D(b) ⊆ V` around `π P`
  obtain ⟨_, ⟨b, rfl⟩, hpb, hbV⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    hP V.isOpen
  have hbP : b ∉ P.asIdeal.comap (algebraMap (BaseRing k) (FibreRing k t)) := hpb
  have hCb : (MvPolynomial.C b : FibreRing k t) ∉ P.asIdeal := hbP
  obtain ⟨Q, hQ⟩ := exists_prime_over_map b P hCb
  -- the roots through the point
  set S : Finset k := g.roots.toFinset.filter (fun α => pencilLin f t α ∈ P.asIdeal) with hS
  have hcard : Fintype.card S ≤ t := by
    have := card_filter_pencilLin_mem_le (f := f) hg.ne_zero V hV P hP
    simpa [hS] using this
  obtain ⟨ι⟩ : Nonempty (S ↪ Fin t) := Function.Embedding.nonempty_of_card_le (by simpa using hcard)
  -- the change of variables
  set R := Localization.Away b with hR
  letI : Algebra k R := ((algebraMap (BaseRing k) R).comp (algebraMap k (BaseRing k))).toAlgebra
  haveI : Infinite k := inferInstance
  haveI : Q.asIdeal.IsPrime := Q.isPrime
  obtain ⟨τ, hτ1, hτ2⟩ := exists_affine_coord_change
    ((algebraMap (BaseRing k) R).comp (algebraMap k (BaseRing k))) t S ι
    (fun α => algebraMap (BaseRing k) R
      (MvPolynomial.X 0 * MvPolynomial.C (f.eval α) + MvPolynomial.X 1 * MvPolynomial.C (α ^ t)))
    Q.asIdeal
  set ℓ' : k → MvPolynomial (Fin t) R :=
    fun α => MvPolynomial.map (algebraMap (BaseRing k) R) (pencilLin f t α) with hℓ'def
  have hℓ' : ∀ α : S, ℓ' α = τ (MvPolynomial.X (ι α)) := by
    intro α
    rw [hτ1 α]
    simp [ℓ', pencilLin]
  set K : Finset (Fin t) := Finset.univ.map ι with hK
  set m : Fin t → ℕ := fun i => ∑ α : S, if ι α = i then g.roots.count (α : k) else 0 with hm
  have hmι : ∀ α : S, m (ι α) = g.roots.count (α : k) := by
    intro α
    simp [m, ι.injective.eq_iff]
  set u₀ : MvPolynomial (Fin t) R := ((g.roots.filter (fun α => α ∉ S)).map ℓ').prod with hu₀
  have hSroots : ∀ α : S, (α : k) ∈ g.roots := fun α => by
    have := α.2
    simp only [hS, Finset.mem_filter, Multiset.mem_toFinset] at this
    exact this.1
  refine ⟨⟨b, hbP, fun p hp => hbV hp, τ, K, m, ?_, u₀, ?_, Q, ?_, ?_⟩⟩
  · intro i hi
    obtain ⟨α, -, rfl⟩ := Finset.mem_map.1 hi
    rw [hmι]
    exact Multiset.count_pos.2 (hSroots α)
  · -- the norm
    rw [pencilNorm_eq_prod hg, map_multiset_prod, Multiset.map_map]
    have hsplit : (g.roots.map ((MvPolynomial.map (algebraMap (BaseRing k) R)) ∘ pencilLin f t)).prod =
        u₀ * ((g.roots.filter (fun α => α ∈ S)).map ℓ').prod := by
      rw [hu₀, mul_comm, ← Multiset.prod_add, ← Multiset.map_add, Multiset.filter_add_not]
      rfl
    rw [hsplit]
    congr 1
    -- the part through the point
    have hfin : (g.roots.filter (fun α => α ∈ S)).toFinset = S := by
      ext α
      simp only [Multiset.toFinset_filter, Finset.mem_filter, Multiset.mem_toFinset, hS]
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨h.1, h⟩
    rw [Finset.prod_multiset_map_count, hfin]
    have hcount : ∀ α ∈ S, (g.roots.filter (fun α => α ∈ S)).count α = g.roots.count α :=
      fun α hα => Multiset.count_filter_of_pos hα
    rw [Finset.prod_congr rfl (fun α hα => by rw [hcount α hα]), ← Finset.prod_coe_sort S]
    rw [hK, Finset.prod_map, map_prod]
    refine Finset.prod_congr rfl fun α _ => ?_
    rw [hmι, map_pow, hℓ']
  · exact congrArg PrimeSpectrum.asIdeal hQ
  · haveI := Q.isPrime
    rw [Ideal.IsPrime.mul_mem_iff_mem_or_mem inferInstance, not_or]
    constructor
    · rw [hu₀, Ideal.IsPrime.multiset_prod_mem_iff_exists_mem inferInstance]
      rintro ⟨a, ha, haQ⟩
      obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 ha
      rw [Multiset.mem_filter] at hβ
      have : pencilLin f t β ∈ P.asIdeal := by
        have := congrArg PrimeSpectrum.asIdeal hQ
        rw [← this]; exact haQ
      exact hβ.2 (Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2 hβ.1, this⟩)
    · rw [map_prod, Ideal.IsPrime.prod_mem_iff]
      rintro ⟨i, hi, hiQ⟩
      refine hτ2 i ?_ hiQ
      intro hr
      exact (Finset.mem_compl.1 hi) (Finset.mem_map.2 ⟨_, Finset.mem_univ _, hr.choose_spec⟩)

end AffineChart

end ChowlaDraft.Pencil
