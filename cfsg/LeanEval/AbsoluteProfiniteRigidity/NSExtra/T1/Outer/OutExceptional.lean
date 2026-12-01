module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LieOut.Main
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.AutForm.Chevalley
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.E.Bridge
public import CFSG.LieType.Chevalley.LangRootArithmeticDet
public import CFSG.LieType.Chevalley.GraphFixedD4TorusWords
public import CFSG.LocalAnalysis.ComponentInitial.DiagonalSemilinear
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.AutForm.F4G2Even
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.FG.Main
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.TwE.Bridge
public import CFSG.LieType.Chevalley.TwistedE6NormalForm
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.SR.Suz
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.SR.ReeG2
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.SR.F4Bridge
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.AutForm.Twisted
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.AutForm.ReeG2
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.AutForm.Suzuki
import Mathlib

/-!
# `|Out|` of the exceptional Lie-type groups is `O(log q)`

For every non-classical index `d`, `|Aut(d.Group) : Inn(d.Group)| ≤ C (log₂ q + 1)`.
Every automorphism is inner times a *standard* one (diagonal · graph · field); the diagonal
automorphisms are inner modulo `d^rank` classes (`d = |det Cartan|`), and there are `f = log_p q`
field automorphisms.

Blueprint node: `LieOuterPolylog`, exceptional part (`Outer/OutExceptional`) in
`BLUEPRINT.md`.
References: standard description of `Aut` of Lie type groups as diagonal · graph · field
automorphisms (Steinberg, Carter); Nikolov–Segal, Ann. of Math. 165 (2007) (arXiv:1102.3037).
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree
  NikolovSegal.Quasisimple.LargeField.AutForm
  CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

/-- A family of automorphisms `γ i` covering `Aut G` modulo inner automorphisms bounds the number
of outer automorphisms by the number of indices. -/
theorem index_conj_range_le_of_cover {G : Type*} [Group G] {ι : Type*} [Finite ι]
    (γ : ι → MulAut G) (h : ∀ α : MulAut G, ∃ i, ∃ g : G, α = MulAut.conj g * γ i) :
    (MulAut.conj (G := G)).range.index ≤ Nat.card ι := by
  classical
  have hs : Function.Surjective (fun i => (QuotientGroup.mk (γ i) :
      MulAut G ⧸ (MulAut.conj (G := G)).range)) := by
    intro q
    obtain ⟨α, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨i, g, hg⟩ := h α
    refine ⟨i, ?_⟩
    rw [QuotientGroup.eq]
    refine ⟨((γ i)⁻¹ g), ?_⟩
    rw [hg]
    ext x
    simp [MulAut.conj_apply, MulAut.mul_apply, MulAut.inv_apply, mul_assoc]
  exact Nat.card_le_card_of_surjective _ hs

/-- Transporting an inner automorphism along an isomorphism `e` gives the inner automorphism by `e g`. -/
theorem congr_conj_apply {G H : Type*} [Group G] [Group H] (e : G ≃* H) (g : G) :
    MulAut.congr e (MulAut.conj g) = MulAut.conj (e g) := by
  ext x
  simp [MulAut.conj_apply, MulAut.congr]

/-- Transport of `index_conj_range_le_of_cover` along an isomorphism. -/
theorem index_conj_range_le_of_cover_equiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    {ι : Type*} [Finite ι] (γ : ι → MulAut H)
    (h : ∀ β : MulAut H, ∃ i, ∃ g : H, β = MulAut.conj g * γ i) :
    (MulAut.conj (G := G)).range.index ≤ Nat.card ι := by
  refine index_conj_range_le_of_cover (fun i => (MulAut.congr e).symm (γ i)) fun α => ?_
  obtain ⟨i, g, hg⟩ := h (MulAut.congr e α)
  refine ⟨i, e.symm g, ?_⟩
  apply (MulAut.congr e).injective
  rw [map_mul, hg, congr_conj_apply, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

section Diag

/-- In a commutative group, a product of powers of `a` is `a` raised to the sum of the exponents. -/
theorem prod_zpow_eq_zpow_sum' {M : Type*} [CommGroup M] {ι : Type*} (s : Finset ι) (a : M)
    (f : ι → ℤ) : ∏ i ∈ s, a ^ f i = a ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, zpow_add]

/-- Every `det`-th power vector is a `cartanChar`. -/
theorem exists_cartanChar_eq_zpow_det {τ : Tag} {K : Type} [Field K] (w : Fin τ.rank → Kˣ) :
    ∃ u : Fin τ.rank → Kˣ, cartanChar u = fun l => w l ^ τ.cartan.det := by
  classical
  refine ⟨fun j => ∏ m, w m ^ τ.cartan.adjugate m j, ?_⟩
  funext l
  have hA : ∀ m, ∑ j, τ.cartan.adjugate m j * τ.cartan j l = if m = l then τ.cartan.det else 0 := by
    intro m
    have h := congrFun (congrFun (Matrix.adjugate_mul τ.cartan) m) l
    rw [Matrix.mul_apply] at h
    rw [h, Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> simp
  simp only [cartanChar]
  calc ∏ j, (∏ m, w m ^ τ.cartan.adjugate m j) ^ τ.cartan j l
      = ∏ j, ∏ m, w m ^ (τ.cartan.adjugate m j * τ.cartan j l) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [← Finset.prod_zpow]
        exact Finset.prod_congr rfl fun m _ => (zpow_mul _ _ _).symm
    _ = ∏ m, ∏ j, w m ^ (τ.cartan.adjugate m j * τ.cartan j l) := Finset.prod_comm
    _ = ∏ m, w m ^ (if m = l then τ.cartan.det else 0) := by
        refine Finset.prod_congr rfl fun m _ => ?_
        rw [prod_zpow_eq_zpow_sum', hA]
    _ = w l ^ τ.cartan.det := by
        rw [Finset.prod_eq_single l (fun m _ hm => by rw [if_neg hm, zpow_zero])
          (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]

/-- The diagonal automorphism attached to a Cartan character lies in the adjoint group. -/
theorem rootDiagUnit_cartanChar_mem {τ : Tag} {K : Type} [Field K] (u : Fin τ.rank → Kˣ) :
    rootDiagUnit τ (cartanChar u) ∈ adjointGroup τ K := by
  rw [← list_prod_torusElt_eq_rootDiagUnit]
  refine list_prod_mem fun x hx => ?_
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
  exact torusElt_mem_adjointGroup j _

/-- Standard automorphisms of `E6, E7, E8` with diagonal part in a set of `d ^ rank`
representatives: they cover `Aut` modulo inner automorphisms. -/
theorem E_cover {τ : Tag} (hτ : τ = .E6 ∨ τ = .E7 ∨ τ = .E8) {d : ℕ} (hd : τ.cartan.det = d)
    (K : Type) [Field K] [Finite K] :
    ∃ (ι : Type) (_ : Finite ι) (γ : ι → MulAut (adjointGroup τ K)),
      Nat.card ι = Nat.card (RingAut K) * exactE τ * d ^ τ.rank ∧
      ∀ α : MulAut (adjointGroup τ K), ∃ i, ∃ g : adjointGroup τ K, α = MulAut.conj g * γ i := by
  classical
  have hd0 : 0 < d := by
    rcases hτ with rfl | rfl | rfl
    · rw [det_cartan_E6] at hd; omega
    · rw [det_cartan_E7] at hd; omega
    · rw [det_cartan_E8] at hd; omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hpow : ∀ x : Kˣ, ∃ n : ℕ, g ^ n = x := fun x =>
    (mem_powers_iff_mem_zpowers).2 (hg x)
  let γ : RingAut K × Fin (exactE τ) × (Fin τ.rank → Fin d) → MulAut (adjointGroup τ K) :=
    fun i => exactNormalAut τ K (fun j => g ^ ((i.2.2 j : Fin d) : ℕ)) i.1 (i.2.1 : ℕ)
  have : NeZero d := ⟨hd0.ne'⟩
  have hfin : Finite (RingAut K) :=
    Finite.of_injective (fun σ : RingAut K => (σ : K → K)) DFunLike.coe_injective
  refine ⟨RingAut K × Fin (exactE τ) × (Fin τ.rank → Fin d), inferInstance, γ, ?_, fun α => ?_⟩
  · simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin]
    ring
  · obtain ⟨g0, a, σ, ε, rfl⟩ := exists_conj_mul_exactNormalAut hτ α
    choose n hn using fun j => hpow (a j)
    obtain ⟨u, hu⟩ := exists_cartanChar_eq_zpow_det (K := K) (τ := τ) (fun j => g ^ (n j / d))
    have hdk : d ≠ 0 := hd0.ne'
    have ha : a = cartanChar u * fun j => g ^ (n j % d) := by
      funext j
      rw [Pi.mul_apply, hu]
      show a j = (g ^ (n j / d)) ^ τ.cartan.det * g ^ (n j % d)
      rw [hd, zpow_natCast, ← pow_mul, ← pow_add, Nat.div_add_mod' (n j) d, hn j]
    have hdC := rootDiagUnit_cartanChar_mem (K := K) u
    refine ⟨(σ, ε, fun j => ⟨n j % d, Nat.mod_lt _ hd0⟩), g0 * ⟨_, hdC⟩, ?_⟩
    rw [ha, ← exactNormalAut_diag_mul, exactNormalAut_diag_eq_conj _ hdC, map_mul, mul_assoc]

end Diag

/-- The number of field automorphisms of a finite field is at most `log₂` of its order. -/
theorem card_ringAut_le_log (K : Type) [Field K] [Finite K] :
    Nat.card (RingAut K) ≤ Nat.log 2 (Nat.card K) := by
  obtain ⟨p, hp⟩ := CharP.exists K
  haveI := hp
  haveI : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  haveI := Fintype.ofFinite K
  obtain ⟨n, hpr, hn⟩ := FiniteField.card K p
  have hK : Nat.card K = p ^ (n : ℕ) := by rw [Nat.card_eq_fintype_card]; exact hn
  rw [(CFSG.LocalAnalysis.ComponentInitial.card_ringAut_and_isCyclic hpr K hK).1, hK]
  exact Nat.le_log_of_pow_le (by norm_num) (Nat.pow_le_pow_left hpr.two_le _)

section Families

/-- Bound for `E6, E7, E8`. -/
theorem outE_bound (d : TauCeti.ValidLieTypeIndex)
    (hd : (∃ q, d.1 = .E6 q) ∨ (∃ q, d.1 = .E7 q) ∨ (∃ q, d.1 = .E8 q)) :
    (MulAut.conj (G := d.Group)).range.index ≤ 1458 * (Nat.log 2 d.fieldOrder + 1) := by
  obtain ⟨τ, K, _, _, hτ, hcard, ⟨e⟩⟩ := NikolovSegal.Quasisimple.LargeField.E.bridgeE d hd
  have hτ' : τ = .E6 ∨ τ = .E7 ∨ τ = .E8 := hτ
  obtain ⟨dd, hdd, hdl, hel⟩ : ∃ dd : ℕ, τ.cartan.det = dd ∧ dd ^ τ.rank ≤ 729 ∧ exactE τ ≤ 2 := by
    rcases hτ' with rfl | rfl | rfl
    · exact ⟨3, det_cartan_E6, by norm_num [Tag.rank], by norm_num [exactE]⟩
    · exact ⟨2, det_cartan_E7, by norm_num [Tag.rank], by norm_num [exactE]⟩
    · exact ⟨1, det_cartan_E8, by norm_num [Tag.rank], by norm_num [exactE]⟩
  obtain ⟨ι, hι, γ, hc, hcov⟩ := E_cover hτ' hdd K
  have h1 := index_conj_range_le_of_cover_equiv e γ hcov
  have h2 := card_ringAut_le_log K
  rw [hcard] at h2
  rw [hc] at h1
  calc _ ≤ _ := h1
    _ ≤ Nat.log 2 d.fieldOrder * 2 * 729 := by gcongr
    _ ≤ _ := by nlinarith

end Families

section FG

/-- Cover by powers of a single automorphism of finite order. -/
theorem cover_of_pow {G : Type*} [Group G] (φ : MulAut G) {N : ℕ} (hN : 0 < N) (hφ : φ ^ N = 1)
    (h : ∀ α : MulAut G, ∃ g : G, ∃ k : ℕ, α = MulAut.conj g * φ ^ k) :
    ∃ (ι : Type) (_ : Finite ι) (γ : ι → MulAut G), Nat.card ι = N ∧
      ∀ α : MulAut G, ∃ i, ∃ g : G, α = MulAut.conj g * γ i := by
  have : NeZero N := ⟨hN.ne'⟩
  refine ⟨Fin N, inferInstance, fun i => φ ^ (i : ℕ), Nat.card_fin N, fun α => ?_⟩
  obtain ⟨g, k, hk⟩ := h α
  refine ⟨⟨k % N, Nat.mod_lt _ hN⟩, g, ?_⟩
  rw [hk]
  congr 1
  conv_lhs => rw [← Nat.mod_add_div k N, pow_add, pow_mul, hφ, one_pow, mul_one]

/-- Cover for `F4, G2` over a finite field of order `> 3`. -/
theorem FG_cover (t : ReeTag) (K : Type) [Field K] [Finite K] (h4 : 3 < Nat.card K) :
    ∃ (ι : Type) (_ : Finite ι) (γ : ι → MulAut (adjointGroup t.tag K)),
      Nat.card ι ≤ 2 * Nat.card (RingAut K) ∧
      ∀ α : MulAut (adjointGroup t.tag K), ∃ i, ∃ g : adjointGroup t.tag K,
        α = MulAut.conj g * γ i := by
  have hpr : (ringChar K).Prime := CharP.char_is_prime K _
  haveI : Fact (ringChar K).Prime := ⟨hpr⟩
  haveI : Fintype K := Fintype.ofFinite K
  obtain ⟨n, hp, hn⟩ := FiniteField.card K (ringChar K)
  have hn' : Nat.card K = ringChar K ^ (n : ℕ) := by rw [Nat.card_eq_fintype_card]; exact hn
  have hf : 1 ≤ (n : ℕ) := n.pos
  have hRA : Nat.card (RingAut K) = n :=
    (CFSG.LocalAnalysis.ComponentInitial.card_ringAut_and_isCyclic hpr K hn').1
  have hfin : Finite (RingAut K) :=
    Finite.of_injective (fun σ : RingAut K => (σ : K → K)) DFunLike.coe_injective
  -- the field-automorphism case
  have hfield : ∀ τ : Tag, (∀ α : MulAut (adjointGroup τ K), ∃ σ : K ≃+* K,
      ∃ g : adjointGroup τ K, α = MulAut.conj g * exactNormalAut τ K 1 σ 0) →
      ∃ (ι : Type) (_ : Finite ι) (γ : ι → MulAut (adjointGroup τ K)),
        Nat.card ι ≤ 2 * Nat.card (RingAut K) ∧
        ∀ α : MulAut (adjointGroup τ K), ∃ i, ∃ g : adjointGroup τ K,
          α = MulAut.conj g * γ i := by
    intro τ h
    refine ⟨RingAut K, hfin, fun σ => exactNormalAut τ K 1 σ 0, by omega, fun α => ?_⟩
    obtain ⟨σ, g, hg⟩ := h α
    exact ⟨σ, g, hg⟩
  by_cases h2 : ringChar K = 2
  · have hc2 : CharP K 2 := by rw [← h2]; exact ringChar.charP K
    rw [h2] at hn'
    cases t
    · have hf2 : 2 ≤ (n : ℕ) := by
        by_contra hlt
        have : (n : ℕ) = 1 := by omega
        rw [this] at hn'; omega
      refine hfield _ fun α => ?_
      obtain ⟨γ, hγ, g, hg⟩ := af_G2two_std_form hf2 K hn' α
      obtain ⟨σ, rfl⟩ := hγ
      exact ⟨σ, g, hg⟩
    · haveI : CharP K ReeTag.F4.prime := hc2
      obtain ⟨hord, -⟩ := even_F4_exact_automorphism_normal_form hf K hn'
      obtain ⟨ι, hι, γ, hc, hcov⟩ := cover_of_pow (ReeTag.F4.finiteExceptionalAut K)
        (N := 2 * n) (by omega) (hord ▸ pow_orderOf_eq_one _) fun α => by
          obtain ⟨γ, hγ, g, hg⟩ := af_F4two_std_form hf K hn' α
          obtain ⟨k, rfl⟩ := hγ
          exact ⟨g, k, hg⟩
      exact ⟨ι, hι, γ, by omega, hcov⟩
  · by_cases h3 : ringChar K = 3
    · have hc3 : CharP K 3 := by rw [← h3]; exact ringChar.charP K
      cases t
      · haveI : CharP K ReeTag.G2.prime := hc3
        rw [h3] at hn'
        obtain ⟨hord, -⟩ := G2_three_exact_automorphism_normal_form hf K hn'
        obtain ⟨ι, hι, γ, hc, hcov⟩ := cover_of_pow (ReeTag.G2.finiteExceptionalAut K)
          (N := 2 * n) (by omega) (hord ▸ pow_orderOf_eq_one _) fun α => by
            obtain ⟨γ, hγ, g, hg⟩ := af_G2three_std_form hf K hn' α
            obtain ⟨k, rfl⟩ := hγ
            exact ⟨g, k, hg⟩
        exact ⟨ι, hι, γ, by omega, hcov⟩
      · refine hfield _ fun α => ?_
        obtain ⟨γ, hγ, g, hg⟩ := af_oddF4G2_std_form hpr h2 hf K hn' ReeTag.F4.tag (Or.inl rfl) α
        obtain ⟨σ, rfl⟩ := hγ
        exact ⟨σ, g, hg⟩
    · cases t
      · refine hfield _ fun α => ?_
        obtain ⟨γ, hγ, g, hg⟩ := af_oddF4G2_std_form hpr h2 hf K hn' ReeTag.G2.tag
          (Or.inr ⟨rfl, h3⟩) α
        obtain ⟨σ, rfl⟩ := hγ
        exact ⟨σ, g, hg⟩
      · refine hfield _ fun α => ?_
        obtain ⟨γ, hγ, g, hg⟩ := af_oddF4G2_std_form hpr h2 hf K hn' ReeTag.F4.tag (Or.inl rfl) α
        obtain ⟨σ, rfl⟩ := hγ
        exact ⟨σ, g, hg⟩

/-- Bound for `F4, G2`. -/
theorem outFG_bound (d : TauCeti.ValidLieTypeIndex)
    (hd : (∃ q, d.1 = .F4 q) ∨ (∃ q, d.1 = .G2 q)) (h4 : 3 < d.fieldOrder) :
    (MulAut.conj (G := d.Group)).range.index ≤ 2 * (Nat.log 2 d.fieldOrder + 1) := by
  obtain ⟨t, K, _, _, hcard, ⟨e⟩⟩ := NikolovSegal.Quasisimple.LargeField.FG.fg_bridge d hd
  obtain ⟨ι, hι, γ, hc, hcov⟩ := FG_cover t K (hcard ▸ h4)
  have h1 := index_conj_range_le_of_cover_equiv e γ hcov
  have h2 := card_ringAut_le_log K
  rw [hcard] at h2
  omega

end FG

section Twisted

open NikolovSegal.Quasisimple.LargeField.TwE

/-- Every automorphism of the graph-fixed group of twisted `E₆` is covered by at most `81 |Aut K|` explicit automorphisms `γ i` up to inner ones. -/
theorem twE6_cover {p f : ℕ} (hp : p.Prime) (hf : 1 ≤ f) (K : Type) [Field K] [Finite K]
    (hK : Nat.card K = (p ^ f) ^ 2) (σ : K ≃+* K) (hσ : ∀ c, σ c = c ^ (p ^ f)) :
    ∃ (ι : Type) (_ : Finite ι) (γ : ι → MulAut (graphFixedRootGroup TwistTag.E6 K σ.toRingHom)),
      Nat.card ι ≤ 81 * Nat.card (RingAut K) ∧
      ∀ α : MulAut (graphFixedRootGroup TwistTag.E6 K σ.toRingHom), ∃ i,
        ∃ g : graphFixedRootGroup TwistTag.E6 K σ.toRingHom, α = MulAut.conj g * γ i := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, ⟨Θ, -, -, -, -, hexp, -⟩, -⟩ :=
    twisted_E6_all_characteristic_exact_automorphism_normal_form hp hf K hK σ hσ
  have hcube : ∀ v, ∃ h : graphFixedRootGroup TwistTag.E6 K σ.toRingHom,
      MulAut.conj h = compatDiagAutHom TwistTag.E6 K σ.toRingHom v ^ 3 := by
    intro v
    have hmem : compatDiagAutHom TwistTag.E6 K σ.toRingHom v ∈
        twistedE6Inn K σ ⊔ twistedE6Diag K σ := Subgroup.mem_sup_right ⟨v, rfl⟩
    have h := hexp (QuotientGroup.mk ⟨_, hmem⟩)
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at h
    exact h
  have hgen : ∀ a, ∃ g : (orbitField TwistTag.E6 K σ.toRingHom a)ˣ,
      ∀ x, x ∈ Subgroup.zpowers g := fun a => IsCyclic.exists_generator
  choose gen hgen using hgen
  have hpow : ∀ a (x : (orbitField TwistTag.E6 K σ.toRingHom a)ˣ), ∃ n : ℕ, gen a ^ n = x :=
    fun a x => (mem_powers_iff_mem_zpowers).2 (hgen a x)
  have hfin : Finite (RingAut K) :=
    Finite.of_injective (fun σ : RingAut K => (σ : K → K)) DFunLike.coe_injective
  let rep : (Fin TwistTag.E6.foldedTag.rank → Fin 3) →
      ((a : Fin TwistTag.E6.foldedTag.rank) → (orbitField TwistTag.E6 K σ.toRingHom a)ˣ) :=
    fun r a => gen a ^ ((r a : Fin 3) : ℕ)
  refine ⟨(Fin TwistTag.E6.foldedTag.rank → Fin 3) × RingAut K, inferInstance,
    fun i => compatDiagAutHom TwistTag.E6 K σ.toRingHom (rep i.1) * fieldActor σ i.2, ?_, ?_⟩
  · rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_fin]
    have : TwistTag.E6.foldedTag.rank = 4 := rfl
    rw [this]
    omega
  · intro α
    obtain ⟨γ0, ⟨u, δ, rfl⟩, g, hg⟩ := af_twistedE6_std_form hp hf K hK σ hσ α
    choose n hn using fun a => hpow a (u a)
    obtain ⟨h, hh⟩ := hcube (fun a => gen a ^ (n a / 3))
    have hu : u = (fun a => gen a ^ (n a / 3)) ^ 3 * rep (fun a => ⟨n a % 3, Nat.mod_lt _ (by norm_num)⟩) := by
      funext a
      show u a = (gen a ^ (n a / 3)) ^ 3 * gen a ^ (n a % 3)
      rw [← pow_mul, ← pow_add, ← hn a]
      congr 1
      omega
    refine ⟨(fun a => ⟨n a % 3, Nat.mod_lt _ (by norm_num)⟩, δ), g * h, ?_⟩
    rw [hg, hu, map_mul, map_pow, ← hh, map_mul]
    simp only [mul_assoc]

/-- Cover for `²E6, ³D4` (with `K = F_{q^order}`). -/
theorem tw_cover (t : TwistTag) {p f : ℕ} (hp : p.Prime) (hf : 1 ≤ f) (K : Type) [Field K]
    [Finite K] (hK : Nat.card K = (p ^ f) ^ t.order) (σ : K ≃+* K)
    (hσ : ∀ c, σ c = c ^ (p ^ f)) :
    ∃ (ι : Type) (_ : Finite ι) (γ : ι → MulAut (TwC t K σ)),
      Nat.card ι ≤ 81 * Nat.card (RingAut K) ∧
      ∀ α : MulAut (TwC t K σ), ∃ i, ∃ g : TwC t K σ, α = MulAut.conj g * γ i := by
  have hfin : Finite (RingAut K) :=
    Finite.of_injective (fun σ : RingAut K => (σ : K → K)) DFunLike.coe_injective
  cases t
  · exact twE6_cover hp hf K hK σ hσ
  · refine ⟨RingAut K, hfin, fun δ => fieldActor σ δ, ?_, fun α => ?_⟩
    · omega
    · obtain ⟨γ, ⟨δ, rfl⟩, g, hg⟩ := af_triD4_std_form hp hf K hK σ hσ α
      exact ⟨δ, g, hg⟩

/-- For twisted `E₆` and triality `D₄` indices the field order is a prime power `p ^ f` with `f ≥ 1`. -/
theorem exists_prime_pow_fieldOrder (d : TauCeti.ValidLieTypeIndex)
    (hd : (∃ q, d.1 = .twistedE6 q) ∨ (∃ q, d.1 = .trialityD4 q)) :
    ∃ p f : ℕ, p.Prime ∧ 1 ≤ f ∧ d.fieldOrder = p ^ f := by
  obtain ⟨d0, hv⟩ := d
  rcases hd with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · refine ⟨q.p, q.exponent, q.prime_p, q.exponent_pos, ?_⟩
    rw [TauCeti.ValidLieTypeIndex.fieldOrder, TauCeti.LieTypeIndex.fieldOrder_twistedE6,
      TauCeti.PrimePower.card_def]
  · refine ⟨q.p, q.exponent, q.prime_p, q.exponent_pos, ?_⟩
    rw [TauCeti.ValidLieTypeIndex.fieldOrder, TauCeti.LieTypeIndex.fieldOrder_trialityD4,
      TauCeti.PrimePower.card_def]

/-- Bound for `²E6, ³D4`. -/
theorem outTw_bound (d : TauCeti.ValidLieTypeIndex)
    (hd : (∃ q, d.1 = .twistedE6 q) ∨ (∃ q, d.1 = .trialityD4 q)) :
    (MulAut.conj (G := d.Group)).range.index ≤ 243 * (Nat.log 2 d.fieldOrder + 1) := by
  obtain ⟨t, K, _, _, σ, hcard, hσ, ⟨e⟩⟩ := tw_bridge d hd
  obtain ⟨p, f, hp, hf, hq⟩ := exists_prime_pow_fieldOrder d hd
  rw [hq] at hcard hσ ⊢
  have hRA : Nat.card (RingAut K) = f * t.order :=
    (CFSG.LocalAnalysis.ComponentInitial.card_ringAut_and_isCyclic hp K
      (by rw [hcard, ← pow_mul])).1
  have hlogf : f ≤ Nat.log 2 (p ^ f) :=
    Nat.le_log_of_pow_le (by norm_num) (Nat.pow_le_pow_left hp.two_le _)
  have hord : t.order ≤ 3 := by cases t <;> decide
  obtain ⟨ι, hι, γ, hc, hcov⟩ := tw_cover t hp hf K hcard σ hσ
  have h1 := index_conj_range_le_of_cover_equiv e γ hcov
  calc _ ≤ _ := h1
    _ ≤ 81 * (f * t.order) := hRA ▸ hc
    _ ≤ 81 * (f * 3) := by gcongr
    _ ≤ _ := by nlinarith

end Twisted

section SuzukiRee

open NikolovSegal.Quasisimple.LargeField.SR

/-- The ring automorphism group of a finite field is finite. -/
theorem finite_ringAut (K : Type) [Field K] [Finite K] : Finite (RingAut K) :=
  Finite.of_injective (fun σ : RingAut K => (σ : K → K)) DFunLike.coe_injective

/-- Bound for the Suzuki groups. -/
theorem outSuz_bound (d : TauCeti.ValidLieTypeIndex) (hd : ∃ m, d.1 = .suzuki m) :
    (MulAut.conj (G := d.Group)).range.index ≤ Nat.log 2 d.fieldOrder + 1 := by
  obtain ⟨a, K, _, _, ha, hKa, hcard, ⟨e⟩⟩ := sr_suz_bridge d hd
  haveI := finite_ringAut K
  have h1 := index_conj_range_le_of_cover_equiv e (ι := RingAut K)
    (fun σ => CFSG.SignalizerFunctorTheorem.NearModels.Suzuki.szFieldAut a K σ) fun β => by
      obtain ⟨γ, ⟨σ, rfl⟩, g, hg⟩ := af_suzuki_std_form a ha K hKa β
      exact ⟨σ, g, hg⟩
  have h2 := card_ringAut_le_log K
  rw [hcard] at h2
  omega

/-- Bound for the small Ree groups `²G₂`. -/
theorem outReeG2_bound (d : TauCeti.ValidLieTypeIndex) (hd : ∃ m, d.1 = .reeG2 m) :
    (MulAut.conj (G := d.Group)).range.index ≤ Nat.log 2 d.fieldOrder + 1 := by
  obtain ⟨d, hv⟩ := d
  obtain ⟨m, rfl⟩ := hd
  have hm : 1 ≤ m := by
    rw [TauCeti.LieTypeIndex.valid_iff, TauCeti.LieTypeIndex.inStandardRange_iff] at hv
    exact hv.1
  have hcard : Nat.card (GaloisField 3 (2 * m + 1)) = 3 ^ (2 * m + 1) :=
    GaloisField.card 3 (2 * m + 1) (by omega)
  haveI : CharP (GaloisField 3 (2 * m + 1)) ReeTag.G2.prime :=
    CFSG.AGLEmbedding.ReeModel.instCharPGaloisFieldG2 _
  obtain ⟨e⟩ := CFSG.AGLEmbedding.ReeModel.nonempty_reeGamma_equiv m hm hv
  haveI := finite_ringAut (GaloisField 3 (2 * m + 1))
  have h1 := index_conj_range_le_of_cover_equiv e.symm
    (ι := RingAut (GaloisField 3 (2 * m + 1)))
    (fun σ => ReeTag.G2.reeGammaFieldAut (GaloisField 3 (2 * m + 1)) m σ) fun β => by
      obtain ⟨γ, ⟨σ, rfl⟩, g, hg⟩ := af_reeG2_std_form m hm _ hcard β
      exact ⟨σ, g, hg⟩
  have h2 := card_ringAut_le_log (GaloisField 3 (2 * m + 1))
  have hlog : Nat.log 2 (Nat.card (GaloisField 3 (2 * m + 1))) ≤
      Nat.log 2 (TauCeti.ValidLieTypeIndex.fieldOrder ⟨.reeG2 m, hv⟩) := by
    rw [hcard, TauCeti.ValidLieTypeIndex.fieldOrder, TauCeti.LieTypeIndex.fieldOrder_reeG2]
  omega

/-- Bound for the Ree groups `²F₄`. -/
theorem outReeF4_bound (d : TauCeti.ValidLieTypeIndex) (hd : ∃ m, d.1 = .reeF4 m) :
    (MulAut.conj (G := d.Group)).range.index ≤ Nat.log 2 d.fieldOrder + 1 := by
  obtain ⟨a, K, _, _, _, ha, hKa, hcard, ⟨e⟩⟩ := sr_f4_bridge d hd
  haveI := finite_ringAut K
  have h1 := index_conj_range_le_of_cover_equiv e.symm (ι := RingAut K)
    (fun σ => ReeTag.F4.reeGammaFieldAut K a σ) fun β => by
      obtain ⟨γ, ⟨σ, rfl⟩, g, hg⟩ := af_reeF4_std_form a ha K hKa β
      exact ⟨σ, g, hg⟩
  have h2 := card_ringAut_le_log K
  rw [hcard] at h2
  omega

end SuzukiRee

/-- **`|Out S| = O(log q)` for the exceptional, Suzuki, Ree and Tits groups**:
`|Aut S : Inn S| ≤ C (log₂ q + 1)` for every non-classical Lie-type index. -/
theorem index_conj_range_le_exceptional : ∃ C : ℕ, ∀ d : TauCeti.ValidLieTypeIndex,
    ¬ NikolovSegal.Quasisimple.LieOut.IsClassicalIdx d.1 →
    (MulAut.conj (G := d.Group)).range.index ≤ C * (Nat.log 2 d.fieldOrder + 1) := by
  obtain ⟨N, -, hN⟩ := NikolovSegal.Quasisimple.LieOut.lie_outer_index_le_main 3
  refine ⟨N + 1458, fun d hc => ?_⟩
  by_cases hs : d.fieldOrder ≤ 3
  · have := hN d hs
    nlinarith [Nat.zero_le (Nat.log 2 d.fieldOrder)]
  · push Not at hs
    have hb : (MulAut.conj (G := d.Group)).range.index ≤ 1458 * (Nat.log 2 d.fieldOrder + 1) := by
      obtain ⟨idx, hv⟩ := d
      cases idx
      all_goals first | exact absurd trivial hc | skip
      · next q => exact outE_bound ⟨_, hv⟩ (Or.inl ⟨q, rfl⟩)
      · next q => exact outE_bound ⟨_, hv⟩ (Or.inr (Or.inl ⟨q, rfl⟩))
      · next q => exact outE_bound ⟨_, hv⟩ (Or.inr (Or.inr ⟨q, rfl⟩))
      · next q => exact (outFG_bound ⟨_, hv⟩ (Or.inl ⟨q, rfl⟩) hs).trans (by omega)
      · next q => exact (outFG_bound ⟨_, hv⟩ (Or.inr ⟨q, rfl⟩) hs).trans (by omega)
      · next q => exact (outTw_bound ⟨_, hv⟩ (Or.inl ⟨q, rfl⟩)).trans (by omega)
      · next q => exact (outTw_bound ⟨_, hv⟩ (Or.inr ⟨q, rfl⟩)).trans (by omega)
      · next m => exact (outSuz_bound ⟨_, hv⟩ ⟨m, rfl⟩).trans (by omega)
      · next m => exact (outReeG2_bound ⟨_, hv⟩ ⟨m, rfl⟩).trans (by omega)
      · next m => exact (outReeF4_bound ⟨_, hv⟩ ⟨m, rfl⟩).trans (by omega)
      · exfalso
        simp [TauCeti.ValidLieTypeIndex.fieldOrder] at hs
    nlinarith [Nat.zero_le (Nat.log 2 d.fieldOrder)]

end NikolovSegal.KeyThm.T1
