module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Defs
import Mathlib.Tactic.Group

/-! # Fixed-point property, elementary part (node `rc-fpplite`; NS12 Thm `fppThm`, reductions)

* `map_finG0_le`: a surjection maps `G₀` into `Q₀` (an almost simple quotient of `Q` is one of `G`).
* `subsingleton_of_perfect_of_finG0_eq_top`: a finite perfect group with `G₀ = G` is trivial
  (otherwise a maximal normal subgroup `T` gives `G/T` non-abelian simple, i.e. almost simple).
* `exists_moves`: if `G` acts transitively on a nontrivial finite set, `K ⊴ G`, `K ≤ G₀` and
  `G = K⟨Y⟩ = G'⟨Y⟩`, then some `y ∈ Y` moves a point (else the image `P` of `G` in `Perm Ω` is
  the image of `K`, so `P₀ = P`, and `P = P'`; so `P = 1`, contradicting transitivity). -/

public section

namespace NikolovSegal.RelComm

universe u v

theorem isAlmostSimple_of_mulEquiv {A : Type u} {B : Type v} [Group A] [Group B] (e : A ≃* B)
    (h : IsAlmostSimple A) : IsAlmostSimple B := by
  obtain ⟨S, hSn, hSs, hSc, hSz⟩ := h
  refine ⟨S.map e.toMonoidHom, hSn.map e.toMonoidHom e.surjective, ?_, ?_, ?_⟩
  · exact MulEquiv.isSimpleGroup (S.equivMapOfInjective e.toMonoidHom e.injective).symm
  · intro hc
    apply hSc
    refine ⟨⟨fun a b => ?_⟩⟩
    have := hc.is_comm.comm ⟨e a, Subgroup.mem_map_of_mem _ a.2⟩ ⟨e b, Subgroup.mem_map_of_mem _ b.2⟩
    apply Subtype.ext
    apply e.injective
    have := congrArg Subtype.val this
    simpa only [Subgroup.coe_mul, map_mul] using this
  · rw [eq_bot_iff]
    intro x hx
    rw [Subgroup.mem_bot]
    have : e.symm x ∈ Subgroup.centralizer (S : Set A) := by
      intro s hs
      have h1 := Subgroup.mem_centralizer_iff.1 hx (e s) ⟨s, hs, rfl⟩
      have := congrArg e.symm h1
      simpa using this
    rw [hSz] at this
    have h3 : e.symm x = 1 := this
    simpa using congrArg e h3

theorem map_finG0_le' {G : Type u} [Group G] {Q : Type v} [Group Q] (f : G →* Q)
    (hf : Function.Surjective f) : (finG0 G).map f ≤ finG0 Q := by
  rintro _ ⟨g, hg, rfl⟩
  replace hg : g ∈ finG0 G := hg
  unfold finG0 at hg ⊢
  rw [Subgroup.mem_iInf]
  intro T
  rw [Subgroup.mem_iInf]
  intro hT
  obtain ⟨hTn, hT⟩ := hT
  have hker : ((QuotientGroup.mk' T).comp f).ker = T.comap f := by
    ext x; simp [MonoidHom.mem_ker, QuotientGroup.eq_one_iff]
  have e := QuotientGroup.quotientKerEquivOfSurjective ((QuotientGroup.mk' T).comp f)
    ((QuotientGroup.mk'_surjective T).comp hf)
  have e2 := (QuotientGroup.quotientMulEquivOfEq hker).symm.trans e
  rw [Subgroup.mem_iInf] at hg
  have := hg (T.comap f)
  rw [Subgroup.mem_iInf] at this
  exact this ⟨hTn.comap f, isAlmostSimple_of_mulEquiv e2.symm hT⟩

theorem map_finG0_le {G : Type u} [Group G] {Q : Type u} [Group Q] (f : G →* Q)
    (hf : Function.Surjective f) : (finG0 G).map f ≤ finG0 Q := map_finG0_le' f hf

theorem isAlmostSimple_of_simple (Q : Type u) [Group Q] [IsSimpleGroup Q]
    (hQ : ¬ IsMulCommutative Q) : IsAlmostSimple Q := by
  refine ⟨⊤, inferInstance, ?_, ?_, ?_⟩
  · exact MulEquiv.isSimpleGroup (Subgroup.topEquiv (G := Q))
  · intro h; exact hQ ⟨⟨fun a b => by
      have := h.is_comm.comm ⟨a, trivial⟩ ⟨b, trivial⟩
      simpa [Subtype.ext_iff] using this⟩⟩
  · have hc : Subgroup.centralizer ((⊤ : Subgroup Q) : Set Q) = Subgroup.center Q := by
      ext x; simp [Subgroup.mem_centralizer_iff, Subgroup.mem_center_iff, eq_comm]
    rw [hc]
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center Q) with h | h
    · exact h
    · exfalso; apply hQ
      refine ⟨⟨fun a b => ?_⟩⟩
      have : a ∈ Subgroup.center Q := h ▸ Subgroup.mem_top a
      exact (Subgroup.mem_center_iff.1 this b).symm

theorem subsingleton_of_perfect_of_finG0_eq_top {G : Type u} [Group G] [Finite G]
    (h1 : commutator G = ⊤) (h2 : finG0 G = ⊤) : Subsingleton G := by
  by_contra hns
  rw [not_subsingleton_iff_nontrivial] at hns
  obtain ⟨T, hTn, hTtop, hTmax⟩ : ∃ T : Subgroup G, T.Normal ∧ T ≠ ⊤ ∧
      ∀ U : Subgroup G, U.Normal → T < U → U = ⊤ := by
    haveI : Finite (Subgroup G) :=
      Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
    have : {T : Subgroup G | T.Normal ∧ T ≠ ⊤}.Nonempty :=
      ⟨⊥, inferInstance, bot_ne_top⟩
    obtain ⟨T, ⟨hn, ht⟩, hmax⟩ := Set.Finite.exists_maximalFor id _ (Set.toFinite _) this
    refine ⟨T, hn, ht, fun U hU hTU => ?_⟩
    by_contra hUt
    exact absurd (hmax ⟨hU, hUt⟩ hTU.le) (not_le_of_gt hTU)
  haveI := hTn
  haveI : Nontrivial (G ⧸ T) := by
    obtain ⟨g, hg⟩ : ∃ g, g ∉ T := by
      by_contra hc; push Not at hc; exact hTtop (Subgroup.eq_top_iff' T |>.2 hc)
    exact ⟨⟨(g : G ⧸ T), 1, fun h => hg (QuotientGroup.eq_one_iff g |>.1 h)⟩⟩
  haveI : IsSimpleGroup (G ⧸ T) := by
    refine ⟨fun H hH => ?_⟩
    have hU : (H.comap (QuotientGroup.mk' T)).Normal := hH.comap _
    have hTU : T ≤ H.comap (QuotientGroup.mk' T) := fun t ht => by
      show QuotientGroup.mk' T t ∈ H
      rw [show QuotientGroup.mk' T t = 1 from (QuotientGroup.eq_one_iff t).2 ht]
      exact H.one_mem
    have hHeq : (H.comap (QuotientGroup.mk' T)).map (QuotientGroup.mk' T) = H :=
      Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective T) H
    rcases hTU.lt_or_eq with hlt | heq
    · right
      rw [← hHeq, hTmax _ hU hlt, Subgroup.map_top, MonoidHom.range_eq_top]
      exact QuotientGroup.mk'_surjective T
    · left
      rw [← hHeq, ← heq, QuotientGroup.map_mk'_self]
  have hnc : ¬ IsMulCommutative (G ⧸ T) := by
    intro hc
    apply hTtop
    rw [eq_top_iff, ← h1]
    rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _
    rw [← QuotientGroup.eq_one_iff]
    have hcm := hc.is_comm.comm (a : G ⧸ T) (b : G ⧸ T)
    simp only [commutatorElement_def, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    calc (a : G ⧸ T) * b * (a : G ⧸ T)⁻¹ * (b : G ⧸ T)⁻¹
        = (b : G ⧸ T) * a * (a : G ⧸ T)⁻¹ * (b : G ⧸ T)⁻¹ := by rw [hcm]
      _ = 1 := by group
  have hAS := isAlmostSimple_of_simple (G ⧸ T) hnc
  have : finG0 G ≤ T := by
    unfold finG0
    exact iInf₂_le T ⟨hTn, hAS⟩
  rw [h2] at this
  exact hTtop (top_le_iff.1 this)

theorem exists_moves {G : Type u} [Group G] [Finite G] {Ω : Type v} [MulAction G Ω] [Finite Ω]
    [Nontrivial Ω] [MulAction.IsPretransitive G Ω] (K : Subgroup G) (hK : K.Normal)
    (hK0 : K ≤ finG0 G) {r : ℕ} (y : Fin r → G)
    (h1 : K ⊔ Subgroup.closure (Set.range y) = ⊤)
    (h2 : commutator G ⊔ Subgroup.closure (Set.range y) = ⊤) :
    ∃ i : Fin r, ∃ ω : Ω, y i • ω ≠ ω := by
  by_contra hno
  push Not at hno
  let φ : G →* Equiv.Perm Ω := MulAction.toPermHom G Ω
  let P := φ.range
  let ψ : G →* P := φ.rangeRestrict
  have hψ : Function.Surjective ψ := φ.rangeRestrict_surjective
  have hcl : Subgroup.closure (Set.range y) ≤ ψ.ker := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker]
    apply Subtype.ext
    ext ω
    exact hno i ω
  have hmap : ∀ N : Subgroup G, N ⊔ Subgroup.closure (Set.range y) = ⊤ → N.map ψ = ⊤ := by
    intro N hN
    have h3 : (N ⊔ Subgroup.closure (Set.range y)).map ψ = N.map ψ ⊔ (Subgroup.closure (Set.range y)).map ψ :=
      Subgroup.map_sup _ _ _
    rw [(Subgroup.map_eq_bot_iff _).2 hcl, sup_bot_eq, hN,
      Subgroup.map_top, MonoidHom.range_eq_top.2 hψ] at h3
    exact h3.symm
  have hmapK := hmap K h1
  have hmapC := hmap _ h2
  have hP0 : finG0 P = ⊤ := by
    rw [eq_top_iff, ← hmapK]
    exact (Subgroup.map_mono hK0).trans (map_finG0_le' ψ hψ)
  have hPc : commutator P = ⊤ := by
    have : (commutator G).map ψ = commutator P := by
      rw [commutator_def, commutator_def, Subgroup.map_commutator, Subgroup.map_top,
        MonoidHom.range_eq_top.2 hψ]
    rw [← this, hmapC]
  haveI := subsingleton_of_perfect_of_finG0_eq_top hPc hP0
  obtain ⟨a, b, hab⟩ := exists_pair_ne Ω
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G a b
  have : ψ g = 1 := Subsingleton.elim _ _
  have h3 : g • a = a := by
    have := congrArg (fun p : P => (p : Equiv.Perm Ω) a) this
    exact this
  exact hab (hg ▸ h3.symm)

end NikolovSegal.RelComm
