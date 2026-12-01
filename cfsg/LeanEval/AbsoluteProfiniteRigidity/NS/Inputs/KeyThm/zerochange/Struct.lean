module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.QMN
public import Mathlib.GroupTheory.Abelianization.Defs

/-! # Structure of a quasi-minimal normal subgroup `N` with `[N,N] ≤ Z ≤ Z(G)` — node
`kt-zerochange` -/

public section

namespace NikolovSegal.KeyThm

universe u

variable {G : Type u} [Group G]

/-- `N/Z` is an elementary abelian `p`-group (it is abelian as `[N,N] ≤ Z`, and its `p`-torsion
is a nontrivial normal subgroup of `G` between `Z` and `N`). -/
theorem exists_prime_pow_mem [Finite G] {N Z : Subgroup G} (hN : IsQMN N) (hZ : IsZOf N Z)
    (hN'Z : ⁅N, N⁆ ≤ Z) : ∃ p : ℕ, p.Prime ∧ ∀ n ∈ N, n ^ p ∈ Z := by
  obtain ⟨hNn, -, -, -⟩ := hN
  obtain ⟨hZn, hZN, hmax⟩ := hZ
  haveI := hNn
  haveI := hZn
  have hcomm : ∀ x y : N, Commute (QuotientGroup.mk (s := Z.subgroupOf N) x)
      (QuotientGroup.mk (s := Z.subgroupOf N) y) := by
    intro x y
    show _ * _ = _ * _
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq, Subgroup.mem_subgroupOf]
    have h := hN'Z (Subgroup.commutator_mem_commutator (y⁻¹).2 (x⁻¹).2)
    rw [commutatorElement_def] at h
    convert h using 1
    simp [mul_assoc]
  have hidx : Nat.card (N ⧸ Z.subgroupOf N) ≠ 1 := by
    intro h
    have h1 : (Z.subgroupOf N).index = 1 := by rwa [Subgroup.index]
    rw [Subgroup.index_eq_one, Subgroup.subgroupOf_eq_top] at h1
    exact absurd hZN (not_lt_of_ge h1)
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hidx
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨q, hq⟩ := exists_prime_orderOf_dvd_card' (G := N ⧸ Z.subgroupOf N) p hpd
  obtain ⟨n0, rfl⟩ := QuotientGroup.mk_surjective q
  have key : ∀ x : N, ((x : G) ^ p ∈ Z) ↔ (QuotientGroup.mk (s := Z.subgroupOf N) x) ^ p = 1 := by
    intro x
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    rfl
  let Ω : Subgroup G :=
    { carrier := {g | ∃ h : g ∈ N, (⟨g, h⟩ : N) ^ p ∈ Z.subgroupOf N}
      mul_mem' := by
        rintro g g' ⟨hg, h1⟩ ⟨hg', h2⟩
        refine ⟨N.mul_mem hg hg', ?_⟩
        have h1' := (key ⟨g, hg⟩).1 h1
        have h2' := (key ⟨g', hg'⟩).1 h2
        rw [Subgroup.mem_subgroupOf] at *
        apply (key ⟨g * g', N.mul_mem hg hg'⟩).2
        have : (QuotientGroup.mk (s := Z.subgroupOf N) (⟨g * g', N.mul_mem hg hg'⟩ : N)) =
            QuotientGroup.mk ⟨g, hg⟩ * QuotientGroup.mk ⟨g', hg'⟩ := rfl
        rw [this, (hcomm ⟨g, hg⟩ ⟨g', hg'⟩).mul_pow, h1', h2', one_mul]
      one_mem' := ⟨N.one_mem, by rw [Subgroup.mem_subgroupOf]; simp⟩
      inv_mem' := by
        rintro g ⟨hg, h1⟩
        refine ⟨N.inv_mem hg, ?_⟩
        have h1' := (key ⟨g, hg⟩).1 (by simpa [Subgroup.mem_subgroupOf] using h1)
        rw [Subgroup.mem_subgroupOf]
        apply (key ⟨g⁻¹, N.inv_mem hg⟩).2
        have : (QuotientGroup.mk (s := Z.subgroupOf N) (⟨g⁻¹, N.inv_mem hg⟩ : N)) =
            (QuotientGroup.mk ⟨g, hg⟩)⁻¹ := rfl
        rw [this, inv_pow, h1', inv_one] }
  have memΩ : ∀ g, g ∈ Ω ↔ g ∈ N ∧ g ^ p ∈ Z := by
    intro g
    constructor
    · rintro ⟨hg, h⟩
      exact ⟨hg, by simpa [Subgroup.mem_subgroupOf] using h⟩
    · rintro ⟨hg, h⟩
      exact ⟨hg, by simpa [Subgroup.mem_subgroupOf] using h⟩
  haveI : Ω.Normal := ⟨by
    intro n hn g
    rw [memΩ] at *
    refine ⟨hNn.conj_mem _ hn.1 g, ?_⟩
    rw [conj_pow]
    exact hZn.conj_mem _ hn.2 g⟩
  have hΩN : Ω ≤ N := fun g hg => ((memΩ g).1 hg).1
  have hn0 : (n0 : G) ∈ Ω := by
    rw [memΩ]
    refine ⟨n0.2, (key n0).2 ?_⟩
    rw [← hq]; exact pow_orderOf_eq_one _
  have hn0Z : (n0 : G) ∉ Z := by
    intro h
    have : (QuotientGroup.mk (s := Z.subgroupOf N) n0) = 1 :=
      (QuotientGroup.eq_one_iff _).2 h
    rw [this, orderOf_one] at hq
    exact hp.one_lt.ne hq
  refine ⟨p, hp, ?_⟩
  have hNΩ : N ≤ Ω := by
    by_contra hnot
    have hlt : Ω < N := lt_of_le_of_ne hΩN (fun h => hnot (h ▸ le_rfl))
    exact hn0Z (hmax Ω inferInstance hlt hn0)
  intro n hn
  exact ((memΩ n).1 (hNΩ hn)).2

/-- `|[N,N]| ≤ |N/Z|`: for `a ∈ N ∖ Z`, `b ↦ [a,b]` maps `N` onto a subgroup containing all
`[a^g, b]`, and the `a ∈ N` with `[a,N] ≤ S` form a normal subgroup between `Z` and `N`, hence
`= N`. -/
theorem conj_central_aux {c : G} (hc : ∀ g : G, g * c = c * g) (g : G) :
    g⁻¹ * c * g = c := by
  calc g⁻¹ * c * g = g⁻¹ * (c * g) := by group
    _ = g⁻¹ * (g * c) := by rw [hc g]
    _ = c := by group

theorem conj_central_aux' {c : G} (hc : ∀ g : G, g * c = c * g) (g : G) :
    g * c * g⁻¹ = c := by
  rw [hc g, mul_assoc, mul_inv_cancel, mul_one]

theorem pcomm_mul_aux (a x y : G) :
    pcomm a (x * y) = pcomm a y * (y⁻¹ * pcomm a x * y) := by
  simp only [pcomm]; group

theorem exists_S_aux {N Z : Subgroup G} (hZc : ∀ z ∈ Z, ∀ g : G, g * z = z * g)
    (hNZ : ∀ x ∈ N, ∀ y ∈ N, pcomm x y ∈ Z) {a : G} (ha : a ∈ N) :
    ∃ S : Subgroup G, (∀ s ∈ S, s ∈ Z) ∧ ∀ s, s ∈ S ↔ ∃ b ∈ N, pcomm a b = s := by
  refine ⟨{ carrier := {s | ∃ b ∈ N, pcomm a b = s}
            mul_mem' := ?_
            one_mem' := ⟨1, N.one_mem, by simp [pcomm]⟩
            inv_mem' := ?_ }, ?_, fun s => Iff.rfl⟩
  · rintro _ _ ⟨b, hb, rfl⟩ ⟨b', hb', rfl⟩
    refine ⟨b' * b, N.mul_mem hb' hb, ?_⟩
    have : pcomm a (b' * b) = pcomm a b * (b⁻¹ * pcomm a b' * b) := by simp only [pcomm]; group
    rw [this, conj_central_aux (hZc _ (hNZ a ha b' hb'))]
  · rintro _ ⟨b, hb, rfl⟩
    refine ⟨b⁻¹, N.inv_mem hb, ?_⟩
    have : pcomm a b⁻¹ = b * (pcomm a b)⁻¹ * b⁻¹ := by simp only [pcomm]; group
    rw [this]
    apply conj_central_aux'
    intro g
    have := hZc _ (hNZ a ha b hb) g
    exact (show Commute g (pcomm a b) from this).inv_right
  · rintro _ ⟨b, hb, rfl⟩
    exact hNZ a ha b hb

theorem exists_P_aux {N Z : Subgroup G} (hZc : ∀ z ∈ Z, ∀ g : G, g * z = z * g)
    (hNZ : ∀ x ∈ N, ∀ y ∈ N, pcomm x y ∈ Z) (S : Subgroup G) (hS : ∀ s ∈ S, s ∈ Z) :
    ∃ P : Subgroup G, ∀ x, x ∈ P ↔ x ∈ N ∧ ∀ b ∈ N, pcomm x b ∈ S := by
  refine ⟨{ carrier := {x | x ∈ N ∧ ∀ b ∈ N, pcomm x b ∈ S}
            mul_mem' := ?_
            one_mem' := ⟨N.one_mem, fun b _ => by simp [pcomm]⟩
            inv_mem' := ?_ }, fun x => Iff.rfl⟩
  · rintro x x' ⟨hx, h1⟩ ⟨hx', h2⟩
    refine ⟨N.mul_mem hx hx', fun b hb => ?_⟩
    have : pcomm (x * x') b = x'⁻¹ * pcomm x b * x' * pcomm x' b := by simp only [pcomm]; group
    rw [this, conj_central_aux (hZc _ (hS _ (h1 b hb)))]
    exact S.mul_mem (h1 b hb) (h2 b hb)
  · rintro x ⟨hx, h1⟩
    refine ⟨N.inv_mem hx, fun b hb => ?_⟩
    have : pcomm x⁻¹ b = x * (pcomm x b)⁻¹ * x⁻¹ := by simp only [pcomm]; group
    rw [this]
    have hc : ∀ g : G, g * (pcomm x b)⁻¹ = (pcomm x b)⁻¹ * g := by
      intro g
      have := hZc _ (hS _ (h1 b hb)) g
      exact (show Commute g (pcomm x b) from this).inv_right
    rw [conj_central_aux' hc]
    exact S.inv_mem (h1 b hb)

theorem card_commutator_le [Finite G] {N Z : Subgroup G} [N.Normal] [Z.Normal] (hN : IsQMN N)
    (hZ : IsZOf N Z) (hZc : ⁅Z, (⊤ : Subgroup G)⁆ = ⊥) (hN'Z : ⁅N, N⁆ ≤ Z) :
    Nat.card (⁅N, N⁆ : Subgroup G) ≤ Nat.card (N ⧸ Z.subgroupOf N) := by
  obtain ⟨hZn, hZN, hmax⟩ := hZ
  have hZc' : ∀ z ∈ Z, ∀ g : G, g * z = z * g := by
    intro z hz g
    have h : ⁅Z, (⊤ : Subgroup G)⁆ ≤ ⊥ := hZc.le
    rw [Subgroup.commutator_le] at h
    have := h z hz g trivial
    rw [Subgroup.mem_bot, commutatorElement_def] at this
    have h2 : z * g = g * z := by
      calc z * g = (z * g * z⁻¹ * g⁻¹) * (g * z) := by group
        _ = g * z := by rw [this, one_mul]
    exact h2.symm
  have hNZ : ∀ x ∈ N, ∀ y ∈ N, pcomm x y ∈ Z := by
    intro x hx y hy
    have h := hN'Z (Subgroup.commutator_mem_commutator (N.inv_mem hx) (N.inv_mem hy))
    rw [commutatorElement_def] at h
    simpa [pcomm, mul_assoc] using h
  obtain ⟨a, haN, haZ⟩ := SetLike.exists_of_lt hZN
  obtain ⟨S, hSZ, hS⟩ := exists_S_aux hZc' hNZ haN
  obtain ⟨P, hP⟩ := exists_P_aux hZc' hNZ S hSZ
  have hZP : Z ≤ P := by
    intro z hz
    rw [hP]
    refine ⟨hZN.le hz, fun b _ => ?_⟩
    have : pcomm z b = 1 := by
      have h := hZc' z hz b
      have : pcomm z b = (b * z)⁻¹ * (z * b) := by simp only [pcomm]; group
      rw [this, h]; simp
    rw [this]; exact S.one_mem
  have hconj : ∀ g : G, g * a * g⁻¹ ∈ P := by
    intro g
    rw [hP]
    refine ⟨‹N.Normal›.conj_mem _ haN g, fun b hb => ?_⟩
    have hb' : g⁻¹ * b * g ∈ N := by
      simpa using ‹N.Normal›.conj_mem b hb g⁻¹
    have : pcomm (g * a * g⁻¹) b = g * pcomm a (g⁻¹ * b * g) * g⁻¹ := by
      simp only [pcomm]; group
    rw [this, conj_central_aux' (hZc' _ (hNZ a haN _ hb'))]
    exact (hS _).2 ⟨_, hb', rfl⟩
  have hCP : Subgroup.normalClosure {a} ≤ P := by
    unfold Subgroup.normalClosure
    refine (Subgroup.closure_le P).2 ?_
    intro x hx
    obtain ⟨y, hy, hxy⟩ := Group.mem_conjugatesOfSet_iff.1 hx
    rw [Set.mem_singleton_iff] at hy
    subst hy
    obtain ⟨c, rfl⟩ := isConj_iff.1 hxy
    exact hconj c
  have hPN : P ≤ N := fun x hx => ((hP x).1 hx).1
  have hCN : Subgroup.normalClosure {a} ⊔ Z ≤ N :=
    sup_le (Subgroup.normalClosure_le_normal (by simpa using haN)) hZN.le
  have hNP : N ≤ P := by
    have hCP' : Subgroup.normalClosure {a} ⊔ Z ≤ P := sup_le hCP hZP
    by_contra hnot
    have hlt : Subgroup.normalClosure {a} ⊔ Z < N := by
      refine lt_of_le_of_ne hCN fun h => hnot ?_
      rw [← h]; exact hCP'
    have := hmax _ inferInstance hlt
    have hmem : a ∈ Subgroup.normalClosure {a} ⊔ Z :=
      Subgroup.mem_sup_left (Subgroup.subset_normalClosure (Set.mem_singleton a))
    exact haZ (this hmem)
  have hcN : ⁅N, N⁆ ≤ S := by
    rw [Subgroup.commutator_le]
    intro x hx y hy
    have := ((hP x⁻¹).1 (P.inv_mem (hNP hx))).2 y⁻¹ (N.inv_mem hy)
    rw [commutatorElement_def]
    simpa [pcomm, mul_assoc] using this
  refine le_trans (Subgroup.card_le_of_le hcN) ?_
  let f : N ⧸ Z.subgroupOf N → S := Quotient.lift (s := QuotientGroup.leftRel (Z.subgroupOf N))
    (fun b : N => (⟨pcomm a b, (hS _).2 ⟨b, b.2, rfl⟩⟩ : S)) (by
      intro b b' hbb
      have hbb := QuotientGroup.leftRel_apply.1 hbb
      rw [Subgroup.mem_subgroupOf] at hbb
      apply Subtype.ext
      show pcomm a b = pcomm a b'
      have hz := hZc' ((b : G)⁻¹ * b') (by simpa using hbb) a
      have e1 : pcomm a (b : G) = pcomm a (b : G) := rfl
      have hb' : (b' : G) = b * ((b : G)⁻¹ * b') := by group
      have hpz : pcomm a ((b : G)⁻¹ * b') = 1 := by
        have : pcomm a ((b : G)⁻¹ * b') = (((b : G)⁻¹ * b') * a)⁻¹ * (a * ((b : G)⁻¹ * b')) := by
          simp only [pcomm]; group
        rw [this, hz]; group
      have : pcomm a (b' : G) = pcomm a ((b : G)⁻¹ * b') * (((b : G)⁻¹ * b')⁻¹ * pcomm a b *
          ((b : G)⁻¹ * b')) := by
        have := pcomm_mul_aux a (b : G) ((b : G)⁻¹ * b')
        rwa [mul_inv_cancel_left] at this
      rw [this, hpz, conj_central_aux (hZc' _ (hNZ a haN b b.2)), one_mul])
  refine Nat.card_le_card_of_surjective f ?_
  rintro ⟨s, hs⟩
  obtain ⟨b, hb, rfl⟩ := (hS _).1 hs
  exact ⟨QuotientGroup.mk ⟨b, hb⟩, rfl⟩

end NikolovSegal.KeyThm
