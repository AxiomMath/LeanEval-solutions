module

public import LeanEval.Ore.Sporadic.M3B.UPure4

/-!
# u-pure 2-groups, part 5: no `2³` of u-type involutions, and faithfulness on `V₋(d)`

Setting: `V` is 12-dimensional over `𝔽₃` with an alternating nondegenerate form `B`; all maps are
`B`-isometries. "u-type" involution: fixed space of dimension 8.

* `no_rank3`: three commuting u-type involutions `d, e, f` with `f ∉ ⟨d, e⟩` (so all seven
  non-trivial products are u-type) cannot exist.
* `neg_eq_bot_of_trivial`: a u-type involution `x ≠ d` commuting with the u-type involution `d`
  (with `xd` u-type) is not trivial on `V₋(d)`.
-/

@[expose] public section

namespace CFSG.LeanEval.Ore.M3B.UPure

open Module

variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {B : LinearMap.BilinForm K V}

/-- `W` split by two commuting involutions, in the fixed piece order
`(++), (+-), (-+), (--)`. -/
theorem finrank_split4 {d e : V →ₗ[K] V} (hd : d * d = 1) (he : e * e = 1) (hde : d * e = e * d)
    (W : Submodule K V) (hWd : ∀ v ∈ W, d v ∈ W) (hWe : ∀ v ∈ W, e v ∈ W) :
    finrank K (fixS d ⊓ fixS e ⊓ W : Submodule K V) +
        finrank K (fixS d ⊓ negS e ⊓ W : Submodule K V) +
        finrank K (negS d ⊓ fixS e ⊓ W : Submodule K V) +
        finrank K (negS d ⊓ negS e ⊓ W : Submodule K V) = finrank K W := by
  have hed : e * d = d * e := hde.symm
  have s0 := finrank_split hd W hWd
  have s1 := finrank_split he (W ⊓ fixS d) (fun v hv => ⟨hWe v hv.1, fixS_stable hde hv.2⟩)
  have s2 := finrank_split he (W ⊓ negS d) (fun v hv => ⟨hWe v hv.1, negS_stable hde hv.2⟩)
  have e1 : (W ⊓ fixS d ⊓ fixS e : Submodule K V) = fixS d ⊓ fixS e ⊓ W := by
    rw [inf_comm W, inf_assoc, inf_comm W, ← inf_assoc]
  have e2 : (W ⊓ fixS d ⊓ negS e : Submodule K V) = fixS d ⊓ negS e ⊓ W := by
    rw [inf_comm W, inf_assoc, inf_comm W, ← inf_assoc]
  have e3 : (W ⊓ negS d ⊓ fixS e : Submodule K V) = negS d ⊓ fixS e ⊓ W := by
    rw [inf_comm W, inf_assoc, inf_comm W, ← inf_assoc]
  have e4 : (W ⊓ negS d ⊓ negS e : Submodule K V) = negS d ⊓ negS e ⊓ W := by
    rw [inf_comm W, inf_assoc, inf_comm W, ← inf_assoc]
  rw [e1, e2] at s1
  rw [e3, e4] at s2
  omega

variable {f x : V →ₗ[K] V}

/-- Where `x` acts as `+1`, `fix (f x) = fix f`. -/
theorem fix_mul_on_fix {P : Submodule K V} (hP : P ≤ fixS x) :
    (P ⊓ fixS (f * x) : Submodule K V) = P ⊓ fixS f := by
  ext v
  simp only [Submodule.mem_inf, mem_fixS, Module.End.mul_apply]
  constructor
  · rintro ⟨hv, h⟩; exact ⟨hv, by rwa [mem_fixS.mp (hP hv)] at h⟩
  · rintro ⟨hv, h⟩; exact ⟨hv, by rw [mem_fixS.mp (hP hv), h]⟩

/-- Where `x` acts as `-1`, `fix (f x) = neg f`. -/
theorem fix_mul_on_neg {P : Submodule K V} (hP : P ≤ negS x) :
    (P ⊓ fixS (f * x) : Submodule K V) = P ⊓ negS f := by
  ext v
  simp only [Submodule.mem_inf, mem_fixS, mem_negS, Module.End.mul_apply]
  constructor
  · rintro ⟨hv, h⟩
    refine ⟨hv, ?_⟩
    rw [mem_negS.mp (hP hv), map_neg] at h
    exact neg_eq_iff_eq_neg.mp h
  · rintro ⟨hv, h⟩; exact ⟨hv, by rw [mem_negS.mp (hP hv), map_neg, h, neg_neg]⟩

/-- Sign of an involution on a 2-dimensional piece, as a dimension. -/
theorem piece_eps (hA : Alt B) {P : Submodule K V} (hP2 : finrank K P = 2) (hN : NondegOn B P)
    (hp : Pres B f) (hfP : ∀ v ∈ P, f v ∈ P) (hff : f * f = 1) :
    (finrank K (P ⊓ fixS f : Submodule K V) = 0 ∨ finrank K (P ⊓ fixS f : Submodule K V) = 2) ∧
      finrank K (P ⊓ fixS f : Submodule K V) + finrank K (P ⊓ negS f : Submodule K V) = 2 := by
  have hs := finrank_split hff P hfP
  rw [hP2] at hs
  refine ⟨?_, hs⟩
  have hfv : ∀ v ∈ P, f (f v) = v := fun v _ => by simpa using congrArg (· v) hff
  rcases two_dim_inv hA hP2 hN hp hfP hfv with h | h
  · right
    have : (P ⊓ fixS f : Submodule K V) = P := by
      apply le_antisymm inf_le_left
      intro v hv; exact ⟨hv, mem_fixS.mpr (h v hv)⟩
    rw [this, hP2]
  · left
    have : (P ⊓ fixS f : Submodule K V) = ⊥ := by
      rw [eq_bot_iff]
      intro v hv
      have h1 := mem_fixS.mp hv.2
      rw [h v hv.1] at h1
      exact (Submodule.mem_bot K).mpr (eq_zero_of_add_self (by
        nth_rewrite 2 [← h1]; exact add_neg_cancel v))
    rw [this, finrank_bot]

theorem inv_on (hx : x * x = 1) (W : Submodule K V) : ∀ v ∈ W, x (x v) = v :=
  fun v _ => by simpa using congrArg (· v) hx

/-- Data of a Klein four group `⟨d, e⟩` of commuting u-type isometric involutions. -/
structure KleinData (B : LinearMap.BilinForm K V) (d e : V →ₗ[K] V) : Prop where
  hA : Alt B
  hN : NondegOn B ⊤
  hV : finrank K V = 12
  hd : d * d = 1
  he : e * e = 1
  hde : Commute d e
  pd : Pres B d
  pe : Pres B e
  fd : finrank K (fixS d) = 8
  fe : finrank K (fixS e) = 8
  fde : finrank K (fixS (d * e)) = 8

namespace KleinData

variable {d e : V →ₗ[K] V} (kd : KleinData B d e)
include kd

theorem dims :
    finrank K (fixS d ⊓ fixS e : Submodule K V) = 6 ∧
      finrank K (fixS d ⊓ negS e : Submodule K V) = 2 ∧
      finrank K (negS d ⊓ fixS e : Submodule K V) = 2 ∧
      finrank K (negS d ⊓ negS e : Submodule K V) = 2 :=
  klein_dims kd.hV kd.hd kd.he kd.hde.eq kd.fd kd.fe kd.fde

theorem nondeg_fix_d : NondegOn B (fixS d) := by
  have := nondeg_inf_fixS kd.hA kd.pd kd.hN (fun _ _ => Submodule.mem_top) (inv_on kd.hd ⊤)
  rwa [top_inf_eq] at this

theorem nondeg_neg_d : NondegOn B (negS d) := by
  have := nondeg_inf_negS kd.hA kd.pd kd.hN (fun _ _ => Submodule.mem_top) (inv_on kd.hd ⊤)
  rwa [top_inf_eq] at this

theorem nondeg_P1 : NondegOn B (fixS d ⊓ negS e) :=
  nondeg_inf_negS kd.hA kd.pe kd.nondeg_fix_d (fun _ hv => fixS_stable kd.hde.eq hv)
    (inv_on kd.he _)

theorem nondeg_P2 : NondegOn B (negS d ⊓ fixS e) :=
  nondeg_inf_fixS kd.hA kd.pe kd.nondeg_neg_d (fun _ hv => negS_stable kd.hde.eq hv)
    (inv_on kd.he _)

theorem nondeg_P3 : NondegOn B (negS d ⊓ negS e) :=
  nondeg_inf_negS kd.hA kd.pe kd.nondeg_neg_d (fun _ hv => negS_stable kd.hde.eq hv)
    (inv_on kd.he _)

end KleinData

theorem stable_ff {a b g : V →ₗ[K] V} (ha : Commute a g) (hb : Commute b g) {v : V}
    (hv : v ∈ (fixS a ⊓ fixS b : Submodule K V)) : g v ∈ (fixS a ⊓ fixS b : Submodule K V) :=
  ⟨fixS_stable ha.eq hv.1, fixS_stable hb.eq hv.2⟩

theorem stable_fn {a b g : V →ₗ[K] V} (ha : Commute a g) (hb : Commute b g) {v : V}
    (hv : v ∈ (fixS a ⊓ negS b : Submodule K V)) : g v ∈ (fixS a ⊓ negS b : Submodule K V) :=
  ⟨fixS_stable ha.eq hv.1, negS_stable hb.eq hv.2⟩

theorem stable_nf {a b g : V →ₗ[K] V} (ha : Commute a g) (hb : Commute b g) {v : V}
    (hv : v ∈ (negS a ⊓ fixS b : Submodule K V)) : g v ∈ (negS a ⊓ fixS b : Submodule K V) :=
  ⟨negS_stable ha.eq hv.1, fixS_stable hb.eq hv.2⟩

theorem stable_nn {a b g : V →ₗ[K] V} (ha : Commute a g) (hb : Commute b g) {v : V}
    (hv : v ∈ (negS a ⊓ negS b : Submodule K V)) : g v ∈ (negS a ⊓ negS b : Submodule K V) :=
  ⟨negS_stable ha.eq hv.1, negS_stable hb.eq hv.2⟩

theorem le_fix_mul_ff {a b : V →ₗ[K] V} : (fixS a ⊓ fixS b : Submodule K V) ≤ fixS (a * b) :=
  fun v hv => mem_fixS.mpr (by rw [Module.End.mul_apply, mem_fixS.mp hv.2, mem_fixS.mp hv.1])

theorem le_neg_mul_fn {a b : V →ₗ[K] V} : (fixS a ⊓ negS b : Submodule K V) ≤ negS (a * b) :=
  fun v hv => mem_negS.mpr (by rw [Module.End.mul_apply, mem_negS.mp hv.2, map_neg,
    mem_fixS.mp hv.1])

theorem le_neg_mul_nf {a b : V →ₗ[K] V} : (negS a ⊓ fixS b : Submodule K V) ≤ negS (a * b) :=
  fun v hv => mem_negS.mpr (by rw [Module.End.mul_apply, mem_fixS.mp hv.2, mem_negS.mp hv.1])

theorem le_fix_mul_nn {a b : V →ₗ[K] V} : (negS a ⊓ negS b : Submodule K V) ≤ fixS (a * b) :=
  fun v hv => mem_fixS.mpr (by rw [Module.End.mul_apply, mem_negS.mp hv.2, map_neg,
    mem_negS.mp hv.1, neg_neg])

/-- **Rank lemma.** No third u-type involution `f` outside `⟨d, e⟩` commutes with `d, e`. -/
theorem no_rank3 {d e : V →ₗ[K] V} (kd : KleinData B d e) {f : V →ₗ[K] V} (hff : f * f = 1)
    (hfd : Commute d f) (hfe : Commute e f) (pf : Pres B f)
    (h1 : finrank K (fixS f) = 8) (h2 : finrank K (fixS (f * d)) = 8)
    (h3 : finrank K (fixS (f * e)) = 8) (h4 : finrank K (fixS (f * (d * e))) = 8) : False := by
  obtain ⟨-, d1, d2, d3⟩ := kd.dims
  have p1 := piece_eps kd.hA d1 kd.nondeg_P1 pf (fun v hv => stable_fn hfd hfe hv) hff
  have p2 := piece_eps kd.hA d2 kd.nondeg_P2 pf (fun v hv => stable_nf hfd hfe hv) hff
  have p3 := piece_eps kd.hA d3 kd.nondeg_P3 pf (fun v hv => stable_nn hfd hfe hv) hff
  have hde := kd.hde
  -- split the four fixed spaces by `d, e`
  have sf := finrank_split4 kd.hd kd.he hde.eq (fixS f)
    (fun v hv => fixS_stable hfd.symm.eq hv) (fun v hv => fixS_stable hfe.symm.eq hv)
  have cd : Commute (f * d) d := hfd.symm.mul_left (Commute.refl d)
  have ce : Commute (f * d) e := hfe.symm.mul_left hde
  have sfd := finrank_split4 kd.hd kd.he hde.eq (fixS (f * d))
    (fun v hv => fixS_stable cd.eq hv) (fun v hv => fixS_stable ce.eq hv)
  have cd' : Commute (f * e) d := hfd.symm.mul_left hde.symm
  have ce' : Commute (f * e) e := hfe.symm.mul_left (Commute.refl e)
  have sfe := finrank_split4 kd.hd kd.he hde.eq (fixS (f * e))
    (fun v hv => fixS_stable cd'.eq hv) (fun v hv => fixS_stable ce'.eq hv)
  have cd'' : Commute (f * (d * e)) d :=
    hfd.symm.mul_left ((Commute.refl d).mul_left hde.symm)
  have ce'' : Commute (f * (d * e)) e :=
    hfe.symm.mul_left (hde.mul_left (Commute.refl e))
  have sfde := finrank_split4 kd.hd kd.he hde.eq (fixS (f * (d * e)))
    (fun v hv => fixS_stable cd''.eq hv) (fun v hv => fixS_stable ce''.eq hv)
  -- identify the pieces
  rw [fix_mul_on_fix (inf_le_left.trans le_rfl : (fixS d ⊓ fixS e : Submodule K V) ≤ fixS d),
    fix_mul_on_fix (inf_le_left : (fixS d ⊓ negS e : Submodule K V) ≤ fixS d),
    fix_mul_on_neg (inf_le_left : (negS d ⊓ fixS e : Submodule K V) ≤ negS d),
    fix_mul_on_neg (inf_le_left : (negS d ⊓ negS e : Submodule K V) ≤ negS d)] at sfd
  rw [fix_mul_on_fix (inf_le_right : (fixS d ⊓ fixS e : Submodule K V) ≤ fixS e),
    fix_mul_on_neg (inf_le_right : (fixS d ⊓ negS e : Submodule K V) ≤ negS e),
    fix_mul_on_fix (inf_le_right : (negS d ⊓ fixS e : Submodule K V) ≤ fixS e),
    fix_mul_on_neg (inf_le_right : (negS d ⊓ negS e : Submodule K V) ≤ negS e)] at sfe
  rw [fix_mul_on_fix (le_fix_mul_ff : (fixS d ⊓ fixS e : Submodule K V) ≤ fixS (d * e)),
    fix_mul_on_neg (le_neg_mul_fn : (fixS d ⊓ negS e : Submodule K V) ≤ negS (d * e)),
    fix_mul_on_neg (le_neg_mul_nf : (negS d ⊓ fixS e : Submodule K V) ≤ negS (d * e)),
    fix_mul_on_fix (le_fix_mul_nn : (negS d ⊓ negS e : Submodule K V) ≤ fixS (d * e))] at sfde
  omega

end CFSG.LeanEval.Ore.M3B.UPure
