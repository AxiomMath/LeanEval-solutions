module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.Classical.AbsIrred
public import CFSG.RankThree.PerfectCover.HopfCover
public import CFSG.RankThree.PerfectCover.HopfCentralCoversFinite
public import Mathlib.Algebra.Category.Grp.Basic
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.PSLAbsIrr.IsoTypesL
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.PSLAbsIrr.MultiplierQS
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.PSLAbsIrr.TensorPieces

/-!
# `PSL_n(K)`, absolutely irreducible case: isomorphism types of the lifts

Overlay for `NikolovSegal.MS.PSL.isoTypes_lift_le_nonabelian`.  We prove
`isoTypes_lift_le_nonabelian'` from two sub-lemmas (sorried, one task each):

* `centralExt_types_le` (no CFSG): central extensions of a finite perfect group `L` by a cyclic
  group of order `≤ m` fall into `≤ m * |M(L)|` isomorphism types (`H²(L, C_d) = Hom(M(L), C_d)`);
* `hopfMultiplier_card_le` (CFSG): for non-abelian `L` in the family, `L` is perfect and its
  Schur multiplier has order `≤ |K|^{cn}`.

The kernel of `lift L → L` is `scalars ∩ lift L`, cyclic of order `≤ |K|`.

## Blueprint

BLUEPRINT.md node **NS** (Nikolov–Segal), in the absolutely irreducible scheme of `BLUEPRINT-AbsIrr.md` (§6: the sorry-free replacement of the leaves of `PSL.exists_reps`)

## References

* Nikolov–Segal, *On finitely generated profinite groups, I: strong completeness and uniform bounds*, Ann. of Math. 165 (2007), 171–238 (the `PSL_n(K)` absolutely irreducible case of the class-number / isomorphism-type bounds)
* Schur multipliers and central extensions: Hopf's formula; Karpilovsky, *The Schur multiplier*, LMS Monographs 2 (1987); Kleidman–Liebeck, op. cit., Table 5.1.D.
-/

@[expose] public section

namespace NikolovSegal.MS.APR

open scoped commutatorElement

open NikolovSegal.MS.PSL CFSG.LocalAnalysis.ComponentInitial.LinearFlag
  CFSG.RankThree.PerfectCover

section CentralExt

open Subgroup

/-- A finite abelian group has at most `|M|` homomorphisms to a cyclic group `ℤ/d`. -/
theorem card_hom_zmod_le {M : Type} [Group M] [Finite M] (hM : ∀ a b : M, a * b = b * a)
    (d : ℕ) [NeZero d] : Nat.card (M →* Multiplicative (ZMod d)) ≤ Nat.card M := by
  letI : CommGroup M := { ‹Group M› with mul_comm := hM }
  let j : Multiplicative (ZMod d) →* ℂˣ :=
    (AddChar.toMonoidHom (ZMod.stdAddChar : AddChar (ZMod d) ℂ)).toHomUnits
  have hj : Function.Injective j := by
    intro a b hab
    have : ((j a : ℂˣ) : ℂ) = ((j b : ℂˣ) : ℂ) := congrArg Units.val hab
    exact ZMod.injective_stdAddChar this
  have hinj : Function.Injective (fun ψ : M →* Multiplicative (ZMod d) => j.comp ψ) := by
    intro ψ₁ ψ₂ h
    ext x
    exact hj (DFunLike.congr_fun h x)
  calc Nat.card (M →* Multiplicative (ZMod d)) ≤ Nat.card (M →* ℂˣ) :=
        Nat.card_le_card_of_injective _ hinj
    _ = Nat.card M := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity M ℂ

/-- The subgroup of `H × C` which is the graph of `μ ↦ (ψ μ)⁻¹` over a central subgroup `M`. -/
def centralGraph {H C : Type} [Group H] [CommGroup C] (M : Subgroup H) (ψ : M →* C) :
    Subgroup (H × C) :=
  (M.subtype.prod ψ⁻¹).range

/-- The graph of a homomorphism from a central subgroup `M` into an abelian group is normal. -/
theorem centralGraph_normal {H C : Type} [Group H] [CommGroup C] (M : Subgroup H)
    (hM : M ≤ center H) (ψ : M →* C) : (centralGraph M ψ).Normal := by
  apply normal_of_le_center
  rintro _ ⟨μ, rfl⟩
  rw [mem_center_iff]
  intro g
  refine Prod.ext ?_ (mul_comm _ _)
  exact (mem_center_iff.mp (hM μ.2) g.1)

/-- The central extension of `L` by `ℤ/d` obtained from the Hopf cover by pushing out along
`ψ : M(L) → ℤ/d`. -/
def pushoutExt (L : Type) [Group L] (d : ℕ) (ψ : hopfMultiplier L →* Multiplicative (ZMod d)) :
    GrpCat.{0} :=
  haveI := centralGraph_normal (hopfMultiplier L) hopfMultiplier_le_center ψ
  GrpCat.of ((HopfCover L × Multiplicative (ZMod d)) ⧸ centralGraph (hopfMultiplier L) ψ)

/-- Every central extension of a perfect `L` by a cyclic group `Z` is a pushout of the Hopf cover. -/
theorem exists_pushout_iso (L : Type) [Group L] [Finite L] (hL : Group.IsPerfect L)
    (G : Type) [Group G] [Finite G] (π : G →* L) (hπ : Function.Surjective π)
    (hker : π.ker ≤ Subgroup.center G) (hcyc : IsCyclic π.ker) :
    ∃ ψ : hopfMultiplier L →* Multiplicative (ZMod (Nat.card π.ker)),
      Nonempty (G ≃* pushoutExt L (Nat.card π.ker) ψ) := by
  classical
  haveI : Group.IsPerfect L := hL
  set Z := π.ker with hZ
  let e : Multiplicative (ZMod (Nat.card Z)) ≃* Z := zmodCyclicMulEquiv hcyc
  let ht : HopfCover L →* G := hopfLift π hπ hker
  have hcomp : π.comp ht = hopfCoverMap L := comp_hopfLift π hπ hker
  have hπt : ∀ h, π (ht h) = hopfCoverMap L h := fun h => by
    rw [← hcomp]; rfl
  let ε : Multiplicative (ZMod (Nat.card Z)) →* G := Z.subtype.comp e.toMonoidHom
  have hεinj : Function.Injective ε := Subtype.val_injective.comp e.injective
  have hεker : ∀ c, π (ε c) = 1 := fun c => (e c).2
  have hcomm : ∀ h c, Commute (ht h) (ε c) := fun h c =>
    (mem_center_iff.mp (hker (e c).2) (ht h))
  let Φ : HopfCover L × Multiplicative (ZMod (Nat.card Z)) →* G :=
    MonoidHom.noncommCoprod ht ε hcomm
  have hΦ : ∀ h c, Φ (h, c) = ht h * ε c := fun h c => by simp [Φ]
  have hmem : ∀ μ : hopfMultiplier L, ht μ ∈ Z := fun μ => by
    rw [hZ, MonoidHom.mem_ker, hπt]; exact μ.2
  let ψ : hopfMultiplier L →* Multiplicative (ZMod (Nat.card Z)) :=
    e.symm.toMonoidHom.comp (((ht.comp (hopfMultiplier L).subtype).codRestrict Z hmem))
  have hψ : ∀ μ, ε (ψ μ) = ht μ := fun μ => by
    show ((e (e.symm _) : Z) : G) = _
    rw [MulEquiv.apply_symm_apply]; rfl
  have hsurj : Function.Surjective Φ := by
    intro g
    obtain ⟨h, hh⟩ := hopfCoverMap_surjective (S := L) (π g)
    have hz : (ht h)⁻¹ * g ∈ Z := by
      rw [hZ, MonoidHom.mem_ker, map_mul, map_inv, hπt, hh]; simp
    refine ⟨(h, e.symm ⟨_, hz⟩), ?_⟩
    rw [hΦ]
    have : ε (e.symm ⟨_, hz⟩) = (ht h)⁻¹ * g := by simp [ε]
    rw [this]; simp
  have hkerΦ : Φ.ker = centralGraph (hopfMultiplier L) ψ := by
    ext ⟨h, c⟩
    rw [MonoidHom.mem_ker, hΦ]
    constructor
    · intro hc
      have h1 : hopfCoverMap L h = 1 := by
        rw [← hπt]
        have : ht h = (ε c)⁻¹ := eq_inv_of_mul_eq_one_left hc
        rw [this, map_inv, hεker, inv_one]
      have hc' : ε c = (ht h)⁻¹ := by rw [eq_inv_of_mul_eq_one_left hc, inv_inv]
      refine ⟨⟨h, h1⟩, Prod.ext rfl (hεinj ?_)⟩
      show ε ((ψ ⟨h, h1⟩)⁻¹) = ε c
      rw [map_inv, hψ, hc']
    · rintro ⟨μ, hμ⟩
      have h2 := congrArg Prod.fst hμ
      have h3 := congrArg Prod.snd hμ
      simp only [MonoidHom.prod_apply, Subgroup.coe_subtype] at h2 h3
      subst h2
      subst h3
      show ht μ * ε ((ψ μ)⁻¹) = 1
      rw [map_inv, hψ]; simp
  refine ⟨ψ, ⟨?_⟩⟩
  haveI := centralGraph_normal (hopfMultiplier L) hopfMultiplier_le_center ψ
  exact (QuotientGroup.quotientKerEquivOfSurjective Φ hsurj).symm.trans
    (QuotientGroup.quotientMulEquivOfEq hkerΦ)

/-- **Central extensions of a perfect group by cyclic groups (Hom-count form).**  Finite groups `G`
with a surjection `π : G → L` onto a finite perfect `L` whose kernel is central, cyclic of order
`≤ m` fall into `∑_{d ≤ m} |Hom(M(L), ℤ/d)|` isomorphism types. -/
theorem centralExt_types_le_hom (L : Type) [Group L] [Finite L] (hL : Group.IsPerfect L) (m : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (f : ι → GrpCat.{0}),
      Fintype.card ι = ∑ i : Fin m, Nat.card (hopfMultiplier L →* Multiplicative (ZMod (i.1 + 1))) ∧
      ∀ (G : Type) [Group G] [Finite G] (π : G →* L), Function.Surjective π →
        π.ker ≤ Subgroup.center G → IsCyclic π.ker → Nat.card π.ker ≤ m →
        ∃ i, Nonempty (G ≃* f i) := by
  classical
  haveI : Finite (hopfMultiplier L) := finite_hopfMultiplier hL
  haveI : ∀ i : Fin m, Finite (hopfMultiplier L →* Multiplicative (ZMod (i.1 + 1))) :=
    fun i => Finite.of_injective (fun ψ => (ψ : hopfMultiplier L → _)) DFunLike.coe_injective
  haveI : Finite (Σ i : Fin m, hopfMultiplier L →* Multiplicative (ZMod (i.1 + 1))) :=
    inferInstance
  refine ⟨Σ i : Fin m, hopfMultiplier L →* Multiplicative (ZMod (i.1 + 1)),
    Fintype.ofFinite _, fun x => pushoutExt L (x.1.1 + 1) x.2, ?_, ?_⟩
  · rw [Fintype.card_eq_nat_card, Nat.card_sigma]
  · intro G _ _ π hπ hker hcyc hcard
    obtain ⟨ψ, ⟨e⟩⟩ := exists_pushout_iso L hL G π hπ hker hcyc
    have hpos : 0 < Nat.card π.ker := Nat.card_pos
    obtain ⟨k, hk⟩ : ∃ k, Nat.card π.ker = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
    have hkm : k < m := by omega
    generalize Nat.card π.ker = d at ψ e hk
    subst hk
    exact ⟨⟨⟨k, hkm⟩, ψ⟩, ⟨e⟩⟩

/-- **Central extensions of a perfect group by cyclic groups.**  Finite groups `G` with a surjection
`π : G → L` onto a finite perfect `L` whose kernel is central, cyclic of order `≤ m` fall into
`≤ m * |M(L)|` isomorphism types. -/
theorem centralExt_types_le (L : Type) [Group L] [Finite L] (hL : Group.IsPerfect L) (m : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (f : ι → GrpCat.{0}),
      Fintype.card ι ≤ m * Nat.card (hopfMultiplier L) ∧
      ∀ (G : Type) [Group G] [Finite G] (π : G →* L), Function.Surjective π →
        π.ker ≤ Subgroup.center G → IsCyclic π.ker → Nat.card π.ker ≤ m →
        ∃ i, Nonempty (G ≃* f i) := by
  classical
  haveI : Finite (hopfMultiplier L) := finite_hopfMultiplier hL
  obtain ⟨ι, _, f, hcard, hf⟩ := centralExt_types_le_hom L hL m
  refine ⟨ι, inferInstance, f, ?_, hf⟩
  rw [hcard]
  calc ∑ i : Fin m, Nat.card (hopfMultiplier L →* Multiplicative (ZMod (i.1 + 1)))
      ≤ ∑ _i : Fin m, Nat.card (hopfMultiplier L) :=
        Finset.sum_le_sum fun i _ => card_hom_zmod_le (M := hopfMultiplier L)
          (fun a b => Subtype.ext (mem_center_iff.mp (hopfMultiplier_le_center b.2) a)) _
    _ = m * Nat.card (hopfMultiplier L) := by simp

end CentralExt

section Multiplier

open Subgroup

/-- The kernel of a perfect central cover `E ↠ S` has order `≤ |M(S)|`. -/
theorem card_ker_le_hopfMultiplier {E S : Type} [Group E] [Finite E] [Group.IsPerfect E]
    [Group S] [Finite S] [Group.IsPerfect S] (q : E →* S) (hq : Function.Surjective q)
    (hker : q.ker ≤ center E) : Nat.card q.ker ≤ Nat.card (hopfMultiplier S) := by
  haveI : Finite (hopfMultiplier S) := finite_hopfMultiplier (X := S) inferInstance
  obtain ⟨-, hh⟩ := perfect_central_kernel_quotient_of_hopf_multiplier q hq hker
  obtain ⟨h, -, -, -, hmap, -⟩ := id hh
  refine Nat.card_le_card_of_surjective
    (fun m : hopfMultiplier S => (⟨h m, by rw [← hmap]; exact mem_map_of_mem h m.2⟩ : q.ker)) ?_
  rintro ⟨k, hk⟩
  rw [← hmap] at hk
  obtain ⟨m, hm, rfl⟩ := hk
  exact ⟨⟨m, hm⟩, rfl⟩

/-- The Schur multiplier is isomorphism invariant (for finite perfect groups). -/
theorem card_hopfMultiplier_le_of_equiv {L S : Type} [Group L] [Finite L] [Group.IsPerfect L]
    [Group S] [Finite S] [Group.IsPerfect S] (e : L ≃* S) :
    Nat.card (hopfMultiplier L) ≤ Nat.card (hopfMultiplier S) := by
  haveI : Finite (HopfCover L) := finite_hopfCover (X := L) inferInstance
  haveI : Group.IsPerfect (HopfCover L) := hopfCover_isPerfect
  let q : HopfCover L →* S := (e : L →* S).comp (hopfCoverMap L)
  have hk : q.ker = hopfMultiplier L := by
    ext x; simp [q, MonoidHom.mem_ker]
  have := card_ker_le_hopfMultiplier q (e.surjective.comp (hopfCoverMap_surjective (S := L)))
    (by rw [hk]; exact hopfMultiplier_le_center)
  rwa [hk] at this

/-- The Hopf multiplier of the trivial group is trivial. -/
theorem card_hopfMultiplier_le_one_of_subsingleton {L : Type} [Group L] [Finite L] [Subsingleton L] :
    Nat.card (hopfMultiplier L) ≤ 1 := by
  haveI : Group.IsPerfect L := ⟨Subsingleton.elim _ _⟩
  haveI : Group.IsPerfect (HopfCover L) := hopfCover_isPerfect
  have hc : ∀ x y : HopfCover L, x * y = y * x := by
    intro x y
    have hx : x ∈ hopfMultiplier L := by
      rw [MonoidHom.mem_ker]; exact Subsingleton.elim _ _
    exact (mem_center_iff.mp (hopfMultiplier_le_center hx) y).symm
  haveI : IsMulCommutative (HopfCover L) := ⟨⟨hc⟩⟩
  haveI : Subsingleton (HopfCover L) := inferInstance
  haveI : Subsingleton (hopfMultiplier L) := inferInstance
  exact Finite.card_le_one_iff_subsingleton.mpr inferInstance

/-- `⁅p * z, x⁆ = ⁅p, x⁆` for central `z`. -/
theorem commutator_mul_central_left {G : Type} [Group G] {z : G} (hz : z ∈ center G) (p x : G) :
    ⁅p * z, x⁆ = ⁅p, x⁆ := by
  have h := mem_center_iff.mp hz x
  simp only [commutatorElement_def, mul_inv_rev]
  have : z * x * z⁻¹ = x := by rw [mul_inv_eq_iff_eq_mul]; exact h.symm
  calc p * z * x * (z⁻¹ * p⁻¹) * x⁻¹ = p * (z * x * z⁻¹) * p⁻¹ * x⁻¹ := by simp [mul_assoc]
    _ = _ := by rw [this]

/-- `⁅x, p * z⁆ = ⁅x, p⁆` for central `z`. -/
theorem commutator_mul_central_right {G : Type} [Group G] {z : G} (hz : z ∈ center G) (p x : G) :
    ⁅x, p * z⁆ = ⁅x, p⁆ := by
  rw [← commutatorElement_inv, commutator_mul_central_left hz, commutatorElement_inv]

/-- The commutator subgroup `⁅C, H⁆` is trivial if `C` is central. -/
theorem commutator_eq_bot_of_le_center {G : Type} [Group G] {C H : Subgroup G} (h : C ≤ center G) :
    ⁅C, H⁆ = ⊥ := by
  rw [eq_bot_iff, commutator_le]
  intro c hc g _
  rw [mem_bot, commutatorElement_eq_one_iff_mul_comm]
  exact (mem_center_iff.mp (h hc) g).symm

/-- For a surjection `P → S` of a perfect subgroup `P ≤ E` with central kernel, `|ker q ⊓ P| ≤ |M(S)|`. -/
theorem card_ker_inf_le {E S : Type} [Group E] [Finite E] [Group S] [Finite S]
    [Group.IsPerfect S] (q : E →* S) (P : Subgroup E) (hP : ⁅P, P⁆ = P) (hqP : P.map q = ⊤)
    (hker : q.ker ⊓ P ≤ center E) :
    Nat.card ↥(q.ker ⊓ P) ≤ Nat.card (hopfMultiplier S) := by
  haveI : Group.IsPerfect P := Subgroup.isPerfect_iff.mpr hP
  let q' : P →* S := q.comp P.subtype
  have hq' : Function.Surjective q' := by
    intro y
    have : y ∈ P.map q := by rw [hqP]; trivial
    obtain ⟨x, hx, rfl⟩ := this
    exact ⟨⟨x, hx⟩, rfl⟩
  have hk' : q'.ker ≤ center P := by
    intro u hu
    rw [mem_center_iff]
    intro g
    have hu' : u.1 ∈ center E := hker ⟨hu, u.2⟩
    exact Subtype.ext (mem_center_iff.mp hu' g.1)
  refine le_trans ?_ (card_ker_le_hopfMultiplier q' hq' hk')
  exact Nat.card_le_card_of_injective
    (fun x : ↥(q.ker ⊓ P) => (⟨⟨x.1, x.2.2⟩, x.2.1⟩ : q'.ker))
    (fun a b h => Subtype.ext (congrArg (fun t : q'.ker => t.1.1) h))

/-- Auxiliary step for `card_ker_le_prod`: the subgroup `P = ⁅ker g, ker g⁆` is perfect, maps onto `A` under `f`, commutes with `ker f`, and meets `ker f` inside the centre. -/
theorem prod_aux_perf {E A B : Type} [Group E] [Finite E] [Group A] [Finite A] [Group B]
    [Group.IsPerfect A] (f : E →* A) (g : E →* B) (hfs : ∀ a, ∃ x, f x = a ∧ g x = 1)
    (hker : ∀ x, f x = 1 → g x = 1 → x ∈ center E) :
    ⁅g.ker, f.ker⁆ = ⊥ ∧ ⁅⁅g.ker, g.ker⁆, ⁅g.ker, g.ker⁆⁆ = ⁅g.ker, g.ker⁆ ∧
      (⁅g.ker, g.ker⁆).map f = ⊤ ∧ f.ker ⊓ ⁅g.ker, g.ker⁆ ≤ center E := by
  set EA := g.ker with hEA
  set EB := f.ker with hEB
  set P := ⁅EA, EA⁆ with hPdef
  have hmapEA : EA.map f = ⊤ := by
    rw [eq_top_iff]
    intro a _
    obtain ⟨x, hx, hx'⟩ := hfs a
    exact ⟨x, hx', hx⟩
  have hmapP : P.map f = ⊤ := by
    rw [hPdef, map_commutator, hmapEA, ← _root_.commutator_def, Group.IsPerfect.commutator_eq_top]
  have hPle : P ≤ EA := commutator_le_left EA EA
  have hdec : ∀ x ∈ EA, ∃ p ∈ P, ∃ z, z ∈ center E ∧ x = p * z := by
    intro x hx
    have : f x ∈ P.map f := by rw [hmapP]; trivial
    obtain ⟨p, hp, hpx⟩ := this
    refine ⟨p, hp, p⁻¹ * x, hker _ ?_ ?_, by simp⟩
    · simp [hpx]
    · have h1 : g p = 1 := hPle hp
      have h2 : g x = 1 := hx
      simp [h1, h2]
  have hc : ⁅EA, EB⁆ ≤ center E := by
    rw [commutator_le]
    intro x hx y hy
    apply hker
    · rw [map_commutatorElement]
      have : f y = 1 := hy
      simp [this]
    · rw [map_commutatorElement]
      have : g x = 1 := hx
      simp [this]
  have hc' : ⁅EB, EA⁆ ≤ center E := by rw [commutator_comm]; exact hc
  have h3 : ⁅⁅EA, EA⁆, EB⁆ = ⊥ := by
    refine commutator_commutator_eq_bot_of_rotate ?_ ?_
    · exact commutator_eq_bot_of_le_center hc
    · exact commutator_eq_bot_of_le_center hc'
  have hbot : ⁅EA, EB⁆ = ⊥ := by
    rw [eq_bot_iff, commutator_le]
    intro x hx y hy
    obtain ⟨p, hp, z, hz, rfl⟩ := hdec x hx
    have hpy : ⁅p, y⁆ = 1 := by
      have : ⁅p, y⁆ ∈ (⊥ : Subgroup E) := h3 ▸ commutator_mem_commutator hp hy
      simpa using this
    rw [mem_bot, commutatorElement_eq_one_iff_mul_comm]
    rw [commutatorElement_eq_one_iff_mul_comm] at hpy
    have hzy := mem_center_iff.mp hz y
    calc p * z * y = p * (z * y) := mul_assoc _ _ _
      _ = p * (y * z) := by rw [hzy]
      _ = (p * y) * z := (mul_assoc _ _ _).symm
      _ = (y * p) * z := by rw [hpy]
      _ = y * (p * z) := mul_assoc _ _ _
  have hPP : ⁅P, P⁆ = P := by
    refine le_antisymm (commutator_le_left P P) ?_
    refine commutator_le.mpr ?_
    intro x1 hx1 x2 hx2
    obtain ⟨p1, hp1, z1, hz1, rfl⟩ := hdec x1 hx1
    obtain ⟨p2, hp2, z2, hz2, rfl⟩ := hdec x2 hx2
    rw [commutator_mul_central_left hz1, commutator_mul_central_right hz2]
    exact commutator_mem_commutator hp1 hp2
  refine ⟨hbot, hPP, hmapP, ?_⟩
  intro x hx
  exact hker x hx.1 (hPle hx.2)

/-- Auxiliary step for `card_ker_le_prod`: `⁅ker g, ker f⁆ = ⊥` and `|ker f ⊓ ⁅ker g, ker g⁆| ≤ |M(A)|`. -/
theorem prod_aux {E A B : Type} [Group E] [Finite E] [Group A] [Finite A] [Group B]
    [Group.IsPerfect A] (f : E →* A) (g : E →* B) (hfs : ∀ a, ∃ x, f x = a ∧ g x = 1)
    (hker : ∀ x, f x = 1 → g x = 1 → x ∈ center E) :
    ⁅g.ker, f.ker⁆ = ⊥ ∧ Nat.card ↥(f.ker ⊓ ⁅g.ker, g.ker⁆) ≤ Nat.card (hopfMultiplier A) := by
  obtain ⟨hbot, hPP, hmapP, hc⟩ := prod_aux_perf f g hfs hker
  exact ⟨hbot, card_ker_inf_le f _ hPP hmapP hc⟩


/-- The kernel of a perfect central cover of `A × B` has order at most the product of the bounds for `A` and `B`. -/
theorem card_ker_le_prod {E A B : Type} [Group E] [Finite E] [Group.IsPerfect E]
    [Group A] [Finite A] [Group.IsPerfect A] [Group B] [Finite B] [Group.IsPerfect B]
    (q : E →* A × B) (hq : Function.Surjective q) (hker : q.ker ≤ center E) :
    Nat.card q.ker ≤ Nat.card (hopfMultiplier A) * Nat.card (hopfMultiplier B) := by
  set f : E →* A := (MonoidHom.fst A B).comp q with hf
  set g : E →* B := (MonoidHom.snd A B).comp q with hg
  have hfg : ∀ x, f x = 1 → g x = 1 → x ∈ center E := fun x h1 h2 =>
    hker (by rw [MonoidHom.mem_ker]; exact Prod.ext h1 h2)
  have hfs : ∀ a, ∃ x, f x = a ∧ g x = 1 := fun a => by
    obtain ⟨x, hx⟩ := hq (a, 1)
    exact ⟨x, by simp [hf, hx], by simp [hg, hx]⟩
  have hgs : ∀ b, ∃ x, g x = b ∧ f x = 1 := fun b => by
    obtain ⟨x, hx⟩ := hq (1, b)
    exact ⟨x, by simp [hg, hx], by simp [hf, hx]⟩
  obtain ⟨hbotA, hcardA⟩ := prod_aux f g hfs hfg
  obtain ⟨hbotB, hcardB⟩ := prod_aux g f hgs (fun x h1 h2 => hfg x h2 h1)
  set EA := g.ker
  set EB := f.ker
  set PA := ⁅EA, EA⁆ with hPA
  set PB := ⁅EB, EB⁆ with hPB
  have hE : (⊤ : Subgroup E) = EA ⊔ EB := by
    symm
    rw [eq_top_iff]
    intro x _
    obtain ⟨xa, hxa, hxa'⟩ := hfs (f x)
    refine mem_sup_of_normal_right.mpr ⟨xa, hxa', xa⁻¹ * x, ?_, by simp⟩
    show f (xa⁻¹ * x) = 1
    simp [hxa]
  have hcomm : ⁅EB, EA⁆ = ⊥ := by rw [commutator_comm]; exact hbotA
  have e1 : ⁅(⊤ : Subgroup E), (⊤ : Subgroup E)⁆ = ⁅(⊤ : Subgroup E), EA⁆ ⊔ ⁅(⊤ : Subgroup E), EB⁆ := by
    have := congrArg (fun H : Subgroup E => ⁅(⊤ : Subgroup E), H⁆) hE
    simpa only [commutator_sup_left] using this
  have e2 : ⁅(⊤ : Subgroup E), EA⁆ = PA := by
    have := congrArg (fun H : Subgroup E => ⁅H, EA⁆) hE
    simp only [commutator_sup_right] at this
    rw [this, hcomm, sup_bot_eq]
  have e3 : ⁅(⊤ : Subgroup E), EB⁆ = PB := by
    have := congrArg (fun H : Subgroup E => ⁅H, EB⁆) hE
    simp only [commutator_sup_right] at this
    rw [this, hbotA, bot_sup_eq]
  have hcomtop : ⁅(⊤ : Subgroup E), (⊤ : Subgroup E)⁆ = ⊤ := by
    have := Group.IsPerfect.commutator_eq_top (G := E)
    rwa [_root_.commutator_def] at this
  have hPAle : PA ≤ EA := commutator_le_left EA EA
  have hPBle : PB ≤ EB := commutator_le_left EB EB
  haveI : PB.Normal := commutator_normal EB EB
  let F : ↥(f.ker ⊓ PA) × ↥(g.ker ⊓ PB) → q.ker := fun uv =>
    ⟨uv.1.1 * uv.2.1, by
      have h1 : f uv.1.1 = 1 := uv.1.2.1
      have h2 : g uv.1.1 = 1 := hPAle uv.1.2.2
      have h3 : f uv.2.1 = 1 := hPBle uv.2.2.2
      have h4 : g uv.2.1 = 1 := uv.2.2.1
      rw [MonoidHom.mem_ker]
      exact Prod.ext (show f (uv.1.1 * uv.2.1) = 1 by simp [h1, h3])
        (show g (uv.1.1 * uv.2.1) = 1 by simp [h2, h4])⟩
  have hF : Function.Surjective F := by
    rintro ⟨z, hz⟩
    have hzt : z ∈ PA ⊔ PB := by
      have : z ∈ (⊤ : Subgroup E) := trivial
      rw [← hcomtop, e1, e2, e3] at this
      exact this
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup_of_normal_right.mp hzt
    have h2 : g a = 1 := hPAle ha
    have h3 : f b = 1 := hPBle hb
    have hz1 : f (a * b) = 1 := by
      have : q (a * b) = 1 := hz
      have := congrArg Prod.fst this
      simpa [hf] using this
    have hz2 : g (a * b) = 1 := by
      have : q (a * b) = 1 := hz
      have := congrArg Prod.snd this
      simpa [hg] using this
    have h1 : f a = 1 := by simpa [h3] using hz1
    have h4 : g b = 1 := by simpa [h2] using hz2
    exact ⟨(⟨a, h1, ha⟩, ⟨b, h4, hb⟩), rfl⟩
  calc Nat.card q.ker ≤ Nat.card (↥(f.ker ⊓ PA) × ↥(g.ker ⊓ PB)) :=
        Nat.card_le_card_of_surjective F hF
    _ = _ := Nat.card_prod _ _
    _ ≤ _ := Nat.mul_le_mul hcardA hcardB

/-- A product of perfect groups is perfect. -/
instance isPerfect_prod (A B : Type) [Group A] [Group B] [Group.IsPerfect A]
    [Group.IsPerfect B] : Group.IsPerfect (A × B) := by
  refine ⟨?_⟩
  have h : (⊤ : Subgroup A).prod (⊤ : Subgroup B) = ⊤ := by ext; simp
  rw [_root_.commutator_def, ← h, commutator_prod_prod, ← _root_.commutator_def,
    ← _root_.commutator_def, Group.IsPerfect.commutator_eq_top, Group.IsPerfect.commutator_eq_top]

/-- `|M(A × B)| ≤ |M(A)| · |M(B)|` for finite perfect `A`, `B`. -/
theorem card_hopfMultiplier_prod_le (A B : Type) [Group A] [Finite A] [Group.IsPerfect A]
    [Group B] [Finite B] [Group.IsPerfect B] :
    Nat.card (hopfMultiplier (A × B)) ≤ Nat.card (hopfMultiplier A) * Nat.card (hopfMultiplier B) := by
  haveI : Finite (HopfCover (A × B)) := finite_hopfCover (X := A × B) inferInstance
  haveI : Group.IsPerfect (HopfCover (A × B)) := hopfCover_isPerfect
  exact card_ker_le_prod (hopfCoverMap (A × B)) hopfCoverMap_surjective hopfMultiplier_le_center

/-- `T × (Fin k → T) ≃* (Fin (k+1) → T)`. -/
def consMulEquiv (T : Type) [Group T] (k : ℕ) : T × (Fin k → T) ≃* (Fin (k + 1) → T) :=
  { Fin.consEquiv (fun _ : Fin (k + 1) => T) with
    map_mul' := fun x y => by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.consEquiv] }

/-- A finite power of a perfect group is perfect. -/
theorem isPerfect_pi {T : Type} [Group T] [Group.IsPerfect T] (k : ℕ) :
    Group.IsPerfect (Fin k → T) := by
  induction k with
  | zero => exact ⟨Subsingleton.elim _ _⟩
  | succ k ih =>
    haveI := ih
    haveI : Group.IsPerfect (T × (Fin k → T)) := isPerfect_prod _ _
    exact Group.IsPerfect.ofSurjective (f := (consMulEquiv T k).toMonoidHom) (consMulEquiv T k).surjective

end Multiplier

/-- **Multipliers of powers (no CFSG).**  If `L ≅ T^k` with `T` finite perfect, then
`|M(L)| ≤ |M(T)|^k` (indeed equality). -/
theorem hopfMultiplier_card_le_pow_of_equiv (L : Type) [Group L] [Finite L]
    (T : Type) [Group T] [Finite T] (hT : Group.IsPerfect T) (k : ℕ) (e : L ≃* (Fin k → T)) :
    Nat.card (hopfMultiplier L) ≤ Nat.card (hopfMultiplier T) ^ k := by
  haveI := hT
  induction k generalizing L with
  | zero =>
    haveI : Subsingleton L := e.injective.subsingleton
    simpa using card_hopfMultiplier_le_one_of_subsingleton (L := L)
  | succ k ih =>
    haveI : Group.IsPerfect (Fin (k + 1) → T) := isPerfect_pi _
    haveI : Group.IsPerfect L := Group.IsPerfect.ofSurjective (f := e.symm.toMonoidHom) e.symm.surjective
    haveI : Group.IsPerfect (Fin k → T) := isPerfect_pi _
    let e' : L ≃* T × (Fin k → T) := e.trans (consMulEquiv T k).symm
    calc Nat.card (hopfMultiplier L) ≤ Nat.card (hopfMultiplier (T × (Fin k → T))) :=
          card_hopfMultiplier_le_of_equiv e'
      _ ≤ Nat.card (hopfMultiplier T) * Nat.card (hopfMultiplier (Fin k → T)) :=
          card_hopfMultiplier_prod_le _ _
      _ ≤ Nat.card (hopfMultiplier T) * Nat.card (hopfMultiplier T) ^ k :=
          Nat.mul_le_mul_left _ (ih (Fin k → T) (MulEquiv.refl _))
      _ = _ := (pow_succ' _ _).symm

/-- A non-abelian simple group is perfect. -/
theorem simple_nonab_perfect (T : Type) [Group T] [IsSimpleGroup T]
    (h : ¬ ∀ x y : T, x * y = y * x) : Group.IsPerfect T := by
  refine ⟨?_⟩
  rcases (Subgroup.normal_of_characteristic (commutator T)).eq_bot_or_eq_top with h1 | h1
  · exact absurd (fun x y => by
      have : ⁅x, y⁆ ∈ commutator T :=
        Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
      rw [h1, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at this
      exact this) h
  · exact h1

/-- A finite product of perfect groups is perfect. -/
theorem pi_perfect {ι : Type} [Finite ι] (T : ι → Type) [∀ i, Group (T i)]
    (h : ∀ i, Group.IsPerfect (T i)) : Group.IsPerfect (∀ i, T i) := by
  classical
  have h1 : Subgroup.pi Set.univ (fun i => commutator (T i)) ≤ commutator (∀ i, T i) := by
    rw [Subgroup.pi_le_iff]
    intro i
    rw [commutator_def, commutator_def, Subgroup.map_commutator]
    exact le_trans le_rfl (Subgroup.commutator_mono (le_top : _ ≤ (⊤ : Subgroup (∀ i, T i))) le_top)
  refine ⟨top_le_iff.mp (le_trans ?_ h1)⟩
  intro x _
  simp only [Subgroup.mem_pi, Set.mem_univ, true_implies]
  intro i
  exact (h i).mem_commutator

/-- Splitting off the first factor of a dependent product over `Fin (k+1)`. -/
def piFinSuccMulEquiv {k : ℕ} (A : Fin (k + 1) → Type) [∀ i, Group (A i)] :
    (∀ i, A i) ≃* A 0 × ∀ i : Fin k, A i.succ where
  toFun f := (f 0, fun i => f i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv f := Fin.cons_self_tail f
  right_inv p := by simp
  map_mul' f g := rfl

/-- **Multipliers of products (no CFSG).**  `|M(∏ A_i)| ≤ ∏ |M(A_i)|` for finite perfect `A_i`. -/
theorem card_hopfMultiplier_pi_le {k : ℕ} (A : Fin k → Type) [∀ i, Group (A i)]
    [∀ i, Finite (A i)] (h : ∀ i, Group.IsPerfect (A i)) :
    Nat.card (hopfMultiplier (∀ i, A i)) ≤ ∏ i, Nat.card (hopfMultiplier (A i)) := by
  induction k with
  | zero =>
    haveI : Subsingleton (∀ i : Fin 0, A i) := inferInstance
    simpa using card_hopfMultiplier_le_one_of_subsingleton (L := ∀ i : Fin 0, A i)
  | succ k ih =>
    haveI := h 0
    haveI : ∀ i : Fin k, Group.IsPerfect (A i.succ) := fun i => h _
    haveI : Group.IsPerfect (∀ i : Fin k, A i.succ) := pi_perfect _ fun i => h _
    haveI : Group.IsPerfect (∀ i, A i) := pi_perfect _ h
    calc Nat.card (hopfMultiplier (∀ i, A i))
        ≤ Nat.card (hopfMultiplier (A 0 × ∀ i : Fin k, A i.succ)) :=
          card_hopfMultiplier_le_of_equiv (piFinSuccMulEquiv A)
      _ ≤ Nat.card (hopfMultiplier (A 0)) * Nat.card (hopfMultiplier (∀ i : Fin k, A i.succ)) :=
          card_hopfMultiplier_prod_le _ _
      _ ≤ Nat.card (hopfMultiplier (A 0)) * ∏ i : Fin k, Nat.card (hopfMultiplier (A i.succ)) :=
          Nat.mul_le_mul_left _ (ih (fun i => A i.succ) fun i => h _)
      _ = _ := (Fin.prod_univ_succ (fun i => Nat.card (hopfMultiplier (A i)))).symm

/-- **Schur multipliers of non-abelian members (CFSG).**  A non-abelian member `L` of the family is
perfect, and `|M(L)| ≤ |K|^{cn}`: `L ≅ ∏ Q_i/Z(Q_i)` (`Q_i ≤ SL_{m_i}`, `∏ m_i = n`),
`|M(L)| ≤ ∏ |M(Q_i/Z)|` and `|M(Q_i/Z)| ≤ q^{c m_i}`. -/
theorem hopfMultiplier_card_le (hCFSG : TauCeti.ClassificationStatement.{0}) :
    ∃ c : ℕ, ∀ n : ℕ, 3 ≤ n → ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
      ∀ L ∈ absIrredFamily n K, ¬ (∀ x ∈ L, ∀ y ∈ L, x * y = y * x) →
        Group.IsPerfect L ∧ Nat.card (hopfMultiplier L) ≤ Fintype.card K ^ (c * n) := by
  obtain ⟨c, hc⟩ := multiplier_le_of_quasisimple hCFSG
  refine ⟨c, fun n hn K _ _ _ L hL hab => ?_⟩
  obtain ⟨k, T, _, _, hT, hnab, ⟨e⟩⟩ := exists_prod_simple_of_absIrred hL hab
  obtain ⟨m, Q, hm2, hprod, hQ, ⟨f⟩⟩ := exists_tensor_pieces_of_absIrred' hL k T hT hnab e
  have hTp : ∀ i, Group.IsPerfect (T i) := fun i =>
    haveI := hT i
    simple_nonab_perfect (T i) fun h => hnab i ⟨⟨fun a b => h a b⟩⟩
  haveI := pi_perfect T hTp
  haveI : ∀ i, Finite (Q i ⧸ Subgroup.center (Q i)) := fun i => inferInstance
  haveI : Finite L := inferInstance
  have hLp : Group.IsPerfect L :=
    Group.IsPerfect.ofSurjective (G := ∀ i, T i) (f := (e.symm : (∀ i, T i) →* L)) e.symm.surjective
  haveI := hLp
  have hQq := fun i => RandomGeneration.ClassS.quasi_of_slQuasi (hQ i).1
  have hQn : ∀ i, ¬ ∀ x y : Q i ⧸ Subgroup.center (Q i), x * y = y * x := fun i =>
    haveI := (hQq i).2.toNontrivial
    not_comm_quot_center (hQq i).1
  have hQp : ∀ i, Group.IsPerfect (Q i ⧸ Subgroup.center (Q i)) := fun i =>
    haveI := (hQq i).2
    simple_nonab_perfect _ (hQn i)
  refine ⟨hLp, ?_⟩
  have hk : ∀ i : Fin k, Nat.card (hopfMultiplier (Q i ⧸ Subgroup.center (Q i))) ≤
      Fintype.card K ^ (c * m i) := fun i =>
    hc (m i) (hm2 i) K (Q i) (hQ i) _ (hQq i).2 (hQn i) ⟨MulEquiv.refl _⟩
  haveI := pi_perfect _ hQp
  calc Nat.card (hopfMultiplier L)
      ≤ Nat.card (hopfMultiplier (∀ i, Q i ⧸ Subgroup.center (Q i))) :=
        card_hopfMultiplier_le_of_equiv f
    _ ≤ ∏ i, Nat.card (hopfMultiplier (Q i ⧸ Subgroup.center (Q i))) :=
        card_hopfMultiplier_pi_le _ hQp
    _ ≤ ∏ i : Fin k, Fintype.card K ^ (c * m i) := Finset.prod_le_prod' fun i _ => hk i
    _ = Fintype.card K ^ (c * ∑ i, m i) := by
        rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
    _ ≤ Fintype.card K ^ (c * n) := by
        refine Nat.pow_le_pow_right Fintype.card_pos ?_
        refine Nat.mul_le_mul_left _ ?_
        rw [← hprod]
        exact (sum_le_prod_of_two_le Finset.univ m fun i _ => hm2 i).1

/-- The projection `lift L → L`. -/
def liftProj {n : ℕ} {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (L : Subgroup (projectiveSL n K)) : lift L →* L :=
  ((proj n K).comp (lift L).subtype).codRestrict L (fun g => g.2)

/-- The projection `lift L → L` is surjective. -/
theorem liftProj_surjective {n : ℕ} {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (L : Subgroup (projectiveSL n K)) : Function.Surjective (liftProj L) := by
  rintro ⟨x, hx⟩
  obtain ⟨g, rfl⟩ := proj_surjective n K x
  exact ⟨⟨g, hx⟩, rfl⟩

/-- The kernel of `lift L → L` is `scalars ∩ lift L`. -/
theorem liftProj_ker {n : ℕ} {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (L : Subgroup (projectiveSL n K)) :
    (liftProj L).ker = (scalars n K).subgroupOf (lift L) := by
  ext g
  have h : ((g : Matrix.SpecialLinearGroup (Fin n) K) ∈ scalars n K) ↔
      proj n K (g : Matrix.SpecialLinearGroup (Fin n) K) = 1 := by
    rw [← MonoidHom.mem_ker, ker_proj]
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, h]
  exact Subtype.ext_iff.trans Iff.rfl

/-- **`≤ |K|^{cn}` isomorphism types of lifts** of the non-abelian members `L ≅ L₀` of the family
(overlay for `isoTypes_lift_le_nonabelian`). -/
theorem isoTypes_lift_le_nonabelian' (hCFSG : TauCeti.ClassificationStatement.{0}) :
    ∃ c : ℕ, ∀ n : ℕ, 3 ≤ n → ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
      ∀ L₀ : Subgroup (projectiveSL n K),
      ∃ J : Set (Subgroup (projectiveSL n K)), J ⊆ absIrredFamily n K ∧
        Nat.card J ≤ Fintype.card K ^ (c * n) ∧
        ∀ L ∈ absIrredFamily n K, ¬ (∀ x ∈ L, ∀ y ∈ L, x * y = y * x) → Nonempty (L ≃* L₀) →
          ∃ L' ∈ J, Nonempty (lift L ≃* lift L') := by
  classical
  obtain ⟨c, hc⟩ := hopfMultiplier_card_le hCFSG
  refine ⟨c + 1, fun n hn K _ _ _ L₀ => ?_⟩
  set q := Fintype.card K with hqdef
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hn0 : 0 < n := by omega
  let A : Set (Subgroup (projectiveSL n K)) :=
    {L | L ∈ absIrredFamily n K ∧ ¬ (∀ x ∈ L, ∀ y ∈ L, x * y = y * x) ∧ Nonempty (L ≃* L₀)}
  by_cases hA : A.Nonempty
  swap
  · refine ⟨∅, Set.empty_subset _, by simp, fun L hL hab he => ?_⟩
    exact absurd ⟨L, hL, hab, he⟩ hA
  obtain ⟨L₁, hL₁, hab₁, ⟨e₀⟩⟩ := hA
  obtain ⟨hperf, hM⟩ := hc n hn K L₁ hL₁ hab₁
  haveI : Finite L₁ := inferInstance
  obtain ⟨ι, _, f, hcard, hf⟩ := centralExt_types_le L₁ hperf q
  -- every `L ∈ A` has `lift L` isomorphic to some `f i`
  have key : ∀ L ∈ A, ∃ i, Nonempty (lift L ≃* f i) := by
    rintro L ⟨hL, hab, ⟨e₁⟩⟩
    let e : L ≃* L₁ := e₁.trans e₀.symm
    have hn0' := hn0
    have hker := liftProj_ker L
    haveI : IsCyclic ((liftProj L).ker) := by
      rw [hker]; exact isCyclic_scalars_subgroupOf hn0 (lift L)
    refine hf (lift L) ((e : L →* L₁).comp (liftProj L)) (e.surjective.comp (liftProj_surjective L))
      ?_ ?_ ?_
    · have : ((e : L →* L₁).comp (liftProj L)).ker = (liftProj L).ker := by
        ext g; simp [MonoidHom.mem_ker]
      rw [this, hker]; exact scalars_subgroupOf_le_center _
    · have : ((e : L →* L₁).comp (liftProj L)).ker = (liftProj L).ker := by
        ext g; simp [MonoidHom.mem_ker]
      rw [this]; infer_instance
    · have : ((e : L →* L₁).comp (liftProj L)).ker = (liftProj L).ker := by
        ext g; simp [MonoidHom.mem_ker]
      rw [this, hker]; exact card_scalars_subgroupOf_le hn0 (lift L)
  let P : Set ι := {i | ∃ L ∈ A, Nonempty (lift L ≃* f i)}
  choose g hg using fun i : P => i.2
  refine ⟨Set.range g, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact (hg i).1.1
  · have h1 : Nat.card (Set.range g) ≤ Nat.card P :=
      Nat.card_le_card_of_surjective _ (Set.rangeFactorization_surjective (f := g))
    have h2 : Nat.card P ≤ Nat.card ι :=
      Nat.card_le_card_of_injective (fun p : P => p.1) Subtype.val_injective
    have h3 : Nat.card ι = Fintype.card ι := Nat.card_eq_fintype_card
    have hq1 : q ≤ q ^ n := by
      calc q = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ n := Nat.pow_le_pow_right (by omega) hn0
    calc Nat.card (Set.range g) ≤ q * Nat.card (hopfMultiplier L₁) := by omega
      _ ≤ q ^ n * q ^ (c * n) := Nat.mul_le_mul hq1 hM
      _ = q ^ ((c + 1) * n) := by rw [← pow_add]; congr 1; ring
  · intro L hL hab he
    obtain ⟨i, ⟨ei⟩⟩ := key L ⟨hL, hab, he⟩
    have hP : i ∈ P := ⟨L, ⟨hL, hab, he⟩, ⟨ei⟩⟩
    obtain ⟨-, ⟨e2⟩⟩ := hg ⟨i, hP⟩
    exact ⟨g ⟨i, hP⟩, ⟨_, rfl⟩, ⟨ei.trans e2.symm⟩⟩

end NikolovSegal.MS.APR
