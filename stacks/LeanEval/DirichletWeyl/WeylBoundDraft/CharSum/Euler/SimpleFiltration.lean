module

public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.LinearAlgebra.Quotient.Card
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.Order.RelSeries
public import Mathlib.RepresentationTheory.Subrepresentation
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.MethodeDeLa.PGroupFiltration

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Simple modules over `ℤ/ℓⁿ⁺¹` (algebra for `descentSheaf_simple_filtration`)

The residue ideal `(ℓ)` is the unique maximal ideal of `ZMod (ℓ ^ (n+1))`, the quotient by it has
`ℓ` elements, and hence every simple module is isomorphic to `ℤ/ℓⁿ⁺¹ ⧸ (ℓ)` and has `ℓ`
elements.
-/

@[expose] public section

namespace DirichletWeylBound.CharSum

section Algebra

variable (ℓ n : ℕ) [Fact ℓ.Prime]

theorem castHom_natCast_zero_iff (x : ZMod (ℓ ^ (n + 1))) :
    ZMod.castHom (dvd_pow_self ℓ (Nat.succ_ne_zero n)) (ZMod ℓ) x = 0 ↔ ℓ ∣ x.val := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  rw [map_natCast, ZMod.natCast_eq_zero_iff]

theorem ker_castHom_eq_span :
    RingHom.ker (ZMod.castHom (dvd_pow_self ℓ (Nat.succ_ne_zero n)) (ZMod ℓ)) =
      Ideal.span {((ℓ : ℕ) : ZMod (ℓ ^ (n + 1)))} := by
  ext x
  rw [RingHom.mem_ker, castHom_natCast_zero_iff, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨(k : ZMod (ℓ ^ (n + 1))), ?_⟩
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [hk]; push_cast; rfl
  · rintro ⟨y, rfl⟩
    have := castHom_natCast_zero_iff ℓ n (((ℓ : ℕ) : ZMod (ℓ ^ (n + 1))) * y)
    rw [← this, map_mul, map_natCast, ZMod.natCast_self, zero_mul]

theorem natCard_quotient_span : Nat.card (ZMod (ℓ ^ (n + 1)) ⧸
    Ideal.span {((ℓ : ℕ) : ZMod (ℓ ^ (n + 1)))}) = ℓ := by
  rw [← ker_castHom_eq_span]
  rw [Nat.card_congr (RingHom.quotientKerEquivOfSurjective
    (ZMod.castHom_surjective (dvd_pow_self ℓ (Nat.succ_ne_zero n)))).toEquiv, Nat.card_zmod]

theorem eq_span_of_isMaximal (m : Ideal (ZMod (ℓ ^ (n + 1)))) [hm : m.IsMaximal] :
    m = Ideal.span {((ℓ : ℕ) : ZMod (ℓ ^ (n + 1)))} := by
  have hℓ : ((ℓ : ℕ) : ZMod (ℓ ^ (n + 1))) ∈ m := by
    have : ((ℓ : ZMod (ℓ ^ (n + 1)))) ^ (n + 1) ∈ m := by
      have h0 : ((ℓ : ZMod (ℓ ^ (n + 1)))) ^ (n + 1) = 0 := by
        rw [← Nat.cast_pow, ZMod.natCast_self]
      rw [h0]; exact m.zero_mem
    exact hm.isPrime.mem_of_pow_mem _ this
  refine le_antisymm (fun x hx => ?_) ((Ideal.span_singleton_le_iff_mem m).2 hℓ)
  rw [← ker_castHom_eq_span, RingHom.mem_ker, castHom_natCast_zero_iff]
  by_contra hdvd
  have hcop : Nat.Coprime x.val (ℓ ^ (n + 1)) :=
    Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hdvd).symm
  have hu : IsUnit x := by
    have := (ZMod.isUnit_iff_coprime x.val (ℓ ^ (n + 1))).2 hcop
    rwa [ZMod.natCast_zmod_val] at this
  exact hm.ne_top (Ideal.eq_top_of_isUnit_mem m hx hu)

/-- Every simple `ℤ/ℓⁿ⁺¹`-module is isomorphic to `ℤ/ℓⁿ⁺¹ ⧸ (ℓ)`. -/
theorem IsSimpleModule.nonempty_linearEquiv_residue {Q : Type*} [AddCommGroup Q]
    [Module (ZMod (ℓ ^ (n + 1))) Q] [IsSimpleModule (ZMod (ℓ ^ (n + 1))) Q] :
    Nonempty (Q ≃ₗ[ZMod (ℓ ^ (n + 1))]
      (ZMod (ℓ ^ (n + 1)) ⧸ Ideal.span {((ℓ : ℕ) : ZMod (ℓ ^ (n + 1)))})) := by
  obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.1 ‹IsSimpleModule (ZMod (ℓ ^ (n + 1))) Q›
  rw [eq_span_of_isMaximal ℓ n I] at e
  exact ⟨e⟩

end Algebra

section Chain

universe v w u'

variable (ℓ n : ℕ) [Fact ℓ.Prime] {H : Type u'} [Group H]
    {N : Type w} [AddCommGroup N] [Module (ZMod (ℓ ^ (n + 1))) N]
  (ρ : Representation (ZMod (ℓ ^ (n + 1))) H N)

/-- A submodule is stable under the action of `H`. -/
def Stab (K : Submodule (ZMod (ℓ ^ (n + 1))) N) : Prop := ∀ (g : H), ∀ x ∈ K, ρ g x ∈ K

/-- One simple step: `K₁ ≤ K₂` are `H`-stable (`K₁` stable), `H` acts trivially on `K₂ / K₁`, and
`K₂ / K₁ ≅ ℤ/ℓⁿ⁺¹ ⧸ (ℓ)`. -/
def SimpleStep : SetRel (Submodule (ZMod (ℓ ^ (n + 1))) N) (Submodule (ZMod (ℓ ^ (n + 1))) N) :=
  {p | Stab ℓ n ρ p.1 ∧ p.1 ≤ p.2 ∧ (∀ (g : H), ∀ x ∈ p.2, ρ g x - x ∈ p.1) ∧
    Nonempty ((p.2 ⧸ p.1.comap p.2.subtype) ≃ₗ[ZMod (ℓ ^ (n + 1))]
      ULift.{v} (ZMod (ℓ ^ (n + 1)) ⧸ Ideal.span {((ℓ : ℕ) : ZMod (ℓ ^ (n + 1)))}))}

omit [Fact (Nat.Prime ℓ)] in
theorem stab_of_triv {K₁ K₂ : Submodule (ZMod (ℓ ^ (n + 1))) N} (_hs : Stab ℓ n ρ K₁)
    (hle : K₁ ≤ K₂) (htriv : ∀ (g : H), ∀ x ∈ K₂, ρ g x - x ∈ K₁) : Stab ℓ n ρ K₂ := by
  intro g x hx
  have := K₂.add_mem (hle (htriv g x hx)) hx
  simpa using this

theorem exists_simpleChain [Finite N] (K₁ K₂ : Submodule (ZMod (ℓ ^ (n + 1))) N)
    (hs : Stab ℓ n ρ K₁) (hle : K₁ ≤ K₂) (htriv : ∀ (g : H), ∀ x ∈ K₂, ρ g x - x ∈ K₁) :
    ∃ s : RelSeries (SimpleStep.{v, w, u'} ℓ n ρ), s.head = K₁ ∧ s.last = K₂ ∧
      Nat.card K₂ = Nat.card K₁ * ℓ ^ s.length := by
  induction hc : Nat.card K₂ using Nat.strong_induction_on generalizing K₂ with
  | _ c ih
  by_cases heq : K₁ = K₂
  · subst heq
    exact ⟨RelSeries.singleton _ K₁, rfl, rfl, by simp [hc]⟩
  have hlt : K₁ < K₂ := lt_of_le_of_ne hle heq
  have hfin : Finite (Submodule (ZMod (ℓ ^ (n + 1))) N) :=
    Finite.of_injective (fun S : Submodule (ZMod (ℓ ^ (n + 1))) N => (S : Set N))
      SetLike.coe_injective
  obtain ⟨S, ⟨hS1, hS2⟩, hmax⟩ := Set.Finite.exists_maximal
    (s := {S : Submodule (ZMod (ℓ ^ (n + 1))) N | K₁ ≤ S ∧ S < K₂}) (Set.toFinite _)
      ⟨K₁, le_rfl, hlt⟩
  have hSs : Stab ℓ n ρ S := stab_of_triv ℓ n ρ hs hS1 fun g x hx =>
    htriv g x (hS2.le hx)
  have hcov : S ⋖ K₂ := by
    refine ⟨hS2, fun T hST hTK => ?_⟩
    have := hmax (y := T) ⟨hS1.trans hST.le, hTK⟩ hST.le
    exact absurd this (not_le_of_gt hST)
  have hsimple := (covBy_iff_quot_is_simple hS2.le).1 hcov
  set L := S.comap K₂.subtype with hL
  have := hsimple
  obtain ⟨e⟩ := IsSimpleModule.nonempty_linearEquiv_residue ℓ n (Q := K₂ ⧸ L)
  have hq : Nat.card (K₂ ⧸ L) = ℓ := by
    rw [Nat.card_congr e.toEquiv, natCard_quotient_span]
  have hSL : Nat.card L = Nat.card S :=
    Nat.card_congr (Submodule.comapSubtypeEquivOfLe hS2.le).toEquiv
  have hcard : Nat.card K₂ = Nat.card S * ℓ := by
    rw [Submodule.card_eq_card_quotient_mul_card L, hSL, hq]
  have hpos : 0 < Nat.card S := Nat.card_pos
  have hcardlt : Nat.card S < c := by
    rw [← hc, hcard]
    have := (Fact.out : ℓ.Prime).two_le
    nlinarith
  obtain ⟨s', hh, hl, hcs⟩ := ih _ hcardlt S hS1 (fun g x hx => htriv g x (hS2.le hx)) rfl
  have hrel : (s'.last, K₂) ∈ SimpleStep.{v, w, u'} ℓ n ρ := by
    rw [hl]
    refine ⟨hSs, hS2.le, fun g x hx => hS1 (htriv g x hx), ?_⟩
    exact ⟨e.trans (ULift.moduleEquiv : ULift.{v} (ZMod (ℓ ^ (n + 1)) ⧸
      Ideal.span {((ℓ : ℕ) : ZMod (ℓ ^ (n + 1)))}) ≃ₗ[ZMod (ℓ ^ (n + 1))] _).symm⟩
  refine ⟨s'.snoc K₂ hrel, by simpa using hh, by simp, ?_⟩
  rw [← hc, hcard, hcs, RelSeries.snoc_length]
  ring

/-- **A simple filtration of a finite `ℓ`-torsion-free-free representation of an `ℓ`-group.**
A finite representation of an `ℓ`-group over `ℤ/ℓⁿ⁺¹` has a chain of `H`-stable submodules
from `0` to the whole module whose successive quotients are `≅ ℤ/ℓⁿ⁺¹ ⧸ (ℓ)` with trivial
action; its length is `log_ℓ #N`. -/
theorem exists_simpleChain_bot_top [Finite N] [Finite H] (hH : IsPGroup ℓ H) :
    ∃ s : RelSeries (SimpleStep.{v, w, u'} ℓ n ρ), s.head = ⊥ ∧ s.last = ⊤ ∧
      Nat.card N = ℓ ^ s.length := by
  have hM : ∀ x : ρ.asModule, (ℓ ^ (n + 1)) • x = 0 := fun x => by
    rw [← Nat.cast_smul_eq_nsmul (ZMod (ℓ ^ (n + 1))), ZMod.natCast_self, zero_smul]
  obtain ⟨Xs, hXhead, hXlast⟩ := Module.exists_relSeries_trivial_action_subquotient
    (ZMod (ℓ ^ (n + 1))) H ρ.asModule ℓ (n + 1) Fact.out hH hM
  let K : Fin (Xs.length + 1) → Submodule (ZMod (ℓ ^ (n + 1))) N := fun i =>
    (Subrepresentation.ofSubmodule' (Xs i)).toSubmodule
  have hstab : ∀ i, Stab ℓ n ρ (K i) := fun i g x hx =>
    (Subrepresentation.ofSubmodule' (Xs i)).apply_mem_toSubmodule g hx
  have htriv : ∀ j : Fin Xs.length, K (Fin.castSucc j) ≤ K j.succ ∧
      ∀ (g : H), ∀ x ∈ K j.succ, ρ g x - x ∈ K (Fin.castSucc j) := by
    intro j
    obtain ⟨hle, htr⟩ := Xs.step j
    refine ⟨fun x hx => hle hx, fun g x hx => ?_⟩
    have e : MonoidAlgebra.single g (1 : ZMod (ℓ ^ (n + 1))) • (⟨x, hx⟩ : Xs j.succ).1 =
        ρ.asModuleEquiv.symm (ρ g x) := by
      rw [Representation.single_smul, one_smul]
      rfl
    exact (congrArg (fun z => z - (⟨x, hx⟩ : Xs j.succ).1 ∈ Xs (Fin.castSucc j)) e).mp
      (htr g ⟨x, hx⟩)
  have key : ∀ m (hm : m ≤ Xs.length), ∃ s : RelSeries (SimpleStep.{v, w, u'} ℓ n ρ),
      s.head = ⊥ ∧ s.last = K ⟨m, Nat.lt_succ_of_le hm⟩ ∧
        Nat.card (K ⟨m, Nat.lt_succ_of_le hm⟩) = ℓ ^ s.length := by
    intro m
    induction m with
    | zero =>
      intro hm
      have h0 : K ⟨0, Nat.lt_succ_of_le hm⟩ = ⊥ := by
        refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
        have hx' : ρ.asModuleEquiv.symm x ∈ Xs.head := hx
        rw [hXhead] at hx'
        exact (Submodule.mem_bot (M := ρ.asModule) (MonoidAlgebra (ZMod (ℓ ^ (n + 1))) H)).1 hx'
      have hcard0 : Nat.card (K ⟨0, Nat.lt_succ_of_le hm⟩) = 1 := by
        rw [h0]; simp
      exact ⟨RelSeries.singleton _ ⊥, rfl, h0.symm, by rw [hcard0]; simp⟩
    | succ m ih =>
      intro hm
      obtain ⟨s, hh, hl, hc⟩ := ih (Nat.le_of_succ_le hm)
      have hj : m < Xs.length := hm
      obtain ⟨hle, htr⟩ := htriv ⟨m, hj⟩
      obtain ⟨t, th, tl, tc⟩ := exists_simpleChain.{v, w, u'} ℓ n ρ _ _
        (hstab (Fin.castSucc ⟨m, hj⟩)) hle htr
      have hconn : s.last = t.head := by rw [hl, th]; rfl
      refine ⟨s.smash t hconn, by simpa using hh, ?_, ?_⟩
      · rw [RelSeries.last_smash]
        exact tl
      · exact (tc.trans (congrArg (· * ℓ ^ t.length) hc)).trans (pow_add ℓ _ _).symm
  obtain ⟨s, hh, hl, hc⟩ := key Xs.length le_rfl
  have hK : K ⟨Xs.length, Nat.lt_succ_self _⟩ = ⊤ := by
    refine (Submodule.eq_top_iff').2 fun x => ?_
    have hx' : ρ.asModuleEquiv.symm x ∈ Xs.last := by
      rw [hXlast]; exact Submodule.mem_top
    exact hx'
  refine ⟨s, hh, hl.trans hK, ?_⟩
  have := hc
  rw [hK] at this
  rw [← this]
  simp

end Chain

end DirichletWeylBound.CharSum
