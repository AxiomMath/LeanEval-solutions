module

public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.RingTheory.LittleWedderburn
public import Mathlib.RingTheory.IntegralDomain
public import Mathlib.Algebra.GroupWithZero.Action.End
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.GroupTheory.GroupAction.Defs

/-! # Schur's lemma for a finite simple `G`-module, and the field `End_G(M)` -/

public section

namespace NikolovSegal.KeyThm.Prop71

universe u v

section

variable (G : Type u) (M : Type v) [Group G] [AddCommGroup M] [DistribMulAction G M]

/-- The ring of `G`-equivariant additive endomorphisms of `M`. -/
@[expose] def GEnd : Subring (AddMonoid.End M) :=
  Subring.centralizer (Set.range (DistribMulAction.toAddMonoidEnd G M))

variable {G M}

theorem mem_GEnd_iff {f : AddMonoid.End M} :
    f ∈ GEnd G M ↔ ∀ (g : G) (a : M), f (g • a) = g • f a := by
  constructor
  · intro h g a
    have := h (DistribMulAction.toAddMonoidEnd G M g) ⟨g, rfl⟩
    have := congrArg (fun F : AddMonoid.End M => F a) this
    exact this.symm
  · intro h _ ⟨g, hg⟩
    subst hg
    refine AddMonoidHom.ext fun a => ?_
    exact (h g a).symm

/-- Simplicity of `M` as a `G`-module. -/
@[expose] def GSimple (G : Type u) (M : Type v) [Group G] [AddCommGroup M] [DistribMulAction G M] :
    Prop :=
  ∀ S : AddSubgroup M, (∀ (g : G) (a : M), a ∈ S → g • a ∈ S) → S = ⊥ ∨ S = ⊤

theorem GSimple.bijective [Finite M] (hs : GSimple G M) {f : AddMonoid.End M} (hf : f ∈ GEnd G M)
    (h0 : f ≠ 0) : Function.Bijective f := by
  have hf' := mem_GEnd_iff.mp hf
  let f' : M →+ M := f
  have hk : f'.ker = ⊥ := by
    rcases hs f'.ker (fun g a ha => by
      rw [AddMonoidHom.mem_ker] at ha ⊢
      show f (g • a) = 0
      rw [hf', show f a = 0 from ha, smul_zero]) with h | h
    · exact h
    · exfalso; apply h0; refine AddMonoidHom.ext fun a => ?_
      have : a ∈ f'.ker := by rw [h]; trivial
      exact this
  have hinj : Function.Injective f' := (AddMonoidHom.ker_eq_bot_iff f').mp hk
  exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩

end

end NikolovSegal.KeyThm.Prop71

namespace NikolovSegal.KeyThm.Prop71

universe u v

section Field

variable {G : Type u} {M : Type v} [Group G] [AddCommGroup M] [DistribMulAction G M]
  [Finite M] [Nontrivial M]

theorem GSimple.isDomain (hs : GSimple G M) : IsDomain (GEnd G M) := by
  haveI : Nontrivial (GEnd G M) := by
    refine ⟨⟨0, 1, ?_⟩⟩
    intro h
    have h' : (0 : AddMonoid.End M) = 1 := congrArg Subtype.val h
    obtain ⟨a, ha⟩ := exists_ne (0 : M)
    have := congrArg (fun F : AddMonoid.End M => F a) h'
    exact ha (by simpa using this.symm)
  haveI : NoZeroDivisors (GEnd G M) := by
    refine ⟨fun {f g} h => ?_⟩
    by_contra hcon
    push Not at hcon
    have hf := hs.bijective f.2 (fun h0 => hcon.1 (Subtype.ext h0))
    have hg0 : (f.1 * g.1 : AddMonoid.End M) = 0 := congrArg Subtype.val h
    apply hcon.2
    apply Subtype.ext
    refine AddMonoidHom.ext fun a => ?_
    have := congrArg (fun F : AddMonoid.End M => F a) hg0
    have h2 : f.1 (g.1 a) = 0 := by simpa using this
    show g.1 a = 0
    exact hf.1 (h2.trans (map_zero f.1).symm)
  exact IsDomain.mk

/-- Wedderburn: `GEnd G M` is commutative. -/
theorem GSimple.mul_comm_GEnd (hs : GSimple G M) (f g : GEnd G M) : f * g = g * f := by
  haveI := hs.isDomain
  classical
  haveI : Finite (GEnd G M) := by
    refine Finite.of_injective (fun f : GEnd G M => (f.1 : M → M)) ?_
    intro f g h
    exact Subtype.ext (AddMonoidHom.ext fun a => congrFun h a)
  letI : Fintype (GEnd G M) := Fintype.ofFinite _
  letI : DivisionRing (GEnd G M) := Fintype.divisionRingOfIsDomain (GEnd G M)
  letI : Field (GEnd G M) := littleWedderburn (GEnd G M)
  exact mul_comm f g

end Field

end NikolovSegal.KeyThm.Prop71
