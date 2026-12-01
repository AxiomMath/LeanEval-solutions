module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.TypeU.Leaf

/-!
# Universe reduction for the `δ*` leaves
-/

public section

namespace NikolovSegal.Quasisimple.DStar

open NikolovSegal.Quasisimple.DStar.TypeU
open scoped commutatorElement

universe u

/-- To prove `CentralGen S` for `S : Type u` it suffices to treat `S : Type`. -/
theorem centralGen_reduce {S : Type u} [Group S] [Finite S] {Q : Type} [Group Q]
    (hperf : Group.IsPerfect S) (e : (S ⧸ Subgroup.center S) ≃* Q)
    (h : ∀ (T : Type) [Group T] [Finite T], Group.IsPerfect T →
      ((T ⧸ Subgroup.center T) ≃* Q) → CentralGen T) : CentralGen S := by
  obtain ⟨T, _, _, ⟨φ⟩⟩ := exists_mulEquiv_type0 S
  refine CentralGen.of_mulEquiv φ ?_
  haveI := hperf
  have hperfT : Group.IsPerfect T := Group.IsPerfect.ofSurjective (f := φ.toMonoidHom) φ.surjective
  have hcm : (Subgroup.center S).map φ.toMonoidHom = Subgroup.center T := by
    ext t
    obtain ⟨s, rfl⟩ := φ.surjective t
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
    constructor
    · rintro ⟨x, hx, hxs⟩
      rw [← φ.injective hxs]
      refine Subgroup.mem_center_iff.2 fun u => ?_
      obtain ⟨v, rfl⟩ := φ.surjective u
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.1 hx v]
    · intro hs
      refine ⟨s, Subgroup.mem_center_iff.2 fun v => φ.injective ?_, rfl⟩
      rw [map_mul, map_mul]
      exact Subgroup.mem_center_iff.1 hs (φ v)
  exact h T hperfT ((QuotientGroup.congr (Subgroup.center S) (Subgroup.center T) φ hcm).symm.trans e)

end NikolovSegal.Quasisimple.DStar
