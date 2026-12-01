module

public import CFSG.LieType.Ree.LargeReeInvolutionCoordinates
public import CFSG.LieType.Ree.LargeReeInvolutionCentralizersParabolic
public import CFSG.LieType.Simplicity.ReeLarge

/-!
# Coordinates `x ∈ K¹²` on the unipotent radical `U ∩ ²F₄(K)`

Wrapper around the corpus parametrisation `LargeReeInvolution.sylowVec` (24 root elements with the
twisted coefficients `σ(x_k)`), transported to the fixed group `reeFixed ReeTag.F4 K m`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Ree4

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree CFSG.LieType.Simplicity
  CFSG.LieType.Ree.LargeReeInvolution

variable {m : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]

theorem sylowVec_mem_reeGamma (hK : Nat.card K = 2 ^ (2 * m + 1)) (x : Fin 12 → K) :
    sylowVec m K x ∈ ReeTag.F4.reeGamma K m :=
  (Subgroup.mem_inf.1 ((bijOn_sylowVec hK).mapsTo (Set.mem_univ x))).2

theorem sylowVec_mem_adjoint (hK : Nat.card K = 2 ^ (2 * m + 1)) (x : Fin 12 → K) :
    sylowVec m K x ∈ adjointGroup ReeTag.F4.tag K := by
  obtain ⟨y, -, hy⟩ := Subgroup.mem_map.1 (sylowVec_mem_reeGamma hK x)
  exact hy ▸ y.2

theorem exists_ucElt (hK : Nat.card K = 2 ^ (2 * m + 1)) (x : Fin 12 → K) :
    ∃ y : reeFixed ReeTag.F4 K m, ((y : adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K) =
      sylowVec m K x := by
  have h := sylowVec_mem_reeGamma hK x
  rw [← map_reeFixed_eq_reeGamma (K := K) (a := m)] at h
  obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.1 h
  exact ⟨⟨y, hy⟩, hyx⟩

/-- The element of `²F₄(K)` with unipotent coordinates `x`. -/
@[expose] def ucElt (hK : Nat.card K = 2 ^ (2 * m + 1)) (x : Fin 12 → K) :
    reeFixed ReeTag.F4 K m :=
  Classical.choose (exists_ucElt hK x)

theorem ucElt_val (hK : Nat.card K = 2 ^ (2 * m + 1)) (x : Fin 12 → K) :
    (((ucElt hK x : reeFixed ReeTag.F4 K m) : adjointGroup ReeTag.F4.tag K) :
      ModGL ReeTag.F4.tag K) = sylowVec m K x :=
  Classical.choose_spec (exists_ucElt hK x)

theorem ucElt_mem_unip (hK : Nat.card K = 2 ^ (2 * m + 1)) (x : Fin 12 → K) :
    ucElt hK x ∈ reeUnipPart ReeTag.F4 K m := by
  have h := (bijOn_sylowVec hK).mapsTo (Set.mem_univ x)
  have h1 : sylowVec m K x ∈ posUnipotent ReeTag.F4.tag K := (Subgroup.mem_inf.1 h).1
  rw [← map_nativeU_eq_posUnipotent] at h1
  obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.1 h1
  have e : y = ((ucElt hK x : reeFixed ReeTag.F4 K m) : adjointGroup ReeTag.F4.tag K) :=
    Subtype.val_injective (hyx.trans (ucElt_val hK x).symm)
  change ((ucElt hK x : reeFixed ReeTag.F4 K m) : adjointGroup ReeTag.F4.tag K) ∈
    (nativeData ReeTag.F4.tag K).U
  rw [← e]; exact hy

theorem ucElt_injective (hK : Nat.card K = 2 ^ (2 * m + 1)) : Function.Injective (ucElt hK) := by
  intro x y h
  have := (bijOn_sylowVec hK).injOn (Set.mem_univ x) (Set.mem_univ y)
    (by rw [← ucElt_val hK x, ← ucElt_val hK y, h])
  exact this

theorem exists_ucElt_eq (hK : Nat.card K = 2 ^ (2 * m + 1)) {u : reeFixed ReeTag.F4 K m}
    (hu : u ∈ reeUnipPart ReeTag.F4 K m) : ∃ x, ucElt hK x = u := by
  have hu' : (((u : adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K)) ∈
      ReeTag.F4.reeFixedPosUnipotent K m := by
    refine Subgroup.mem_inf.2 ⟨?_, ?_⟩
    · rw [← map_nativeU_eq_posUnipotent]
      exact Subgroup.mem_map.2 ⟨u.1, hu, rfl⟩
    · rw [← map_reeFixed_eq_reeGamma (K := K) (a := m)]
      exact Subgroup.mem_map.2 ⟨u.1, u.2, rfl⟩
  obtain ⟨x, -, hx⟩ := (bijOn_sylowVec hK).surjOn hu'
  refine ⟨x, Subtype.ext (Subtype.ext ?_)⟩
  rw [ucElt_val]; exact hx

end CFSG.LeanEval.Ore.Ree4
