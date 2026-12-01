module

public import LeanEval.Ore.Sporadic.MLoc.C5B.Gen4
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Sylow

/-!
# C(5B), generic group theory V: the `r`-part of `N` is bounded by the centralisers of a Klein four group
-/

public section

namespace CFSG.LeanEval.Ore.M.C5B

variable {G : Type*} [Group G]

/-- `N` is nilpotent when its commutators lie in a central subgroup `Z` -/
theorem isNilpotent_of_comm_central {N Z : Subgroup G} (hZc : ∀ z ∈ Z, ∀ g : G, z * g = g * z)
    (hcomm : ∀ n ∈ N, ∀ m ∈ N, n * m * n⁻¹ * m⁻¹ ∈ Z) : Group.IsNilpotent ↥N := by
  refine ⟨⟨2, ?_⟩⟩
  rw [eq_top_iff]
  intro x _
  rw [Subgroup.mem_upperCentralSeries_succ_iff]
  intro y
  rw [Subgroup.upperCentralSeries_one, Subgroup.mem_center_iff]
  intro g
  have hz := hcomm x.1 x.2 y.1 y.2
  apply Subtype.ext
  have := hZc _ hz g.1
  simpa [commutatorElement_def] using this.symm

/-- conjugation by an involution `a` normalising `N`, as an automorphism of `N` -/
@[expose] def conjAut {N : Subgroup G} (a : G) (ha : a⁻¹ = a) (haN : ∀ n ∈ N, a * n * a⁻¹ ∈ N) :
    ↥N ≃* ↥N where
  toFun n := ⟨a * n * a⁻¹, haN n n.2⟩
  invFun n := ⟨a * n * a⁻¹, haN n n.2⟩
  left_inv n := by
    apply Subtype.ext
    have : a * a = 1 := by have := mul_inv_cancel a; rwa [ha] at this
    calc a * (a * (n : G) * a⁻¹) * a⁻¹ = (a * a) * n * (a⁻¹ * a⁻¹) := by group
      _ = n := by rw [this, ha, this]; group
  right_inv n := by
    apply Subtype.ext
    have : a * a = 1 := by have := mul_inv_cancel a; rwa [ha] at this
    calc a * (a * (n : G) * a⁻¹) * a⁻¹ = (a * a) * n * (a⁻¹ * a⁻¹) := by group
      _ = n := by rw [this, ha, this]; group
  map_mul' x y := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul]
    group

/-- `conjAut` acts as conjugation by the involution `a`. -/
@[simp] theorem conjAut_apply {N : Subgroup G} {a : G} {ha : a⁻¹ = a}
    {haN : ∀ n ∈ N, a * n * a⁻¹ ∈ N} (n : N) : ((conjAut a ha haN n : N) : G) = a * n * a⁻¹ := rfl

end CFSG.LeanEval.Ore.M.C5B
