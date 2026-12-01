module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.Dim
public import StacksFrontier.AlgebraicGeometry.Properties.DimensionFunctionClosure

set_option maxSynthPendingDepth 3

/-!
# Small lemmas on points of one-dimensional integral schemes (shared by `Degree` and `Leaf/OdPoint*`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.P648.TDeg

variable {k : Type u} [Field k]

theorem height_eq_zero_of_ne_generic {Γ : Scheme.{u}} [IsIntegral Γ] (gΓ : Γ ⟶ Spec (.of k))
    [LocallyOfFiniteType gΓ] (hdim : topologicalKrullDim Γ = 1) (t : Γ)
    (ht : t ≠ genericPoint Γ) : Order.height t = 0 := by
  have hsum := KLOS.height_add_coheight_eq (f := gΓ) t
  rw [hdim] at hsum
  have hnm : ¬ IsMax t := by
    intro hmax
    have hgen : genericPoint Γ ⤳ t := (genericPoint_spec Γ).specializes (Set.mem_univ t)
    have h2 : t ⤳ genericPoint Γ := hmax (show t ≤ genericPoint Γ from hgen)
    exact ht (h2.antisymm hgen).eq
  have hpos : 0 < Order.coheight t := Order.coheight_pos.2 hnm
  have h2 : ((1 : ℕ∞) : WithBot ℕ∞) = ((Order.height t + Order.coheight t : ℕ∞) : WithBot ℕ∞) := by
    rw [WithBot.coe_add]; exact hsum
  have h3 : Order.height t + Order.coheight t = 1 := (WithBot.coe_injective h2).symm
  generalize Order.height t = a at *
  generalize Order.coheight t = b at *
  induction a using ENat.recTopCoe with
  | top => simp at h3
  | coe n =>
    induction b using ENat.recTopCoe with
    | top => simp at h3
    | coe p =>
      have : n + p = 1 := by exact_mod_cast h3
      have hp : 0 < p := by exact_mod_cast hpos
      have : n = 0 := by omega
      simp [this]

theorem isClosed_of_isMin {Γ : Scheme.{u}} (t : Γ) (h0 : IsMin t) : IsClosed ({t} : Set Γ) := by
  refine isClosed_of_closure_subset fun s hs => ?_
  have hts : t ⤳ s := specializes_iff_mem_closure.2 hs
  have hst : s ⤳ t := h0 (show s ≤ t from hts)
  exact Set.mem_singleton_iff.2 (hst.antisymm hts).eq

theorem isClosed_of_ne_generic {Γ : Scheme.{u}} [IsIntegral Γ] (gΓ : Γ ⟶ Spec (.of k))
    [LocallyOfFiniteType gΓ] (hdim : topologicalKrullDim Γ = 1) (t : Γ)
    (ht : t ≠ genericPoint Γ) : IsClosed ({t} : Set Γ) :=
  isClosed_of_isMin t (Order.height_eq_zero.1 (height_eq_zero_of_ne_generic gΓ hdim t ht))

/-- A codimension-one point of a one-dimensional integral scheme of finite type over `k` is a closed
point. -/
theorem isClosed_of_coheight_eq_one {Γ : Scheme.{u}} [IsIntegral Γ] (gΓ : Γ ⟶ Spec (.of k))
    [LocallyOfFiniteType gΓ] (hdim : topologicalKrullDim Γ = 1) (t : Γ) (ht : coheight t = 1) :
    IsClosed ({t} : Set Γ) := by
  have hsum := KLOS.height_add_coheight_eq (f := gΓ) t
  rw [hdim, ht] at hsum
  have h0 : Order.height t = 0 := by
    have h2 : ((1 : ℕ∞) : WithBot ℕ∞) = ((Order.height t + 1 : ℕ∞) : WithBot ℕ∞) := by
      rw [WithBot.coe_add]; exact hsum
    have h3 : Order.height t + 1 = 1 := (WithBot.coe_injective h2).symm
    simpa using h3
  rw [Order.height_eq_zero] at h0
  exact isClosed_of_isMin t h0

end KLOS.P648.TDeg

end
