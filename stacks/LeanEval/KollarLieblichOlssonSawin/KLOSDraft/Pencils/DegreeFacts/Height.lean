module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Setup
public import StacksFrontier.AlgebraicGeometry.Properties.DimensionFunctionClosure
public import StacksFrontier.AlgebraicGeometry.Variety.CohenMacaulayDepthDimensionBound

set_option maxSynthPendingDepth 3

/-!
# Heights of points of an `NPVar`

`height z = dim (closure {z})` in the specialization order, and for an irreducible scheme of finite
type over a field `dim (closure {z}) + dim 𝒪_{X,z} = dim X`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.DegFacts

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

theorem dim_closure_eq_height (z : X) :
    topologicalKrullDim (closure ({z} : Set X)) = (height z : WithBot ℕ∞) :=
  topologicalKrullDim_closure_singleton_eq_height z

theorem height_add_coheight [LocallyOfFiniteType f] [IrreducibleSpace X] (d : ℕ)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (z : X) :
    height z + coheight z = (d + 1 : ℕ) := by
  have h := Stacks.Algebraization.ringKrullDim_stalk_add_dimClosureAt k X f z
  rw [hdX, ringKrullDim_stalk_eq_coheight] at h
  simp only [Stacks.Algebraization.dimClosureAt] at h
  rw [dim_closure_eq_height] at h
  rw [add_comm] at h
  exact_mod_cast h

theorem height_codimOne [LocallyOfFiniteType f] [IrreducibleSpace X] (d : ℕ)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (z : X) (hz : coheight z = 1) :
    height z = d := by
  have h := height_add_coheight (f := f) d hdX z
  rw [hz] at h
  have h' : height z + 1 = (d : ℕ∞) + 1 := by rw [h]; push_cast; rfl
  exact (ENat.add_left_injective_of_ne_top (by simp)) h'

theorem height_genericPoint [IrreducibleSpace X] (d : ℕ)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) :
    height (genericPoint X) = (d + 1 : ℕ) := by
  have h := dim_closure_eq_height (genericPoint X)
  rw [genericPoint_spec X,
    (Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq, hdX] at h
  exact_mod_cast h.symm

theorem exists_height [LocallyOfFiniteType f] [IrreducibleSpace X] (d : ℕ)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (r : ℕ) (hr : r ≤ d + 1) :
    ∃ w : X, height w = r := by
  have hη := height_genericPoint (X := X) d hdX
  obtain ⟨p, hlast, hlen⟩ := exists_series_of_le_height (genericPoint X) (n := d + 1) hη.ge
  refine ⟨p ⟨r, by omega⟩, ?_⟩
  have h1 : (r : ℕ∞) ≤ height (p ⟨r, by omega⟩) := by
    have := length_le_height_last (p := p.take ⟨r, by omega⟩)
    simpa using this
  have h2 : ((d + 1 - r : ℕ) : ℕ∞) ≤ coheight (p ⟨r, by omega⟩) := by
    have := length_le_coheight_head (p := p.drop ⟨r, by omega⟩)
    simpa [hlen] using this
  have h3 := height_add_coheight (f := f) d hdX (p ⟨r, by omega⟩)
  generalize p ⟨r, by omega⟩ = w at h1 h2 h3 ⊢
  have hh : height w ≠ ⊤ := fun h => by
    rw [h, top_add] at h3
    exact ENat.coe_ne_top (d + 1) (by exact_mod_cast h3.symm)
  have hc : coheight w ≠ ⊤ := fun h => by
    rw [h, add_top] at h3
    exact ENat.coe_ne_top (d + 1) (by exact_mod_cast h3.symm)
  lift height w to ℕ using hh with a ha
  lift coheight w to ℕ using hc with b hb
  norm_cast at h1 h2 h3 ⊢
  omega

end KLOS.DegFacts

end
