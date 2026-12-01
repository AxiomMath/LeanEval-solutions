module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.DegreeFacts.Height
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.Positivity

set_option maxSynthPendingDepth 3

/-!
# Positivity of degrees of prime divisors and of cycle degrees

* `KLOS.DegFacts.dim_integralComponentAt`: `dim (closure {z}) = height z` for the integral
  subscheme `integralComponentAt z`.
* `KLOS.DegFacts.degree_eq_cycleDegree`, `degree_pos`, `cycleDegree_pos` via Stacks 0BEV.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

open KLOS

namespace KLOS.DegFacts

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

theorem dim_integralComponentAt (z : X) :
    topologicalKrullDim (Stacks.Chow.integralComponentAt z).subscheme = (height z : WithBot ℕ∞) := by
  have hrange : Set.range (Stacks.Chow.integralComponentAt z).subschemeι.base =
      closure ({z} : Set X) := by
    rw [Scheme.IdealSheafData.range_subschemeι, Stacks.Chow.coe_support_integralComponentAt]
  calc topologicalKrullDim (Stacks.Chow.integralComponentAt z).subscheme
      = topologicalKrullDim (Set.univ : Set (Stacks.Chow.integralComponentAt z).subscheme) :=
        (IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ _).isHomeomorph).symm
    _ = topologicalKrullDim (Set.range (Stacks.Chow.integralComponentAt z).subschemeι.base) := by
        rw [← Set.image_univ]
        exact ((Stacks.Chow.integralComponentAt z).subschemeι.isClosedEmbedding.homeomorphImage
          Set.univ).isHomeomorph.topologicalKrullDim_eq
    _ = topologicalKrullDim (closure ({z} : Set X)) := by rw [hrange]
    _ = _ := dim_closure_eq_height z

theorem finite_height (hX : NPVar X k f) (z : X) : ∃ n : ℕ, height z = n := by
  obtain ⟨n, hn⟩ := hX.exists_dim
  have := topologicalKrullDim_subspace_le X (closure ({z} : Set X))
  rw [dim_closure_eq_height, hn] at this
  have h2 : height z ≤ (n : ℕ∞) := by exact_mod_cast this
  exact ⟨(height z).toNat, (ENat.coe_toNat (ne_top_of_le_ne_top (ENat.coe_ne_top n) h2)).symm⟩

theorem degree_eq_cycleDegree' (hX : NPVar X k f) (d : ℕ)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ))
    (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (x : CodimOne X) : 
    letI := hX.isProper
    degree k f d L x = cycleDegree k f L x.1 := by
  haveI := hX.irreducible
  haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_isProjectiveHom hX.proj
  haveI := hX.isProper
  have hd : (height x.1).toNat = d := by
    rw [height_codimOne (f := f) d hdX x.1 x.2]; rfl
  unfold degree cycleDegree
  rw [hd]
  rfl

theorem cycleDegree_pos' (hX : NPVar X k f) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hL : Scheme.Modules.IsAmple X L) (z : X) :
    letI := hX.isProper
    0 < cycleDegree k f L z := by
  haveI := hX.isProper
  obtain ⟨n, hn⟩ := finite_height hX z
  have hdim : topologicalKrullDim (Stacks.Chow.integralComponentAt z).subscheme =
      ((height z).toNat : WithBot ℕ∞) := by
    rw [dim_integralComponentAt, hn]; rfl
  unfold cycleDegree
  rw [dif_pos hdim.le]
  exact intersectionNumber_pos k f _ _ hdim (fun _ => L) fun _ => hL

theorem degree_pos' (hX : NPVar X k f) (d : ℕ)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ))
    (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hL : Scheme.Modules.IsAmple X L) (y : CodimOne X) :
    letI := hX.isProper
    0 < degree k f d L y := by
  haveI := hX.isProper
  rw [degree_eq_cycleDegree' hX d hdX L y]
  exact cycleDegree_pos' hX L hL y.1

end KLOS.DegFacts

end
