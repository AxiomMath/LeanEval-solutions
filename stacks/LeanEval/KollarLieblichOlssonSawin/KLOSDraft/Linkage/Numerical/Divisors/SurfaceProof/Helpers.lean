module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.Dim
public import StacksFrontier.AlgebraicGeometry.AmpleDegreeCriterion.CurveInputs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.CurveLemmas
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.Bridge

set_option maxSynthPendingDepth 3

/-!
# Auxiliary lemmas on surfaces (shared by `Surface.lean` and `SurfaceProof/`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsProper f]

/-- On a variety of dimension `d + 1`, a point of coheight `1` has height `d`. -/
theorem height_eq_of_coheight_eq_one (hX : NPVar X k f) (d : ℕ)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (x : X) (hx : coheight x = 1) :
    height x = d := by
  haveI := hX.irreducible
  have h := height_add_coheight_eq (f := f) x
  rw [hdX, hx] at h
  have h' : ((d + 1 : ℕ) : WithBot ℕ∞) = ((height x + 1 : ℕ∞) : WithBot ℕ∞) := by
    rw [h]; rfl
  have := WithBot.coe_injective h'
  have h2 : (height x + 1 : ℕ∞) = ((d + 1 : ℕ) : ℕ∞) := this.symm
  have hne : height x ≠ ⊤ := by
    intro h; rw [h] at h2; exact ENat.top_ne_coe (d + 1) (by exact_mod_cast h2)
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
  rw [← hn] at h2 ⊢
  norm_cast at h2 ⊢
  omega

/-- On a surface, a closed set of points of coheight `≥ 2` is finite. -/
theorem finite_of_isCodimTwo_surface (hX : NPVar X k f)
    (hdX : topologicalKrullDim X = (2 : ℕ)) (B : Set X) (hB : IsCodimTwo B) : B.Finite := by
  haveI := hX.irreducible
  haveI : IsNoetherian X := isNoetherian_of_isProper_of_locallyOfFiniteType k f
  haveI : TopologicalSpace.NoetherianSpace X := inferInstance
  have hclosed : ∀ b ∈ B, IsClosed ({b} : Set X) := by
    intro b hb
    have h2 := hB.2 b hb
    have h := height_add_coheight_eq (f := f) b
    rw [hdX] at h
    have h' : ((2 : ℕ) : ℕ∞) = height b + coheight b := by
      have := WithBot.coe_injective (h.trans (WithBot.coe_add _ _).symm)
      exact_mod_cast this
    have hh : height b = 0 := by
      generalize height b = a at *
      generalize coheight b = c at *
      induction a using ENat.recTopCoe with
      | top => simp at h'
      | coe a =>
        induction c using ENat.recTopCoe with
        | top => simp at h'
        | coe c =>
          have h'' : 2 = a + c := by exact_mod_cast h'
          have : 2 ≤ c := by exact_mod_cast h2
          have : a = 0 := by omega
          simp [this]
    exact (isMin_iff_isClosed_singleton b).mp (Order.height_eq_zero.mp hh)
  obtain ⟨S, hSf, hScl, hSirr, hBS⟩ := TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hB.1
  have hsing : ∀ t ∈ S, ∃ g, t = {g} := by
    intro t ht
    have hg := (hSirr t ht).genericPoint_closure_eq
    rw [(hScl t ht).closure_eq] at hg
    obtain ⟨g, hg⟩ : ∃ g, closure ({g} : Set X) = t := ⟨_, hg⟩
    have hgB : g ∈ B := by
      rw [hBS]; exact ⟨t, ht, hg ▸ subset_closure rfl⟩
    exact ⟨g, by rw [← hg, (hclosed _ hgB).closure_eq]⟩
  rw [hBS]
  refine hSf.sUnion fun t ht => ?_
  obtain ⟨g, rfl⟩ := hsing t ht
  exact Set.finite_singleton g

/-- For a prime divisor of a surface, `degree` with `d = 1` is `cycleDegree` of its generic point. -/
theorem degree_one_eq_cycleDegree (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (x : CodimOne X)
    (hx : height x.1 = 1) : degree k f 1 L x = cycleDegree k f L x.1 := by
  unfold degree cycleDegree
  have h1 : (height x.1).toNat = 1 := by rw [hx]; rfl
  have h2 : (primeDivisorOf x).idealSheaf = Stacks.Chow.integralComponentAt x.1 := rfl
  rw [h1]
  rfl

theorem isReducedInter_comm {a h : X} (H : IsReducedInter a h) : IsReducedInter h a := by
  unfold IsReducedInter at H ⊢
  haveI := H
  exact isReduced_of_isOpenImmersion (Limits.pullbackSymmetry _ _).hom

/-- Two points of height `1` with nested closures coincide. -/
theorem eq_of_closure_subset_of_height_eq_one {a b : X} (h : closure ({a} : Set X) ⊆ closure {b})
    (ha : height a = 1) (hb : height b = 1) : a = b := by
  by_contra hne
  letI : PartialOrder X := Scheme.specializationPartialOrder X
  have hba : b ⤳ a := specializes_iff_mem_closure.mpr (h (subset_closure rfl))
  have hle : a ≤ b := Scheme.le_iff_specializes.mpr hba
  have hlt : a < b := lt_of_le_of_ne hle hne
  have := Order.height_strictMono hlt (by rw [ha]; simp)
  rw [ha, hb] at this
  exact lt_irrefl _ this

end KLOS

end
