module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.CoreProof.LocalDim
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.CoreProof.LocalRegular
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.CoreProof.LocalFinrank
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.CoreProof.ChowBridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.Dim

set_option maxSynthPendingDepth 3

/-!
# Assembly: `degreeFam k f d M D = μ · Σ_{z ∈ A ∩ D} [κ(z) : k]`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.CoreProof

variable {X : Scheme.{u}} {k : Type u} [Field k] [IsIntegral X] [IsLocallyNoetherian X]

/-- A coheight-one point of an integral variety of dimension `d + 1` has closure of dimension `d`. -/
theorem dim_integralComponentAt_of_coheight_one (f : X ⟶ Spec (.of k)) [IsProper f] (d : ℕ)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (h : X) (hh : coheight h = 1) :
    topologicalKrullDim (Stacks.Chow.integralComponentAt h).subscheme = (d : WithBot ℕ∞) := by
  have h1 := height_add_coheight_eq (f := f) h
  rw [hdX, hh] at h1
  have h2 := topologicalKrullDim_closure_singleton_eq_height h
  have h3 := Stacks.AlgebraicGeometry.ComponentDegrees.topologicalKrullDim_range_eq
    (Stacks.Chow.integralComponentAt h).subschemeι
  rw [Scheme.IdealSheafData.range_subschemeι, Stacks.Chow.coe_support_integralComponentAt, h2] at h3
  have h4 : ((height h : ℕ∞) : WithBot ℕ∞) = d := by
    have h5 : ((d + 1 : ℕ) : ℕ∞) = (height h : ℕ∞) + 1 := by
      have : (((d + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) = (((height h : ℕ∞) + 1 : ℕ∞) : WithBot ℕ∞) := by
        simpa using h1
      exact_mod_cast this
    have h6 : (d : ℕ∞) = height h := by
      have : ((d : ℕ∞) + 1) = (height h : ℕ∞) + 1 := by exact_mod_cast h5
      exact ENat.add_left_injective_of_ne_top (by simp) this
    rw [← h6]; rfl
  rw [← h3, h4]

variable {f : X ⟶ Spec (.of k)} [IsProper f]

/-- `(M_1 ⋯ M_d · D) = μ · Σ_{z ∈ A ∩ D} [κ(z) : k]`. -/
theorem degreeFam_eq_muLen_mul (hX : NPVar X k f) (d : ℕ)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ))
    (M : Fin d → X.Modules) [∀ j, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (M j)]
    (t : ∀ j, Γ(M j, ⊤)) (a : X) (ha : height a = 1)
    (hset : ⋂ j, zeroSupp (M j) (t j) = closure {a})
    (hreg : ∀ x ∈ closure {a}, IsRegPt x) (D : CodimOne X)
    (hpr : ¬ closure {a} ⊆ closure {D.1}) (hred : IsReducedInter a D.1) :
    degreeFam k f d M D = (muLen M t a : ℤ) * ptsDeg f (closure {a} ∩ closure {D.1}) := by
  have hdim := dim_integralComponentAt_of_coheight_one f d hdX D.1 D.2
  unfold degreeFam
  rw [dif_pos (show topologicalKrullDim (primeDivisorOf D).idealSheaf.subscheme ≤ d from
    hdim.le)]
  change intersectionNumber k f (Stacks.Chow.integralComponentAt D.1).subschemeι d _ M = _
  rw [intersectionNumber_eq_finrank_commonZero f (Stacks.Chow.integralComponentAt D.1).subschemeι
    d hdim M t
    (commonZero_comap_dim_le_zero d M t a ha hset D.1 D.2 hpr)
    (fun z hz => commonZero_comap_regular hX d hdX M t a ha hset hreg D.1 D.2 hpr z hz)]
  have := finrank_commonZero_comap hX d hdX M t a ha hset hreg D.1 D.2 hpr hred
  exact_mod_cast this

end KLOS.CoreProof

end
