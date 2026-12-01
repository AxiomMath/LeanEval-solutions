module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.RestrictionFormula

set_option maxSynthPendingDepth 3

/-!
# Mixed restriction formula (generalisation of `Rf.restriction_formula'`)

For a section `σ` of an invertible `P` with `z ∉ V(σ)`, `height z = r + 2` and a family `T` of
`r + 1` invertible modules,
`(P · T · Z) = Σ_w length(𝒪_{X,w}/(σ + I_Z)) (T · W_w)` over the components of `Z ∩ V(σ)`
(Stacks 0BEU + 0BES).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Lift6410.CR.Rf

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsProper f]

/-- `(T_1 ⋯ T_d · closure {w})`, junk `0` if the dimension is too large. -/
def inter0 (k : Type u) [Field k] (f : X ⟶ Spec (.of k)) [IsProper f] (d : ℕ)
    (T : Fin d → X.Modules) [∀ j, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (T j)]
    (w : X) : ℤ :=
  if h : topologicalKrullDim (Stacks.Chow.integralComponentAt w).subscheme ≤ (d : WithBot ℕ∞) then
    intersectionNumber k f (Stacks.Chow.integralComponentAt w).subschemeι d h T
  else 0

section

variable (P : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 P]
  (σ : Γ(P, ⊤)) (z : X)

theorem inter_component_eq_inter0 {d : ℕ} (T : Fin d → X.Modules)
    [∀ j, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (T j)]
    (W : DimIntegralSubscheme (FF P σ z) d) :
    intersectionNumber k f W.1.subschemeι d W.topologicalKrullDim_le T =
      inter0 k f d T W.genericPt := by
  have hW := W.2.1
  have e : Stacks.Chow.integralComponentAt W.genericPt = W.1 :=
    Stacks.Chow.integralComponentAt_genericPointOf W.1 hW
  have hdim' : topologicalKrullDim (Stacks.Chow.integralComponentAt W.genericPt).subscheme ≤
      (d : WithBot ℕ∞) := by rw [e]; exact W.topologicalKrullDim_le
  unfold inter0
  rw [dif_pos hdim']
  exact (P648.Step.intersectionNumber_congr_ideal (k := k) (f := f) e d hdim' _ _).symm

theorem mixed_formula (r : ℕ) (T : Fin (r + 1) → X.Modules)
    [∀ j, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (T j)]
    (hz : height z = ((r + 1 + 1 : ℕ) : ℕ∞))
    (hzσ : z ∉ ((Stacks.Chow.zeroSchemeOfSection X P σ).support : Set X)) :
    ∃ hdim : topologicalKrullDim (Stacks.Chow.integralComponentAt z).subscheme ≤
        ((r + 1 + 1 : ℕ) : WithBot ℕ∞),
      (intersectionNumber k f (Stacks.Chow.integralComponentAt z).subschemeι (r + 1 + 1) hdim
          (Fin.cons (α := fun _ => X.Modules) P T) : ℝ) =
        ∑ᶠ w ∈ interCompsI (Stacks.Chow.zeroSchemeOfSection X P σ) z,
          ((restrLen (Stacks.Chow.zeroSchemeOfSection X P σ)
            (Stacks.Chow.integralComponentAt z) w).toNat : ℝ) * (inter0 k f (r + 1) T w : ℝ) := by
  obtain ⟨hcart, ⟨e⟩⟩ := dv_cartier P σ z hzσ
  haveI := hcart
  have hdim := dim_integralComponentAt z (r + 1) hz
  refine ⟨hdim.le, ?_⟩
  have hD := topologicalKrullDim_subscheme_le_of_isEffectiveCartierDivisor_of_isProper k f
    (Stacks.Chow.integralComponentAt z).subschemeι (r + 1) hdim.le (Dv P σ z)
  haveI : ∀ j, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
      ((Fin.cons (α := fun _ => X.Modules) P T) j) :=
    fun j => P648.Step.finCons_inv' P T j
  have h := intersectionNumber_eq_of_isEffectiveCartierDivisor' k f
    (Stacks.Chow.integralComponentAt z).subschemeι (r + 1) hdim.le
    (Fin.cons (α := fun _ => X.Modules) P T) (Dv P σ z) (by simpa using e)
  have h2 : intersectionNumber k f (jj P σ z) (r + 1) hD
      (fun t : Fin (r + 1) => (Fin.cons (α := fun _ => X.Modules) P T) t.succ) =
      intersectionNumber k f (jj P σ z) (r + 1) hD T :=
    intersectionNumber_eq_of_forall_iso k f _ (r + 1) hD _ _ (fun q => ⟨eqToIso (by simp)⟩)
  have h3 : (intersectionNumber k f (Stacks.Chow.integralComponentAt z).subschemeι (r + 1 + 1) hdim.le
      (Fin.cons (α := fun _ => X.Modules) P T)) = intersectionNumber k f (jj P σ z) (r + 1) hD T :=
    h.trans h2
  have hs := intersectionNumber_eq_sum_dimComponents k f (jj P σ z) (r + 1) hD T
  haveI := finite_dimIntegral P σ z k f (r + 1) hD
  haveI := Fintype.ofFinite (DimIntegralSubscheme (FF P σ z) (r + 1))
  have hinj := genericPt_injective P σ z (r + 1)
  have hrange : Set.range (fun W : DimIntegralSubscheme (FF P σ z) (r + 1) => W.genericPt) =
      interCompsI (Stacks.Chow.zeroSchemeOfSection X P σ) z := by
    ext w
    constructor
    · rintro ⟨W, rfl⟩; exact genericPt_mem_interCompsI P σ z (r + 1) hD W
    · intro hw
      exact exists_of_mem_interCompsI P σ z (r + 1) w hw
        (height_of_mem_interCompsI P σ z k f (r + 1) hz hzσ w hw)
  rw [h3, hs, ← hrange, finsum_mem_range hinj, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  push_cast
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [inter_component_eq_inter0 P σ z T W,
    sheafMultiplicity_eq_restrLen P σ z W.genericPt ?_]
  · push_cast; rfl
  · rw [range_jj]
    exact (genericPt_mem_interCompsI P σ z (r + 1) hD W).1.2 (subset_closure rfl)

end

end KLOS.Lift6410.CR.Rf

end
