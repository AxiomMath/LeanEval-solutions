module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.GLemmas
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.G.CurveSection
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.G.AmpleLinEquiv
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.G.LinEquivZero
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.G.PrimeZero
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.G.IrredLift

set_option maxSynthPendingDepth 3

/-!
# T-8.9.5 (1) ⇒ (2) on a surface, assembled from `GLemmas`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsProper f]

/-- Reducedness of `C ∩ Z` only depends on `Z.comap ι`. -/
theorem isReduced_pullback_congr {C : Scheme.{u}} (ι : C ⟶ X) [IsClosedImmersion ι]
    (Z Z' : X.IdealSheafData) (h : Z.comap ι = Z'.comap ι)
    (hZ : IsReduced (Limits.pullback ι Z.subschemeι)) :
    IsReduced (Limits.pullback ι Z'.subschemeι) := by
  haveI : IsReduced (Z.comap ι).subscheme := isReduced_of_isOpenImmersion (Z.comapIso ι).hom
  haveI : IsReduced (Z'.comap ι).subscheme := by
    have e : (Z'.comap ι).subscheme ≅ (Z.comap ι).subscheme :=
      eqToIso (congrArg Scheme.IdealSheafData.subscheme h.symm)
    exact isReduced_of_isOpenImmersion e.hom
  exact isReduced_of_isOpenImmersion (Z'.comapIso ι).inv

/-- Supports agree on a closed immersion's image if the pullbacks do. -/
theorem inter_support_eq_of_comap_eq (c : X) (Z Z' : X.IdealSheafData)
    (h : Z.comap (Stacks.Chow.integralComponentAt c).subschemeι =
      Z'.comap (Stacks.Chow.integralComponentAt c).subschemeι) :
    closure {c} ∩ (Z.support : Set X) = closure {c} ∩ (Z'.support : Set X) := by
  have key : ∀ y, (Stacks.Chow.integralComponentAt c).subschemeι.base y ∈ (Z.support : Set X) ↔
      (Stacks.Chow.integralComponentAt c).subschemeι.base y ∈ (Z'.support : Set X) := fun y => by
    have := congrArg (fun I => y ∈ (I.support : Set _)) h
    simpa [Scheme.IdealSheafData.support_comap] using this
  have hr : Set.range (Stacks.Chow.integralComponentAt c).subschemeι.base = closure {c} := by
    rw [Scheme.IdealSheafData.range_subschemeι, Stacks.Chow.coe_support_integralComponentAt]
  ext x
  constructor
  · rintro ⟨hx, hxZ⟩
    obtain ⟨y, rfl⟩ : x ∈ Set.range (Stacks.Chow.integralComponentAt c).subschemeι.base := hr ▸ hx
    exact ⟨hx, (key y).1 hxZ⟩
  · rintro ⟨hx, hxZ⟩
    obtain ⟨y, rfl⟩ : x ∈ Set.range (Stacks.Chow.integralComponentAt c).subschemeι.base := hr ▸ hx
    exact ⟨hx, (key y).2 hxZ⟩

theorem exists_G_surface (hX : NPVar X k f)
    (hdim : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞)) {ι : Type} [Finite ι] [Nonempty ι]
    (c : ι → X) (hc : ∀ i, height (c i) = 1) (H : CodimOne X)
    (hH : IsAmpleDiv (primeDiv H)) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (m : ℕ) (hm : 1 ≤ m)
    (hL : HasDivClass L (m • primeDiv H))
    (hdeg : ∀ i j, cycleDegree k f L (c i) = cycleDegree k f L (c j))
    (Sg : Set X) (hSg : Sg.Finite) (B : Set X) (hB : IsClosed B)
    (hBc : ∀ i, ¬ closure {c i} ⊆ B) :
    ∃ G : CodimOne X, (∃ m' : ℕ, 1 ≤ m' ∧ LinEquiv X (primeDiv G) (m' • primeDiv H)) ∧
      LinSimilarAmple (primeDiv G) (primeDiv H) ∧
      (∀ i, ¬ closure {c i} ⊆ closure {G.1}) ∧
      (∀ i, IsReducedInter (c i) G.1) ∧
      (∀ i j, KIsoPts f (closure {c i} ∩ closure {G.1}) (closure {c j} ∩ closure {G.1})) ∧
      (∀ s ∈ Sg, s ∉ closure {G.1}) ∧
      (∀ i, closure {c i} ∩ closure {G.1} ∩ B = ∅) := by
  have hLa := isAmple_of_hasDivClass hX hH L m hm hL
  obtain ⟨M₁, hM₁⟩ := GProofs.exists_irreducible_lift hX hdim c hc L hLa Sg hSg
  obtain ⟨M, hM, hM0, t, hSgt, hct, hreg, hBt, hfin, hred, hiso⟩ :=
    GProofs.exists_curve_section hX hdim c hc L hLa hdeg Sg hSg B hB hBc M₁
  obtain ⟨t', hcomap, hirr, hSgt'⟩ := hM₁ M hM t hct (fun i => (hfin i).2) hSgt
  -- supports agree on each curve
  have hsupp : ∀ i, closure {c i} ∩ zl L M t' = closure {c i} ∩ zl L M t := fun i =>
    inter_support_eq_of_comap_eq (c i) _ _ (hcomap i)
  obtain ⟨i0⟩ := ‹Nonempty ι›
  obtain ⟨z, hz⟩ := (hfin i0).1
  have hz' : z ∈ closure {c i0} ∩ zl L M t' := by rw [hsupp]; exact hz
  obtain ⟨G, hG⟩ := GProofs.exists_prime_zeroScheme hX hdim L M t' hirr (c i0) (hc i0)
    (fun h => hct i0 (by
      have : c i0 ∈ closure {c i0} ∩ zl L M t' := ⟨subset_closure rfl, h⟩
      rw [hsupp] at this; exact this.2)) z hz' (hreg i0 z hz)
    (isReduced_pullback_congr _ _ _ (hcomap i0).symm (hred i0))
  have hGsupp : closure {G.1} = zl L M t' := by
    show _ = ((Stacks.Chow.zeroSchemeOfSection X (Nt L M) t').support : Set X)
    rw [hG, Stacks.Chow.coe_support_integralComponentAt]
  have hm1 : 1 ≤ M * m := Nat.mul_pos hM0 hm
  have hlin := GProofs.linEquiv_of_zeroScheme_eq hX H L m hL M t' G hG
  refine ⟨G, ⟨M * m, hm1, hlin⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨GProofs.isAmpleDiv_of_linEquiv _ hH (M * m) hm1 _ hlin, hH, 1, (M * m : ℕ), one_ne_zero, ?_, ?_⟩
    · exact_mod_cast (Nat.pos_iff_ne_zero.mp hm1)
    · simpa using hlin
  · intro i hsub
    have hmem : c i ∈ closure {c i} ∩ zl L M t' := ⟨subset_closure rfl, by rw [← hGsupp]; exact hsub (subset_closure rfl)⟩
    rw [hsupp] at hmem
    exact hct i hmem.2
  · intro i
    have := isReduced_pullback_congr _ _ _ (hcomap i).symm (hred i)
    rw [hG] at this
    exact this
  · intro i j
    rw [hGsupp, hsupp, hsupp]; exact hiso i j
  · intro s hs hcl
    rw [hGsupp] at hcl
    exact hSgt' s hs hcl
  · intro i
    rw [hGsupp, hsupp]
    exact hBt i

end KLOS

end
