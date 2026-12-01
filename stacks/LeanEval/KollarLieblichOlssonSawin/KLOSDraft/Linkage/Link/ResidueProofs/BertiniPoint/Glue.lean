module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.Nodes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Section16
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.Basic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.BertiniPoint.Algebra
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.BertiniPoint.Glue2
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.BertiniPoint.Glue1
public import StacksFrontier.AlgebraicGeometry.Divisors.FittingIdeals.Basic

set_option maxSynthPendingDepth 3

/-!
# Scheme-theoretic glue for the Bertini-through-a-point nodes

Local-ring descriptions of reduced closed subschemes: stalks of `redSub`, kernels of stalk maps of
closed immersions, reducedness of `interSch Z W` at a single point, regularity of the stalk of the
reduced complete intersection.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing Stacks.Ample KLOS.Bertini KLOS.Link

universe u

namespace KLOS.Link.Res.BP

variable {X : Scheme.{u}}

/-- For a closed subscheme `I.subscheme` of `X`, the stalk map at `z` is surjective with kernel the
stalk of the ideal sheaf. -/
theorem stalkMap_subschemeι_surjective (I : X.IdealSheafData) (z : I.subscheme) :
    Function.Surjective (I.subschemeι.stalkMap z).hom :=
  BP1.stalkMap_subschemeι_surjective I z

theorem ker_stalkMap_subschemeι (I : X.IdealSheafData) (z : I.subscheme) :
    RingHom.ker (I.subschemeι.stalkMap z).hom = IdealSheafData.stalk I (I.subschemeι z) :=
  BP1.ker_stalkMap_subschemeι I z

/-- **G1.** Let `s₁,…,s_c` be sections of an invertible module `M` on a locally noetherian `X`, with
local coefficients `tᵢ` at `p₀` (the stalk ideal of the zero scheme of `sᵢ` at `p₀` is `(tᵢ)`).  If
`(t₁,…,t_c)` is a prime ideal of `𝒪_{X,p₀}` with regular quotient, then the reduced intersection
`W = ⋂ Z(sᵢ)` is regular at (the point over) `p₀`: its reduced structure has stalk
`𝒪_{X,p₀}/rad(t) = 𝒪_{X,p₀}/(t)` there. -/
theorem regular_stalk_redSub_of_quotient [IsLocallyNoetherian X] (M : X.Modules)
    [IsInvertibleModule X M] {c : ℕ} (s : Fin c → Γ(M, ⊤)) (p₀ : X)
    (t : Fin c → X.presheaf.stalk p₀)
    (ht : ∀ i, IdealSheafData.stalk (Stacks.Chow.zeroSchemeOfSection X M (s i)) p₀ =
      Ideal.span {t i})
    (htm : ∀ i, t i ∈ maximalIdeal (X.presheaf.stalk p₀))
    (hprime : (Ideal.span (Set.range t)).IsPrime)
    (hreg : IsRegularLocalRing (X.presheaf.stalk p₀ ⧸ Ideal.span (Set.range t))) :
    ∃ w : redSub (⋂ i, KLOS.Bertini.zeroLocus M (s i)), redSubι _ w = p₀ ∧
      IsRegularLocalRing ((redSub (⋂ i, KLOS.Bertini.zeroLocus M (s i))).presheaf.stalk w) :=
  BP1.regular_stalk_redSub_of_quotient M s p₀ t ht htm hprime hreg

/-- The vanishing ideal of `⋂ Z(sᵢ)` contains the local coefficients. -/
theorem span_le_stalk_redIdeal [IsLocallyNoetherian X] (M : X.Modules) [IsInvertibleModule X M]
    {c : ℕ} (s : Fin c → Γ(M, ⊤)) (p₀ : X) (t : Fin c → X.presheaf.stalk p₀)
    (ht : ∀ i, IdealSheafData.stalk (Stacks.Chow.zeroSchemeOfSection X M (s i)) p₀ =
      Ideal.span {t i}) :
    Ideal.span (Set.range t) ≤
      IdealSheafData.stalk (redIdeal (⋂ i, KLOS.Bertini.zeroLocus M (s i))) p₀ :=
  BP1.span_le_stalk_redIdeal M s p₀ t ht

/-- **G2.** The scheme-theoretic intersection of two reduced closed subschemes meeting in the single
point `p` is reduced as soon as their stalk ideals at `p` add up to the maximal ideal. -/
theorem isReduced_interSch_of_stalk [IsLocallyNoetherian X] (Z W : Set X) (hZ : IsClosed Z)
    (hW : IsClosed W) (p : X) (hZW : Z ∩ W = {p})
    (h : maximalIdeal (X.presheaf.stalk p) ≤
      IdealSheafData.stalk (redIdeal Z) p ⊔ IdealSheafData.stalk (redIdeal W) p) :
    IsReduced (interSch Z W) :=
  BP2.isReduced_interSch_of_stalk Z W hZ hW p hZW h

/-- **G5.** A closed point `z` of an irreducible closed curve `Z` at which `Z` is regular has
one-dimensional cotangent space. -/
theorem finrank_cotangent_eq_one [IsLocallyNoetherian X] (Z : Set X)
    (hZ : IsClosed Z ∧ IsIrreducible Z) (hZd : topologicalKrullDim Z = 1) (z : redSub Z)
    (hz : IsClosed ({redSubι Z z} : Set X))
    (hzreg : IsRegularLocalRing ((redSub Z).presheaf.stalk z)) :
    Module.finrank (ResidueField ((redSub Z).presheaf.stalk z))
      (CotangentSpace ((redSub Z).presheaf.stalk z)) = 1 :=
  BP2.finrank_cotangent_eq_one Z hZ hZd z hz hzreg

/-- **G6.** At a closed regular point `p` of an integral scheme of dimension `n`, locally of finite
type over a field, the cotangent space has dimension `n` (`dim 𝒪_{X,p} = n`: closed points of a
variety have maximal codimension). -/
theorem finrank_cotangent_eq_dim {k : Type u} [Field k] [IsIntegral X] (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] {n : ℕ} (hdim : topologicalKrullDim X = n) (p : X)
    (hp : IsClosed ({p} : Set X)) (hreg : IsRegularLocalRing (X.presheaf.stalk p)) :
    Module.finrank (ResidueField (X.presheaf.stalk p)) (CotangentSpace (X.presheaf.stalk p)) = n :=
  BP2.finrank_cotangent_eq_dim f hdim p hp hreg

/-- **G7.** The stalk ideal at `p` of the zero scheme of a section of an invertible module is
principal. -/
theorem exists_stalk_zeroScheme_eq_span [IsLocallyNoetherian X] (M : X.Modules)
    [IsInvertibleModule X M] (s : Γ(M, ⊤)) (p : X) :
    ∃ t : X.presheaf.stalk p,
      IdealSheafData.stalk (Stacks.Chow.zeroSchemeOfSection X M s) p = Ideal.span {t} :=
  BP2.exists_stalk_zeroScheme_eq_span M s p

/-- **G8.** Sections vanishing on a closed subscheme vanish at its points. -/
theorem mem_zeroLocus_of_mem_vanishingSections {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
    (L : X.Modules) [IsInvertibleModule X L] (I : X.IdealSheafData) (n : ℤ)
    (s : Stacks.SectionsVanishingOnSubscheme.vanishingSections k f I L n) (x : X)
    (hx : x ∈ I.support) :
    x ∈ KLOS.Bertini.zeroLocus (tensorPowModule X L n) (sec s) :=
  BP2.mem_zeroLocus_of_mem_vanishingSections f L I n s x hx

end KLOS.Link.Res.BP

end
