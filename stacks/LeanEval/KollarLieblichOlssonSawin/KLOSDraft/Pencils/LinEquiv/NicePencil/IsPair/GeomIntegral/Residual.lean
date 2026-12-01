module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.FreshPair.OffBase

set_option maxSynthPendingDepth 3

/-!
# From a geometrically integral `Z(g) ∖ {x₀}` to the prime divisor `div g + E`

Closed-point analogue of `FreshPair.residual_off_of_geomIntegral`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical KLOS.LeanEvalDefs
  Stacks.Chow

universe u

namespace KLOS.NicePencil.IsPairProof

open KLOS KLOS.FreshPair

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X]
variable [Algebra k X.functionField] {S : KStr X k} {E : Div X}

theorem residual_off_pt [CharZero k] [IsNormal X] (hc : IsConstantField X k)
    (hE : IsBasisAmple X E) (Mo : SheafModel S E) (g : L k E) (hg0 : (g : X.functionField) ≠ 0)
    (x₀ : X) (hcl : IsClosed ({x₀} : Set X)) (hx1 : Order.coheight x₀ ≠ 1)
    (I : X.IdealSheafData) (hI : I = Stacks.Divisors.zeroScheme X Mo.M (Mo.e g))
    (hB : GeometricallyIntegral (Bertini.offBaseHom f I
      (Scheme.IdealSheafData.vanishingIdeal ⟨closure {x₀}, isClosed_closure⟩))) :
    ∃ G : CodimOne X, IsGeomIntegralDiv f G ∧
      ∀ y : CodimOne X, (divisorOf (g : X.functionField) + E) y = Div.ofSet {G} y := by
  obtain ⟨W, hWdef⟩ : ∃ W : X.IdealSheafData, W =
      Scheme.IdealSheafData.vanishingIdeal ⟨closure {x₀}, isClosed_closure⟩ := ⟨_, rfl⟩
  rw [← hWdef] at hB
  have hWs : (W.support : Set X) = closure {x₀} := by
    rw [hWdef]; exact Scheme.IdealSheafData.coe_support_vanishingIdeal _
  haveI hBint : IsIntegral (Bertini.offBase I W) :=
    GeometricallyIntegral.isIntegral_of_subsingleton (Bertini.offBaseHom f I W)
  set U : I.subscheme.Opens := I.subschemeι ⁻¹ᵁ (W.support.compl : X.Opens) with hU
  set ηB : U := genericPoint (Bertini.offBase I W) with hηB
  set z : I.subscheme := U.ι ηB with hz
  set ξ : X := I.subschemeι z with hξ
  have hgs : g ≠ 0 := fun h => hg0 (congrArg Subtype.val h)
  have hD0 : ∀ y, 0 ≤ divisorOf (g : X.functionField) y + E y :=
    ((mem_L k hc).1 g.2).resolve_left hg0
  have hsupp : (I.support : Set X) = (divisorOf (g : X.functionField) + E).supp := by
    rw [hI]; exact Mo.support_eq g hgs
  have hmemU : ∀ z' : I.subscheme, z' ∈ U ↔ I.subschemeι z' ∉ closure {x₀} := by
    intro z'
    rw [hU, ← hWs]
    simp only [Scheme.Hom.coe_preimage, Set.mem_preimage]
    exact Iff.rfl
  have hξP : ξ ∉ closure {x₀} := (hmemU z).1 ηB.2
  have hξI : ξ ∈ (I.support : Set X) := by
    rw [← Scheme.IdealSheafData.range_subschemeι]; exact ⟨z, rfl⟩
  have hF2 : ∀ x ∈ (I.support : Set X), x ∉ closure {x₀} → x ∈ closure {ξ} := by
    intro x hx hxP
    rw [← Scheme.IdealSheafData.range_subschemeι] at hx
    obtain ⟨z', rfl⟩ := hx
    have hz'U : z' ∈ U := (hmemU z').2 hxP
    have hgen : (⟨z', hz'U⟩ : U) ∈ closure {ηB} := by
      have h0 : closure {genericPoint (Bertini.offBase I W)} = Set.univ :=
        genericPoint_spec (Bertini.offBase I W)
      have : (⟨z', hz'U⟩ : U) ∈ closure {genericPoint (Bertini.offBase I W)} := by
        rw [h0]; trivial
      exact this
    have hcont : Continuous (fun u : U => I.subschemeι (U.ι u)) :=
      I.subschemeι.continuous.comp U.ι.continuous
    have h1 := image_closure_subset_closure_image hcont ⟨_, hgen, rfl⟩
    rw [Set.image_singleton] at h1
    exact h1
  have hnotP : ∀ y : CodimOne X, y.1 ∉ closure {x₀} := fun y hcl' => by
    rw [hcl.closure_eq] at hcl'
    have : y.1 = x₀ := hcl'
    exact hx1 (this ▸ y.2)
  have hξD : ξ ∈ (divisorOf (g : X.functionField) + E).supp := by rw [← hsupp]; exact hξI
  obtain ⟨G, hGne, hξG⟩ := Set.mem_iUnion₂.1 hξD
  have hGI : G.1 ∈ (I.support : Set X) := by
    rw [hsupp]; exact Set.mem_biUnion hGne (subset_closure rfl)
  have hGξ : G.1 = ξ :=
    ((specializes_iff_mem_closure.2 hξG).antisymm
      (specializes_iff_mem_closure.2 (hF2 G.1 hGI (hnotP G)))).eq
  have hothers : ∀ y : CodimOne X, y ≠ G →
      divisorOf (g : X.functionField) y + E y = 0 := by
    intro y hyG
    by_contra hne
    have hyI : y.1 ∈ (I.support : Set X) := by
      rw [hsupp]; exact Set.mem_biUnion (x := y) hne (subset_closure rfl)
    have h1 := hF2 y.1 hyI (hnotP y)
    rw [← hGξ] at h1
    exact not_specializes_codimOne G.2 y.2 (fun h => hyG (Subtype.ext h.symm))
      (specializes_iff_mem_closure.2 h1)
  have hp : I.subschemeι z = G.1 := hGξ.symm
  haveI : IsReduced (Bertini.offBase I W) := inferInstance
  have hred : _root_.IsReduced (I.subscheme.presheaf.stalk z) := by
    have hst : _root_.IsReduced ((↑U : Scheme).presheaf.stalk ηB) := inferInstance
    haveI : IsIso (U.ι.stalkMap ηB) := inferInstance
    exact isReduced_of_injective (U.ι.stalkMap ηB).hom
      ((ConcreteCategory.bijective_of_isIso (U.ι.stalkMap ηB)).1)
  have hle1 := mult_le_one_of_reduced_stalk hc hE Mo g hg0 G I hI z hp hred
  have hle1' : divisorOf (g : X.functionField) G + E G ≤ 1 := hle1
  have hge1 : 1 ≤ divisorOf (g : X.functionField) G + E G := by
    have h1 := hD0 G
    have h2 : divisorOf (g : X.functionField) G + E G ≠ 0 := hGne
    omega
  refine ⟨G, ?_, ?_⟩
  · have hS2 := geomIntegral_integralComponent_of_offBase (f := f) I W hB
    show GeometricallyIntegral ((integralComponentAt G.1).subschemeι ≫ f)
    rw [hGξ]
    exact hS2
  · intro y
    by_cases hyG : y = G
    · subst hyG
      have h2 : Div.ofSet ({y} : Set (CodimOne X)) y = 1 := by simp [Div.ofSet]
      show divisorOf (g : X.functionField) y + E y = _
      omega
    · have h2 : Div.ofSet ({G} : Set (CodimOne X)) y = 0 := by simp [Div.ofSet, hyG]
      show divisorOf (g : X.functionField) y + E y = _
      have := hothers y hyG
      omega

end KLOS.NicePencil.IsPairProof

end
