module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.CartierRestrictionDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Step.Main
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Wire
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Step.Facts
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Step.Kleiman
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.Dim
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.DivisorIntersectionProper
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.ComponentsVanishing
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassOfSection
public import StacksFrontier.AlgebraicGeometry.Algebraization.LefschetzZeroSchemeImprovementHypotheses
public import StacksFrontier.AlgebraicGeometry.Algebraization.LefschetzCompletedStalkDepthCriterion
public import StacksFrontier.AlgebraicGeometry.Chow.FibreCycles.StalkPrimes

set_option maxSynthPendingDepth 3

/-!
# Pieces of `KLOS.Lift6410.CR.restriction_formula`

Let `Z = closure {z}` (`dim Z = s + 1`), `σ` a section of `N` with `z ∉ V(σ)`, `Dv = V(σ) ∩ Z`
(an effective Cartier divisor on `Z` with `N|_Z ≅ 𝒪_Z(Dv)`) and `j : Dv ⟶ Z ⟶ X`.
* `mixedDeg_eq_inter`: `(N·L^s·Z) = (L^s · Dv)` (Stacks 0BEU).
* `inter_eq_sum`: `(L^s · Dv) = Σ_W mult_W (L^s · W)` over the `s`-dimensional components (0BES).
* `height_of_mem_interCompsI` (proved): components of `Z ∩ V(σ)` have dimension `s`.
* `sheafMultiplicity_eq_restrLen` (proved): `length 𝒪_{Dv,w} = length (𝒪_{X,w}/(I_w + J_w))`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Lift6410.CR.Rf

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsProper f]

/-- `V(σ) ∩ Z` as an ideal sheaf on `Z = closure {z}`. -/
def Dv (M : X.Modules) (σ : Γ(M, ⊤)) (z : X) :
    (Stacks.Chow.integralComponentAt z).subscheme.IdealSheafData :=
  (Stacks.Chow.zeroSchemeOfSection X M σ).comap (Stacks.Chow.integralComponentAt z).subschemeι

/-- The closed immersion `V(σ) ∩ Z ⟶ X`. -/
def jj (M : X.Modules) (σ : Γ(M, ⊤)) (z : X) : (Dv M σ z).subscheme ⟶ X :=
  (Dv M σ z).subschemeι ≫ (Stacks.Chow.integralComponentAt z).subschemeι

instance (M : X.Modules) (σ : Γ(M, ⊤)) (z : X) : IsClosedImmersion (jj M σ z) := by
  unfold jj; infer_instance

section

variable (M : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]
  (σ : Γ(M, ⊤)) (z : X)

theorem dv_cartier (hzσ : z ∉ ((Stacks.Chow.zeroSchemeOfSection X M σ).support : Set X)) :
    Stacks.Divisors.IsEffectiveCartierDivisor (Dv M σ z) ∧
    Nonempty ((Scheme.Modules.pullback (Stacks.Chow.integralComponentAt z).subschemeι).obj M ≅
        (Stacks.Divisors.invertibleSheaf (Dv M σ z) :
          (Stacks.Chow.integralComponentAt z).subscheme.Modules)) := by
  have hW : IsIntegral (Stacks.Chow.integralComponentAt z).subscheme :=
    Stacks.Chow.isIntegral_integralComponentAt z
  have hle : ¬ Stacks.Divisors.zeroScheme X M σ ≤ Stacks.Chow.integralComponentAt z := by
    intro h
    apply hzσ
    have h1 := Scheme.IdealSheafData.support_antitone h
    have h2 : z ∈ ((Stacks.Chow.integralComponentAt z).support : Set X) := by
      rw [Stacks.Chow.coe_support_integralComponentAt]; exact subset_closure rfl
    exact h1 h2
  exact P648.Step.iso_comap_zeroScheme M σ _ hW hle

theorem range_jj :
    Set.range (jj M σ z).base =
      closure {z} ∩ ((Stacks.Chow.zeroSchemeOfSection X M σ).support : Set X) := by
  unfold jj Dv
  rw [P648.Step.range_comap_subschemeι, Stacks.Chow.coe_support_integralComponentAt]

theorem dim_integralComponentAt (s : ℕ) (hz : height z = ((s + 1 : ℕ) : ℕ∞)) :
    topologicalKrullDim (Stacks.Chow.integralComponentAt z).subscheme =
      ((s + 1 : ℕ) : WithBot ℕ∞) := by
  rw [KLOS.topologicalKrullDim_integralComponentAt, hz]; rfl

/-- `(N·L^s·Z) = (L^s · (V(σ) ∩ Z))` (Stacks 0BEU). -/
theorem mixedDeg_eq_inter (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (s : ℕ)
    (hz : height z = ((s + 1 : ℕ) : ℕ∞))
    (hzσ : z ∉ ((Stacks.Chow.zeroSchemeOfSection X M σ).support : Set X)) :
    ∃ hD : topologicalKrullDim (Dv M σ z).subscheme ≤ (s : WithBot ℕ∞),
      mixedDeg k f M L z s =
        intersectionNumber k f (jj M σ z) s hD (fun _ => L) := by
  obtain ⟨hcart, ⟨e⟩⟩ := dv_cartier M σ z hzσ
  haveI := hcart
  have hdim := dim_integralComponentAt z s hz
  have hD := topologicalKrullDim_subscheme_le_of_isEffectiveCartierDivisor_of_isProper k f
    (Stacks.Chow.integralComponentAt z).subschemeι s hdim.le (Dv M σ z)
  refine ⟨hD, ?_⟩
  unfold mixedDeg
  rw [dif_pos hdim.le]
  haveI : ∀ j : Fin (s + 1), SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
      ((fun j : Fin (s + 1) => if (j : ℕ) = 0 then M else L) j) := by
    intro j; dsimp only; split_ifs <;> infer_instance
  have h := intersectionNumber_eq_of_isEffectiveCartierDivisor' k f
    (Stacks.Chow.integralComponentAt z).subschemeι s hdim.le
    (fun j : Fin (s + 1) => if (j : ℕ) = 0 then M else L) (Dv M σ z) (by simpa using e)
  refine h.trans ?_
  refine intersectionNumber_eq_of_forall_iso k f _ s _ _ _ (fun q => ⟨eqToIso ?_⟩)
  simp

/-- `(L^s · Dv) = Σ_W mult_W (L^s · W)` over the `s`-dimensional components (Stacks 0BES). -/
theorem inter_eq_sum (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (s : ℕ)
    (hD : topologicalKrullDim (Dv M σ z).subscheme ≤ (s : WithBot ℕ∞)) :
    intersectionNumber k f (jj M σ z) s hD (fun _ => L) =
      ∑ᶠ W : DimIntegralSubscheme
          ((Scheme.Modules.pushforward (jj M σ z)).obj (Stacks.Ample.unitModule (Dv M σ z).subscheme)) s,
        Stacks.Chow.sheafMultiplicity
            ((Scheme.Modules.pushforward (jj M σ z)).obj (Stacks.Ample.unitModule (Dv M σ z).subscheme))
            W.genericPt *
          intersectionNumber k f W.1.subschemeι s W.topologicalKrullDim_le (fun _ => L) :=
  intersectionNumber_eq_sum_dimComponents k f (jj M σ z) s hD _


end

section Mult

variable (M : X.Modules) (σ : Γ(M, ⊤)) (z : X)

theorem ker_stalkMap_jj (w' : (Dv M σ z).subscheme) :
    RingHom.ker ((jj M σ z).stalkMap w').hom =
      IdealSheafData.stalk (Stacks.Chow.zeroSchemeOfSection X M σ) ((jj M σ z).base w') ⊔
        IdealSheafData.stalk (Stacks.Chow.integralComponentAt z) ((jj M σ z).base w') := by
  set Zc := Stacks.Chow.integralComponentAt z with hZc
  set p := (Dv M σ z).subschemeι.base w' with hp
  have hcomp : (jj M σ z).stalkMap w' = Zc.subschemeι.stalkMap p ≫ (Dv M σ z).subschemeι.stalkMap w' := by
    unfold jj; exact Scheme.Hom.stalkMap_comp _ _ _
  have h1 : RingHom.ker ((Dv M σ z).subschemeι.stalkMap w').hom =
      IdealSheafData.stalk (Dv M σ z) p :=
    IdealSheafData.ker_stalkMap_subschemeι_eq_stalk (Dv M σ z) w'
  have h2 : IdealSheafData.stalk (Dv M σ z) p =
      Ideal.map (Zc.subschemeι.stalkMap p).hom
        (IdealSheafData.stalk (Stacks.Chow.zeroSchemeOfSection X M σ) (Zc.subschemeι.base p)) :=
    IdealSheafData.stalk_comap _ _ p
  have h3 : RingHom.ker (Zc.subschemeι.stalkMap p).hom =
      IdealSheafData.stalk Zc (Zc.subschemeι.base p) :=
    IdealSheafData.ker_stalkMap_subschemeι_eq_stalk Zc p
  have hsurj : Function.Surjective (Zc.subschemeι.stalkMap p).hom :=
    Zc.subschemeι.stalkMap_surjective p
  have key : ∀ x, ((jj M σ z).stalkMap w').hom x =
      ((Dv M σ z).subschemeι.stalkMap w').hom ((Zc.subschemeι.stalkMap p).hom x) := by
    intro x; rw [hcomp]; rfl
  have hker : RingHom.ker ((jj M σ z).stalkMap w').hom =
      Ideal.comap (Zc.subschemeι.stalkMap p).hom
        (RingHom.ker ((Dv M σ z).subschemeι.stalkMap w').hom) := by
    ext x; rw [RingHom.mem_ker, key]; exact Iff.rfl
  rw [hker, h1, h2, Ideal.comap_map_of_surjective _ hsurj, ← RingHom.ker_eq_comap_bot, h3]
  rfl


theorem sheafMultiplicity_eq_restrLen (w : X) (hw : w ∈ Set.range (jj M σ z).base) :
    Stacks.Chow.sheafMultiplicity
        ((Scheme.Modules.pushforward (jj M σ z)).obj (Stacks.Ample.unitModule (Dv M σ z).subscheme))
        w =
      ((restrLen (Stacks.Chow.zeroSchemeOfSection X M σ) (Stacks.Chow.integralComponentAt z) w).toNat : ℤ) := by
  obtain ⟨w', rfl⟩ := hw
  unfold Stacks.Chow.sheafMultiplicity restrLen
  have hlen := Stacks.Chow.length_stalk_pushforwardStructureSheaf (jj M σ z) w'
    (IsClosedImmersion.isClosedEmbedding (jj M σ z)).isInducing
  rw [show (jj M σ z).base w' = (jj M σ z) w' from rfl] at *
  rw [hlen]
  congr 2
  letI : Module (X.presheaf.stalk ((jj M σ z) w')) ((Dv M σ z).subscheme.presheaf.stalk w') :=
    Module.compHom _ ((jj M σ z).stalkMap w').hom
  have hψ : Function.Surjective ((jj M σ z).stalkMap w').hom := (jj M σ z).stalkMap_surjective w'
  let lin : X.presheaf.stalk ((jj M σ z) w') →ₗ[X.presheaf.stalk ((jj M σ z) w')]
      (Dv M σ z).subscheme.presheaf.stalk w' :=
    { toFun := fun r => ((jj M σ z).stalkMap w').hom r
      map_add' := fun a b => map_add _ a b
      map_smul' := fun r b => by
        show ((jj M σ z).stalkMap w').hom (r * b) = ((jj M σ z).stalkMap w').hom r *
          ((jj M σ z).stalkMap w').hom b
        exact map_mul _ r b }
  have hk : LinearMap.ker lin = IdealSheafData.stalk (Stacks.Chow.zeroSchemeOfSection X M σ) ((jj M σ z).base w') ⊔
        IdealSheafData.stalk (Stacks.Chow.integralComponentAt z) ((jj M σ z).base w') := by
    rw [← ker_stalkMap_jj M σ z w']
    ext x; exact Iff.rfl
  have e := (lin.quotKerEquivOfSurjective hψ)
  exact (((Submodule.quotEquivOfEq _ _ hk).symm.trans e).length_eq).symm

end Mult

section Assembly

variable (M : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]
  (σ : Γ(M, ⊤)) (z : X)

/-- `i_* 𝒪_{V(σ) ∩ Z}`. -/
abbrev FF : X.Modules :=
  (Scheme.Modules.pushforward (jj M σ z)).obj (Stacks.Ample.unitModule (Dv M σ z).subscheme)

theorem supp_FF : SheafOfModules.supp (FF M σ z) =
    closure {z} ∩ ((Stacks.Chow.zeroSchemeOfSection X M σ).support : Set X) := by
  rw [Stacks.Chow.supp_pushforwardStructureSheaf, ← range_jj]

variable {M σ z} in
theorem genericPt_eq_of_integralComponentAt {s : ℕ} (W : DimIntegralSubscheme (FF M σ z) s) (w : X)
    (e : W.1 = Stacks.Chow.integralComponentAt w) : W.genericPt = w := by
  have hW := W.2.1
  have h1 : (W.1.support : Set X) = closure {W.genericPt} :=
    Stacks.Chow.support_eq_closure_genericPointOf W.1 hW
  rw [e, Stacks.Chow.coe_support_integralComponentAt] at h1
  exact (inseparable_iff_closure_eq.2 h1.symm).eq

variable {M σ z} in
theorem height_genericPt {s : ℕ} (W : DimIntegralSubscheme (FF M σ z) s) :
    height W.genericPt = (s : ℕ∞) := by
  have hW := W.2.1
  have e : Stacks.Chow.integralComponentAt W.genericPt = W.1 :=
    Stacks.Chow.integralComponentAt_genericPointOf W.1 hW
  have := KLOS.topologicalKrullDim_integralComponentAt W.genericPt
  rw [e, W.2.2.2] at this
  exact_mod_cast this.symm

variable {M σ z} in
theorem intersectionNumber_eq_cycleDegree {s : ℕ} (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (W : DimIntegralSubscheme (FF M σ z) s) :
    intersectionNumber k f W.1.subschemeι s W.topologicalKrullDim_le (fun _ => L) =
      cycleDegree k f L W.genericPt := by
  have hW := W.2.1
  have e : Stacks.Chow.integralComponentAt W.genericPt = W.1 :=
    Stacks.Chow.integralComponentAt_genericPointOf W.1 hW
  have hdim' : topologicalKrullDim (Stacks.Chow.integralComponentAt W.genericPt).subscheme ≤
      (s : WithBot ℕ∞) := by rw [e]; exact W.topologicalKrullDim_le
  have hts : (height W.genericPt).toNat = s := by rw [height_genericPt W]; rfl
  rw [KLOS.cycleDegree_eq_intersectionNumber (k := k) L W.genericPt s hts hdim']
  exact (P648.Step.intersectionNumber_congr_ideal (k := k) (f := f) e s hdim' _ _).symm

theorem genericPt_injective (s : ℕ) :
    Function.Injective (fun W : DimIntegralSubscheme (FF M σ z) s => W.genericPt) := by
  intro W W' h
  apply Subtype.ext
  have e : Stacks.Chow.integralComponentAt W.genericPt = W.1 :=
    Stacks.Chow.integralComponentAt_genericPointOf W.1 W.2.1
  have e' : Stacks.Chow.integralComponentAt W'.genericPt = W'.1 :=
    Stacks.Chow.integralComponentAt_genericPointOf W'.1 W'.2.1
  rw [← e, ← e']; exact congrArg _ h

end Assembly

section Assembly2

variable (M : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]
  (σ : Γ(M, ⊤)) (z : X)

/-- Points of `Z ∩ V(σ)` have height at most `s`. -/
theorem height_le_of_mem_range (s : ℕ) (hD : topologicalKrullDim (Dv M σ z).subscheme ≤ (s : WithBot ℕ∞))
    (v : X) (hv : v ∈ closure {z} ∩ ((Stacks.Chow.zeroSchemeOfSection X M σ).support : Set X)) :
    height v ≤ (s : ℕ∞) := by
  rw [← range_jj] at hv
  have hcl : closure ({v} : Set X) ⊆ Set.range (jj M σ z).base := by
    refine closure_minimal (Set.singleton_subset_iff.2 hv) ?_
    exact (IsClosedImmersion.isClosedEmbedding (jj M σ z)).isClosed_range
  have h1 : topologicalKrullDim (closure ({v} : Set X)) ≤ topologicalKrullDim (Set.range (jj M σ z).base) :=
    (Topology.IsEmbedding.inclusion hcl).isInducing.topologicalKrullDim_le
  have h3 := topologicalKrullDim_closure_singleton_eq_height v
  have h2 := Stacks.Divisors.topologicalKrullDim_eq_range_of_isClosedImmersion (jj M σ z)
  have h4 := h1.trans (h2 ▸ hD)
  rw [h3] at h4
  exact_mod_cast h4

theorem genericPt_mem_interCompsI (s : ℕ)
    (hD : topologicalKrullDim (Dv M σ z).subscheme ≤ (s : WithBot ℕ∞))
    (W : DimIntegralSubscheme (FF M σ z) s) :
    W.genericPt ∈ interCompsI (Stacks.Chow.zeroSchemeOfSection X M σ) z := by
  have hW := W.2.1
  have h1 : (W.1.support : Set X) = closure {W.genericPt} :=
    Stacks.Chow.support_eq_closure_genericPointOf W.1 hW
  have hsub : closure {W.genericPt} ⊆ closure ({z} : Set X) ∩
      ((Stacks.Chow.zeroSchemeOfSection X M σ).support : Set X) := by
    rw [← h1, ← supp_FF]; exact W.2.2.1
  refine ⟨⟨isIrreducible_singleton.closure, hsub⟩, ?_⟩
  rintro S ⟨hSirr, hST⟩ hle
  have hg : W.genericPt ∈ S := hle (subset_closure rfl)
  set v := hSirr.genericPoint with hvdef
  have hgen : IsGenericPoint v (closure S) := hSirr.isGenericPoint_genericPoint_closure
  have hvS : closure ({v} : Set X) = closure S := hgen.def
  have hTcl : IsClosed (closure ({z} : Set X) ∩
      ((Stacks.Chow.zeroSchemeOfSection X M σ).support : Set X)) :=
    isClosed_closure.inter (Stacks.Chow.zeroSchemeOfSection X M σ).support.isClosed
  have hvT : v ∈ closure ({z} : Set X) ∩
      ((Stacks.Chow.zeroSchemeOfSection X M σ).support : Set X) := by
    have : v ∈ closure ({v} : Set X) := subset_closure rfl
    rw [hvS] at this
    exact closure_minimal hST hTcl this
  have hvg : v ⤳ W.genericPt := specializes_iff_mem_closure.2 (hvS ▸ subset_closure hg)
  have hgv : W.genericPt ⤳ v := by
    by_contra hn
    have hlt : W.genericPt < v :=
      lt_of_le_not_ge (show W.genericPt ≤ v from hvg) (fun h => hn (show W.genericPt ⤳ v from h))
    have hs : height W.genericPt < ⊤ := by rw [height_genericPt W]; exact ENat.coe_lt_top s
    have h1 := Order.height_strictMono hlt hs
    have h2 := height_le_of_mem_range M σ z s hD v hvT
    rw [height_genericPt W] at h1
    exact absurd (lt_of_lt_of_le h1 h2) (lt_irrefl _)
  calc S ⊆ closure S := subset_closure
    _ = closure {v} := hvS.symm
    _ ⊆ closure {W.genericPt} := closure_minimal (Set.singleton_subset_iff.2
        (specializes_iff_mem_closure.1 hgv)) isClosed_closure

end Assembly2

section Assembly3

variable (M : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]
  (σ : Γ(M, ⊤)) (z : X)

/-- Every component `w` of `Z ∩ V(σ)` has dimension `s`: `dim 𝒪_{X,w}/P_z ≤ 1` by Krull's
Hauptidealsatz (`V(σ)` is locally principal and `closure {w}` is maximal in `Z ∩ V(σ)`), so
`dim closure {w} ≥ dim closure {z} - 1 = s` (`ringKrullDim_quotient_add_dimClosureAt`); the
other inequality is `height_le_of_mem_range`. -/
theorem height_of_mem_interCompsI (k : Type u) [Field k] (f : X ⟶ Spec (.of k)) [IsProper f]
    (s : ℕ) (hz : height z = ((s + 1 : ℕ) : ℕ∞))
    (hzσ : z ∉ ((Stacks.Chow.zeroSchemeOfSection X M σ).support : Set X)) (w : X)
    (hw : w ∈ interCompsI (Stacks.Chow.zeroSchemeOfSection X M σ) z) :
    height w = (s : ℕ∞) := by
  obtain ⟨hcart, -⟩ := dv_cartier M σ z hzσ
  haveI := hcart
  have hdim := dim_integralComponentAt z s hz
  have hD := topologicalKrullDim_subscheme_le_of_isEffectiveCartierDivisor_of_isProper k f
    (Stacks.Chow.integralComponentAt z).subschemeι s hdim.le (Dv M σ z)
  set I := Stacks.Chow.zeroSchemeOfSection X M σ with hI
  have hTcl : IsClosed (closure ({z} : Set X) ∩ (I.support : Set X)) :=
    isClosed_closure.inter I.support.isClosed
  have hwT : w ∈ closure ({z} : Set X) ∩ (I.support : Set X) := hw.1.2 (subset_closure rfl)
  have hle : height w ≤ (s : ℕ∞) := height_le_of_mem_range M σ z s hD w hwT
  haveI : LocallyOfFiniteType f := inferInstance
  have hzw : z ⤳ w := specializes_iff_mem_closure.2 hwT.1
  obtain ⟨P, hP⟩ : z ∈ Set.range (X.fromSpecStalk w) := by
    rw [Scheme.range_fromSpecStalk]; exact hzw
  have key := Stacks.Algebraization.ringKrullDim_quotient_add_dimClosureAt k f w P
  rw [hP] at key
  have hdz : Stacks.Algebraization.dimClosureAt X z = ((s + 1 : ℕ) : WithBot ℕ∞) := by
    unfold Stacks.Algebraization.dimClosureAt
    rw [topologicalKrullDim_closure_singleton_eq_height, hz]; rfl
  have hdw : Stacks.Algebraization.dimClosureAt X w = (height w : WithBot ℕ∞) := by
    unfold Stacks.Algebraization.dimClosureAt
    rw [topologicalKrullDim_closure_singleton_eq_height]
  rw [hdz, hdw] at key
  -- the Hauptidealsatz
  obtain ⟨U, hxU, a, ha⟩ := Stacks.Divisors.isLocallyPrincipal_zeroScheme X M σ w
  have hastalk : IdealSheafData.stalk I w =
      Ideal.span {(X.presheaf.germ U.1 w hxU).hom a} :=
    IdealSheafData.stalk_eq_span_germ_of_ideal_eq_span hxU ha
  have hsupp : w ∈ I.support := hwT.2
  have hle_max : IdealSheafData.stalk I w ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk w) :=
    (IdealSheafData.stalk_le_maximalIdeal_iff_mem_support I w).2 hsupp
  have hamem : (X.presheaf.germ U.1 w hxU).hom a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk w) :=
    hle_max (hastalk ▸ Ideal.mem_span_singleton_self _)
  have hone : ringKrullDim (X.presheaf.stalk w ⧸ P.asIdeal) ≤ 1 := by
    refine Stacks.Algebraization.ringKrullDim_quotient_le_one_of_forall_prime_eq P.asIdeal hamem ?_
    intro Q hQ hPQ haQ
    let Qp : PrimeSpectrum (X.presheaf.stalk w) := ⟨Q, hQ⟩
    have hy : X.fromSpecStalk w Qp ⤳ w := (Scheme.range_fromSpecStalk (x := w)).subset ⟨Qp, rfl⟩
    have hzy : z ⤳ X.fromSpecStalk w Qp := by
      rw [← hP]
      exact ((PrimeSpectrum.le_iff_specializes P Qp).1 hPQ).map (X.fromSpecStalk w).continuous
    have hyI : X.fromSpecStalk w Qp ∈ I.support := by
      haveI := Stacks.Chow.isLocalization_stalk_of_specializes hy Qp rfl
      letI : Algebra (X.presheaf.stalk w) (X.presheaf.stalk (X.fromSpecStalk w Qp)) :=
        (X.presheaf.stalkSpecializes hy).hom.toAlgebra
      rw [← IdealSheafData.stalk_le_maximalIdeal_iff_mem_support,
        Stacks.Chow.idealStalk_eq_map_stalkSpecializes I hy]
      calc Ideal.map (X.presheaf.stalkSpecializes hy).hom (IdealSheafData.stalk I w)
          ≤ Ideal.map (algebraMap (X.presheaf.stalk w) (X.presheaf.stalk (X.fromSpecStalk w Qp))) Q :=
            Ideal.map_mono (by rw [hastalk, Ideal.span_le, Set.singleton_subset_iff]; exact haQ)
        _ = IsLocalRing.maximalIdeal _ := IsLocalization.AtPrime.map_eq_maximalIdeal Q _
        _ ≤ _ := le_rfl
    have hyT : X.fromSpecStalk w Qp ∈ closure ({z} : Set X) ∩ (I.support : Set X) :=
      ⟨specializes_iff_mem_closure.1 hzy, hyI⟩
    have hcl : closure ({X.fromSpecStalk w Qp} : Set X) ⊆ closure ({z} : Set X) ∩ (I.support : Set X) :=
      closure_minimal (Set.singleton_subset_iff.2 hyT) hTcl
    have hmax := hw.2 (y := closure ({X.fromSpecStalk w Qp} : Set X))
      ⟨isIrreducible_singleton.closure, hcl⟩ (specializes_iff_closure_subset.1 hy)
    have hwy : w ⤳ X.fromSpecStalk w Qp := specializes_iff_closure_subset.2 hmax
    have heq : X.fromSpecStalk w Qp = w := (hy.antisymm hwy).eq
    have hQp : Qp = IsLocalRing.closedPoint (X.presheaf.stalk w) :=
      (X.fromSpecStalk w).isEmbedding.injective (heq.trans Scheme.fromSpecStalk_closedPoint.symm)
    exact congrArg PrimeSpectrum.asIdeal hQp
  have h3 := P648.Step.arith_aux _ _ s key hone
  have h4 : (s : ℕ∞) ≤ height w := by exact_mod_cast h3
  exact le_antisymm hle h4

theorem finite_dimIntegral (k : Type u) [Field k] (f : X ⟶ Spec (.of k)) [IsProper f] (s : ℕ)
    (hD : topologicalKrullDim (Dv M σ z).subscheme ≤ (s : WithBot ℕ∞)) :
    Finite (DimIntegralSubscheme (FF M σ z) s) := by
  haveI := P648.compactSpace_of_proper (f := f)
  haveI : IsNoetherian X := isNoetherian_of_isProper_of_locallyOfFiniteType k f
  haveI : TopologicalSpace.NoetherianSpace X := inferInstance
  rcases lt_or_eq_of_le hD with hlt | heq
  · haveI := isEmpty_dimIntegralSubscheme_of_topologicalKrullDim_lt (FF M σ z) (d := s)
      (by
        rw [Stacks.Chow.supp_pushforwardStructureSheaf, topologicalKrullDim_range_eq,
          ] ; exact hlt)
    infer_instance
  · have hs : topologicalKrullDim (SheafOfModules.supp (FF M σ z)) = (s : WithBot ℕ∞) := by
      rw [Stacks.Chow.supp_pushforwardStructureSheaf, topologicalKrullDim_range_eq]; exact heq
    haveI := finite_topDimIntegralSubscheme k f (FF M σ z)
    exact Finite.of_injective
      (fun W : DimIntegralSubscheme (FF M σ z) s =>
        (⟨W.1, W.2.1, W.2.2.1, W.2.2.2.trans hs.symm⟩ : TopDimIntegralSubscheme (FF M σ z)))
      (fun W W' h => Subtype.ext (show W.1 = W'.1 from congrArg (fun T : TopDimIntegralSubscheme (FF M σ z) => T.1) h))

theorem exists_of_mem_interCompsI (s : ℕ) (w : X)
    (hw : w ∈ interCompsI (Stacks.Chow.zeroSchemeOfSection X M σ) z) (hh : height w = (s : ℕ∞)) :
    ∃ W : DimIntegralSubscheme (FF M σ z) s, W.genericPt = w := by
  have hsub : (closure ({w} : Set X)) ⊆ closure ({z} : Set X) ∩
      ((Stacks.Chow.zeroSchemeOfSection X M σ).support : Set X) := hw.1.2
  let W : DimIntegralSubscheme (FF M σ z) s :=
    ⟨Stacks.Chow.integralComponentAt w, Stacks.Chow.isIntegral_integralComponentAt w, by
      rw [Stacks.Chow.coe_support_integralComponentAt, supp_FF]; exact hsub, by
      rw [KLOS.topologicalKrullDim_integralComponentAt, hh]; rfl⟩
  exact ⟨W, genericPt_eq_of_integralComponentAt W w rfl⟩

/-- **The restriction formula**, in terms of `interCompsI`. -/
theorem restriction_formula' (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (s : ℕ)
    (hz : height z = ((s + 1 : ℕ) : ℕ∞))
    (hzσ : z ∉ ((Stacks.Chow.zeroSchemeOfSection X M σ).support : Set X)) :
    (mixedDeg k f M L z s : ℝ) =
      ∑ᶠ w ∈ interCompsI (Stacks.Chow.zeroSchemeOfSection X M σ) z,
        ((restrLen (Stacks.Chow.zeroSchemeOfSection X M σ)
          (Stacks.Chow.integralComponentAt z) w).toNat : ℝ) * (cycleDegree k f L w : ℝ) := by
  obtain ⟨hD, h1⟩ := mixedDeg_eq_inter (k := k) (f := f) M σ z L s hz hzσ
  rw [h1, inter_eq_sum (k := k) (f := f) M σ z L s hD]
  haveI := finite_dimIntegral M σ z k f s hD
  haveI := Fintype.ofFinite (DimIntegralSubscheme (FF M σ z) s)
  have hinj := genericPt_injective M σ z s
  have hrange : Set.range (fun W : DimIntegralSubscheme (FF M σ z) s => W.genericPt) =
      interCompsI (Stacks.Chow.zeroSchemeOfSection X M σ) z := by
    ext w
    constructor
    · rintro ⟨W, rfl⟩; exact genericPt_mem_interCompsI M σ z s hD W
    · intro hw
      exact exists_of_mem_interCompsI M σ z s w hw (height_of_mem_interCompsI M σ z k f s hz hzσ w hw)
  rw [← hrange, finsum_mem_range hinj, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  push_cast
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [intersectionNumber_eq_cycleDegree L W,
    sheafMultiplicity_eq_restrLen M σ z W.genericPt ?_]
  · push_cast; rfl
  · rw [range_jj]
    exact (genericPt_mem_interCompsI M σ z s hD W).1.2 (subset_closure rfl)

end Assembly3

end KLOS.Lift6410.CR.Rf

end
