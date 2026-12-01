module

public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.NormalBase
public import StacksFrontier.AlgebraicGeometry.InvertibleFunctions.VarietyFieldConditions
public import StacksFrontier.AlgebraicGeometry.ProperSectionsGeom.ReducedSections
public import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.GenericFibre
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.Graph
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.Bertini
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelFamilyGC2
public import StacksFrontier.AlgebraicGeometry.Properties.Regular
public import StacksFrontier.AlgebraicGeometry.Variety.Smooth.Regular
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.SmoothProjectiveVariety

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Ji.GC

/-- **Global sections of an integral proper scheme over a field in which the field is
algebraically closed in the function field**: `k → Γ(X, ⊤)` is bijective. -/
theorem bijective_algebraMap_globalSections {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsIntegral X] [IsProper f]
    (h : letI : Algebra k X.functionField :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫
        X.presheaf.germ ⊤ (genericPoint X) trivial).hom.toAlgebra
      IsAlgClosedIn k X.functionField) :
    Function.Bijective
      (((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom : k →+* Γ(X, ⊤)) := by
  letI : Algebra k Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom.toAlgebra
  have hfin : Module.Finite k Γ(X, ⊤) :=
    Stacks.AlgebraicGeometry.ProperSectionsGeom.moduleFinite_globalSections_of_isProper k f
  have hbot := integralClosure_globalSections_eq_bot_of_isAlgClosedIn_functionField k X f h
  have hint : Algebra.IsIntegral k Γ(X, ⊤) := Algebra.IsIntegral.of_finite k _
  refine ⟨(algebraMap k Γ(X, ⊤)).injective, fun x => ?_⟩
  have : x ∈ integralClosure k Γ(X, ⊤) := hint.isIntegral x
  rw [hbot] at this
  obtain ⟨a, ha⟩ := Algebra.mem_bot.mp this
  exact ⟨a, ha⟩

/-- **Generic fibre of a proper dominant morphism of integral schemes with normal target**:
if `κ(η)` is algebraically closed in the function field of the generic fibre, then the generic
fibre is geometrically connected (Stein factorisation, [Stacks, 0AY8]). -/
theorem geometricallyConnected_generic_fibre {X' Y : Scheme.{u}} (q : X' ⟶ Y)
    [IsIntegral X'] [IsIntegral Y] [IsNormal Y] [IsProper q] [IsDominant q]
    (h : letI : Algebra (Y.residueField (genericPoint Y))
          (q.fiber (genericPoint Y)).functionField :=
        ((Scheme.ΓSpecIso (Y.residueField (genericPoint Y))).inv ≫
          (q.fiberToSpecResidueField (genericPoint Y)).appTop ≫
          (q.fiber (genericPoint Y)).presheaf.germ ⊤
            (genericPoint (q.fiber (genericPoint Y))) trivial).hom.toAlgebra
      IsAlgClosedIn (Y.residueField (genericPoint Y)) (q.fiber (genericPoint Y)).functionField) :
    GeometricallyConnected (q.fiberToSpecResidueField (genericPoint Y)) := by
  have hprop : IsProper (q.fiberToSpecResidueField (genericPoint Y)) :=
    inferInstanceAs (IsProper (pullback.snd q (Y.fromSpecResidueField (genericPoint Y))))
  have hbij := bijective_algebraMap_globalSections
    (k := Y.residueField (genericPoint Y)) (q.fiberToSpecResidueField (genericPoint Y)) h
  refine Stacks.SteinFactorization.geometricallyConnected_fiberToSpecResidueField_genericPoint_of_isNormal
    q ?_ ?_
  · intro x hx
    have hx' : closure {x} ∈ irreducibleComponents X' := hx
    have hcl : closure {x} = Set.univ :=
      Set.eq_univ_of_univ_subset
        (hx'.2 (IrreducibleSpace.isIrreducible_univ X') (Set.subset_univ _))
    have hdense : closure {q x} = Set.univ := by
      refine Set.eq_univ_of_univ_subset ?_
      have h1 : Set.range q ⊆ closure {q x} := by
        rintro _ ⟨z, rfl⟩
        have hz : z ∈ closure {x} := by rw [hcl]; trivial
        exact (specializes_iff_mem_closure.mp ((specializes_iff_mem_closure.mpr hz).map q.continuous))
      have h2 := closure_mono h1
      rw [closure_closure] at h2
      have h3 : closure (Set.range q) = Set.univ := IsDominant.denseRange (f := q) |>.closure_eq
      rw [h3] at h2
      exact h2
    have hg : IsGenericPoint (q x) (Set.univ : Set Y) := hdense
    exact hg.eq (genericPoint_spec Y) ▸ rfl
  · exact (ConcreteCategory.isIso_iff_bijective _).mpr hbij

/-- `ℙᵐ_k` is a normal scheme (it is smooth, hence regular, over a field). -/
instance isNormal_projectiveSpaceOver (k : Type u) [Field k] (m : ℕ) :
    IsNormal (projectiveSpaceOver m (Spec (.of k))) :=
  isNormal_of_isRegular _ (isRegular_of_smooth_over_field
    (projectiveSpaceOver m (Spec (.of k)) ↘ Spec (.of k)))

section Graph

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} {m : ℕ}
  {L : X.Modules} [Stacks.Ample.IsInvertibleModule X L] {σ : Fin (m + 1) → Γ(L, ⊤)}
  {X' : Scheme.{u}} {p : X' ⟶ X} {q : X' ⟶ projectiveSpaceOver m (Spec (.of k))}

/-- If the graph map `φ_σ` is dominant then so is the map `q` of any graph closure. -/
theorem isDominant_q_of_isGraphClosure (hG : KLOS.Ji.IsGraphClosure σ f X' p q)
    (hd : IsDominant (KLOS.Ji.graphMap σ f)) : IsDominant q := by
  haveI := hG.isIso_over
  have h := hG.compat
  rw [← h] at hd
  have h1 : IsDominant ((p ⁻¹ᵁ KLOS.Ji.baseFreeOpen σ).ι ≫ q) :=
    IsDominant.of_comp (inv (p ∣_ KLOS.Ji.baseFreeOpen σ)) (H := hd)
  exact IsDominant.of_comp ((p ⁻¹ᵁ KLOS.Ji.baseFreeOpen σ).ι) (H := h1)

end Graph

/-! ### The Bertini input: `κ(ℙᵐ)` is algebraically closed in the function field of `X'` -/

section Bertini

open Order Classical Stacks.Ample KLOS.LeanEvalDefs
  KLOS.Bertini

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  {L₀ : X.Modules} [IsInvertibleModule X L₀] {d : ℕ}

/-- **Bertini input** (Ji Lemma 3.2; Bertini–Jouanolou).  For `dim X = m + 1`, `m ≥ 2`, `L₀` very
ample, `d ≥ 2`, a general `(m+1)`-tuple `τ` of sections of `L = L₀^d` has the property that for
every normalised graph closure `q : X' ⟶ ℙᵐ` with `q` dominant, the generic fibre `X'_η` is
geometrically connected over `K = k(ℙᵐ) = k(τᵢ/τ₀)`.

The statement is TRUE (it fails for special tuples such as `σᵢ = xᵢ²` on `ℙ^{m+1}`, `L = 𝒪(2)`,
which lie in a proper Veronese-type subsystem; a general tuple does not).  Proof plan: let
`X' → Y' → ℙᵐ` be the Stein factorisation, `Y'` normal and finite of degree `e` over `ℙᵐ`, with
`e = [K' : K]`, `K'` the algebraic closure of `K` in `k(X)`.  The fibre of `q` over a general
`k̄`-point `b` is the strict transform of the curve `C_b = Z(m general combinations of the τᵢ)`,
which is connected by Grothendieck's connectedness theorem (`dim X = m + 1`, `L` ample; same
argument as `locus_connected_codim_one`) and passes through the finite base locus `B` of `τ`
only at regular points of `X` where, for general `τ`, `B` is reduced, so that `C_b` is smooth at
`B` (the `τᵢ` generate `𝔪_β` at `β ∈ B`) and its strict transform is `C_b` itself.  So the
general fibre of `q` is connected, whence `e = 1`.  (Alternatively use
`reducible_members_codim_two`.) -/
theorem exists_generic_geomConnected_genericFibre (hX : NPVar X k f) [IsProper f] {m : ℕ} (hm : 2 ≤ m)
    (hdim : topologicalKrullDim X = ((m + 1 : ℕ) : WithBot ℕ∞)) (hL₀ : IsVeryAmpleModule f L₀)
    (hd : 2 ≤ d)
    (V : KLOS.Bertini.LinSys f (tensorPowModule X L₀ (d : ℤ))) (hV : ContainsVeronese f L₀ d V)
    [FiniteDimensional k V] :
    ∃ S : Set (Fin (m + 1) → V), IsGenericSet (k := k) S ∧ ∀ τ ∈ S,
      ∀ (X' : Scheme.{u}) (p : X' ⟶ X) (q : X' ⟶ projectiveSpaceOver m (Spec (.of k)))
        (hG : IsGraphClosure (L := tensorPowModule X L₀ (d : ℤ)) (fun i => sec (τ i)) f X' p q)
        (hq : IsDominant q),
        haveI := hG.isIntegral
        GeometricallyConnected (q.fiberToSpecResidueField (genericPoint _)) := by
  have hexc : 3 ≤ d ∨ ¬ (m + 1 = 2 ∧ Module.finrank k (⊤ : KLOS.Bertini.LinSys f L₀) = 3) :=
    Or.inr fun h => by omega
  have hset : Setup213 f L₀ (m + 1) d V :=
    ⟨hX, inferInstance, by omega, hdim, hV, hd, hexc⟩
  haveI := hX.charZero
  haveI : Infinite k := Infinite.of_injective ((↑) : ℕ → k) Nat.cast_injective
  refine ⟨_, KLOS.Lefschetz.isGenericSet_of_isGeneral
    ((general_graphClosure_fibres hset).and (general_baseScheme_reduced hset)), ?_⟩
  rintro τ ⟨⟨hfin, -, -⟩, hred⟩ X' p q hG hq
  exact geometricallyConnected_genericFibre_of_good hX hm hdim hL₀ hd τ hfin hred X' p q hG hq


end Bertini

end KLOS.Ji.GC

end
