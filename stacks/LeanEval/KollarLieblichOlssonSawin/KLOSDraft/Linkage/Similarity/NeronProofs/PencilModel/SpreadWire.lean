module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadLine

set_option maxSynthPendingDepth 3

/-!
# Toolkit for the wiring of `exists_kModel`

Monotonicity of `SmoothOver`/`ConnOver`, transport along an isomorphism of the source, and the
finite set of closed points `ratPts A` of `𝔸¹_k` removed from the good open.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules

universe u

namespace KLOS.Lsim

theorem smoothOver_mono {n : ℕ} {X Y : Scheme.{u}} {f : X ⟶ Y} {Ω Ω' : Y.Opens} (h : Ω' ≤ Ω)
    (hf : SmoothOver n f Ω) : SmoothOver n f Ω' := by
  have e : (f ⁻¹ᵁ Ω').ι ≫ f = X.homOfLE (f.preimage_mono h) ≫ (f ⁻¹ᵁ Ω).ι ≫ f := by simp
  unfold SmoothOver at *
  rw [e]
  haveI := hf
  have := smoothOfRelativeDimension_comp 0 n (X.homOfLE (f.preimage_mono h)) ((f ⁻¹ᵁ Ω).ι ≫ f)
  rwa [Nat.zero_add] at this

theorem connOver_mono {X Y : Scheme.{u}} {f : X ⟶ Y} {Ω Ω' : Y.Opens} (h : Ω' ≤ Ω)
    (hf : ConnOver f Ω) : ConnOver f Ω' :=
  fun E _ y hy => hf E y (fun x => h (hy x))

theorem smoothOver_iso {n : ℕ} {X P Y : Scheme.{u}} (a : X ≅ P) (q : P ⟶ Y) (Ω : Y.Opens) :
    SmoothOver n (a.hom ≫ q) Ω ↔ SmoothOver n q Ω := by
  unfold SmoothOver
  have e : ((a.hom ≫ q) ⁻¹ᵁ Ω).ι ≫ a.hom ≫ q = (a.hom ∣_ (q ⁻¹ᵁ Ω)) ≫ (q ⁻¹ᵁ Ω).ι ≫ q := by
    simp
  rw [e]
  haveI := (smoothOfRelativeDimension_isStableUnderBaseChange n).respectsIso
  exact MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension n)
    (a.hom ∣_ (q ⁻¹ᵁ Ω)) _

theorem connected_pullback_iso {X P Y : Scheme.{u}} (a : X ≅ P) (q : P ⟶ Y) {E : Type u}
    [Field E] (y : Spec (.of E) ⟶ Y) :
    ConnectedSpace (pullback (a.hom ≫ q) y : Scheme.{u}) ↔
      ConnectedSpace (pullback q y : Scheme.{u}) := by
  let i : pullback (a.hom ≫ q) y ≅ pullback q y :=
    asIso (pullback.map (a.hom ≫ q) y q y a.hom (𝟙 _) (𝟙 _) (by simp) (by simp))
  exact (Scheme.homeoOfIso i).connectedSpace_iff

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

instance ratLine_isClosedImmersion (a : k) : IsClosedImmersion (ratLine k a) :=
  isClosedImmersion_of_comp_eq_id (Line.toSpec k) _ (ratLine_toSpec k a)

theorem line_not_subsingleton (k : Type u) [Field k] : ¬ Subsingleton (Line k) := by
  intro h
  have e := AffineSpace.SpecIso PUnit.{u+1} (CommRingCat.of k)
  have h2 : Subsingleton (PrimeSpectrum (MvPolynomial PUnit.{u+1} k)) :=
    (Scheme.homeoOfIso e).symm.injective.subsingleton
  let X0 : MvPolynomial PUnit.{u+1} k := MvPolynomial.X PUnit.unit
  let P : Ideal (MvPolynomial PUnit.{u+1} k) :=
    RingHom.ker (MvPolynomial.eval (fun _ => (0 : k)))
  haveI : P.IsPrime := RingHom.ker_isPrime _
  have h3 : (⟨P, inferInstance⟩ : PrimeSpectrum (MvPolynomial PUnit.{u+1} k)) =
      ⟨⊥, inferInstance⟩ := Subsingleton.elim _ _
  have h4 : X0 ∈ P := by simp [P, X0]
  have h5 : P = ⊥ := congrArg PrimeSpectrum.asIdeal h3
  rw [h5] at h4
  have h6 : X0 = 0 := by simpa using h4
  exact MvPolynomial.X_ne_zero (R := k) PUnit.unit h6

/-- The closed points of `𝔸¹_k` given by the elements of `A ⊆ k`. -/
def ratPts (A : Set k) : Set (Line k) :=
  {x | ∃ a ∈ A, ∃ z, x = (ratLine k a).base z}

theorem isClosed_ratPts (A : Set k) (hA : A.Finite) : IsClosed (ratPts A) := by
  have : ratPts A = ⋃ a ∈ A, Set.range (ratLine k a).base := by
    ext x; simp [ratPts, eq_comm]
  rw [this]
  exact hA.isClosed_biUnion fun a _ => (ratLine k a).isClosedEmbedding.isClosed_range

theorem genericPoint_notMem_ratPts (A : Set k) :
    genericPoint (Line k) ∉ ratPts A := by
  rintro ⟨a, -, z, hz⟩
  refine line_not_subsingleton k ⟨fun x y => ?_⟩
  have hcl : closure {genericPoint (Line k)} = Set.univ := (genericPoint_spec (Line k)).def
  have hrange : closure {genericPoint (Line k)} ⊆ Set.range (ratLine k a).base :=
    closure_minimal (by rintro _ rfl; exact ⟨z, hz.symm⟩)
      (ratLine k a).isClosedEmbedding.isClosed_range
  rw [hcl] at hrange
  obtain ⟨w, rfl⟩ := hrange (Set.mem_univ x)
  obtain ⟨w', rfl⟩ := hrange (Set.mem_univ y)
  rw [Subsingleton.elim w w']

theorem genericPoint_mem_of_nonempty (Ω : (Line k).Opens) (h : (Ω : Set (Line k)).Nonempty) :
    genericPoint (Line k) ∈ Ω := by
  obtain ⟨x, hx⟩ := h
  exact (genericPoint_specializes x).mem_open Ω.isOpen hx

theorem ratLine_comp_lineBC (a : k) :
    ratLine K (algebraMap k K a) ≫ lineBC k K = KLOS.Descent.specExt k K ≫ ratLine k a := by
  apply AffineSpace.hom_ext
  · simp [lineBC, AffineSpace.map_over]
  · intro i
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      CommRingCat.comp_apply]
    have h1 : (lineBC k K).appTop (AffineSpace.coord (Spec (.of k)) i) =
        AffineSpace.coord (Spec (.of K)) i := AffineSpace.map_appTop_coord _ _
    rw [h1]
    have h2 : (ratLine k a).appTop (AffineSpace.coord (Spec (.of k)) i) =
        algebraMapΓ (𝟙 (Spec (.of k))) a := ratLine_appTop_coord k a
    rw [h2]
    have h3 : (ratLine K (algebraMap k K a)).appTop (AffineSpace.coord (Spec (.of K)) i) =
        algebraMapΓ (𝟙 (Spec (.of K))) (algebraMap k K a) := ratLine_appTop_coord K _
    rw [h3]
    have h4 := congrArg (fun φ => φ.hom a)
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k K)))
    simp only [CommRingCat.comp_apply, CommRingCat.hom_ofHom] at h4
    simp only [algebraMapΓ, Scheme.Hom.id_appTop, RingHom.comp_apply, CommRingCat.hom_comp]
    exact h4

end KLOS.Lsim

end
