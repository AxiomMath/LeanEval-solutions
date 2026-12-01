module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2_L5DenseFactor
public import StacksFrontier.AlgebraicGeometry.Limits.EventualModuleIsoSection

set_option maxSynthPendingDepth 3

/-!
# The generic fibre as a cofiltered limit of the `p⁻¹ D(g)` (EGA IV 8.5.2, geometric half)

Let `p : Y ⟶ S` with `S` integral, `V ⊆ S` an open (affine in applications).  The nonzero sections
`g ∈ Γ(S, V)` form a codirected preorder (`g ≤ g'` iff `D(g) ⊆ D(g')`), and `g ↦ p⁻¹ D(g)` is a
cofiltered diagram of schemes; the generic fibre `Y_η = Y ×_S Spec K` is its limit
(`isLimit_cone`).  Used by `pic_trivial_on_dense_open` via Stacks Tag 01ZR.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace KLOS.Neron.Spec.R2.Dense

variable {S : Scheme.{u}} [IsIntegral S] (V : S.Opens)

/-- Nonzero sections over `V`. -/
abbrev Idx (V : S.Opens) := {g : Γ(S, V) // g ≠ 0}

instance : Preorder (Idx V) := Preorder.lift (fun g : Idx V => S.basicOpen g.1)

instance [Nonempty V] : Nonempty (Idx V) := ⟨⟨1, one_ne_zero⟩⟩

instance [Nonempty V] : IsDirected (Idx V) (· ≥ ·) :=
  ⟨fun a b => ⟨⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩, by
    show S.basicOpen _ ≤ S.basicOpen _
    rw [Scheme.basicOpen_mul]; exact inf_le_left, by
    show S.basicOpen _ ≤ S.basicOpen _
    rw [Scheme.basicOpen_mul]; exact inf_le_right⟩⟩

variable {Y : Scheme.{u}} (p : Y ⟶ S)

/-- The diagram `g ↦ p⁻¹ D(g)`. -/
abbrev G : Idx V ⥤ Scheme.{u} where
  obj g := (p ⁻¹ᵁ S.basicOpen g.1).toScheme
  map {a b} h := Y.homOfLE (Scheme.Hom.preimage_mono p (leOfHom h))
  map_id _ := by simp
  map_comp _ _ := by simp

variable {V p}

/-- `D(g) ≠ ⊥` for `g ≠ 0` in an integral scheme. -/
theorem basicOpen_ne_bot (g : Idx V) : S.basicOpen g.1 ≠ ⊥ :=
  fun h => g.2 (eq_zero_of_basicOpen_eq_bot _ h)

/-- A generic field point `η : Spec K ⟶ S` hits only the generic point. -/
theorem eta_apply {K : Type u} [Field K] (η : Spec (CommRingCat.of K) ⟶ S)
    (hη : ∃ e : Spec (CommRingCat.of K) ≅ Spec (S.residueField (genericPoint S)),
      η = e.hom ≫ S.fromSpecResidueField (genericPoint S)) (z : Spec (CommRingCat.of K)) :
    η z = genericPoint S := by
  obtain ⟨e, rfl⟩ := hη
  simp [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]

theorem range_fst_subset {K : Type u} [Field K] (η : Spec (CommRingCat.of K) ⟶ S)
    (hη : ∃ e : Spec (CommRingCat.of K) ≅ Spec (S.residueField (genericPoint S)),
      η = e.hom ≫ S.fromSpecResidueField (genericPoint S)) (g : Idx V) :
    Set.range (pullback.fst p η) ⊆ Set.range (Scheme.Opens.ι (p ⁻¹ᵁ S.basicOpen g.1)) := by
  rintro _ ⟨z, rfl⟩
  rw [Scheme.Opens.range_ι]
  show p (pullback.fst p η z) ∈ S.basicOpen g.1
  have h1 : p (pullback.fst p η z) = η (pullback.snd p η z) := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]
  rw [h1, eta_apply η hη]
  have hne := (Opens.ne_bot_iff_nonempty _).mp (basicOpen_ne_bot g)
  exact ((genericPoint_spec S).mem_open_set_iff (S.basicOpen g.1).isOpen).mpr (by simpa using hne)

/-- The leg `Y_η ⟶ p⁻¹ D(g)`. -/
def leg {K : Type u} [Field K] (η : Spec (CommRingCat.of K) ⟶ S)
    (hη : ∃ e : Spec (CommRingCat.of K) ≅ Spec (S.residueField (genericPoint S)),
      η = e.hom ≫ S.fromSpecResidueField (genericPoint S)) (g : Idx V) :
    pullback p η ⟶ (G V p).obj g :=
  (AlgebraicGeometry.IsOpenImmersion.lift (Scheme.Opens.ι (p ⁻¹ᵁ S.basicOpen g.1)) (pullback.fst p η)
    (range_fst_subset η hη g) : pullback p η ⟶ (p ⁻¹ᵁ S.basicOpen g.1).toScheme)

theorem leg_ι {K : Type u} [Field K] (η : Spec (CommRingCat.of K) ⟶ S)
    (hη : ∃ e : Spec (CommRingCat.of K) ≅ Spec (S.residueField (genericPoint S)),
      η = e.hom ≫ S.fromSpecResidueField (genericPoint S)) (g : Idx V) :
    leg η hη g ≫ Scheme.Opens.ι (p ⁻¹ᵁ S.basicOpen g.1) = pullback.fst p η :=
  by
    unfold leg
    exact AlgebraicGeometry.IsOpenImmersion.lift_fac (Scheme.Opens.ι (p ⁻¹ᵁ S.basicOpen g.1))
      (pullback.fst p η) (range_fst_subset η hη g)

theorem leg_map {K : Type u} [Field K] (η : Spec (CommRingCat.of K) ⟶ S)
    (hη : ∃ e : Spec (CommRingCat.of K) ≅ Spec (S.residueField (genericPoint S)),
      η = e.hom ≫ S.fromSpecResidueField (genericPoint S)) {a b : Idx V} (h : a ⟶ b) :
    leg η hη a ≫ (G V p).map h = leg η hη b := by
  refine (cancel_mono (Scheme.Opens.ι (p ⁻¹ᵁ S.basicOpen b.1))).mp ?_
  have e : (G V p).map h ≫ Scheme.Opens.ι (p ⁻¹ᵁ S.basicOpen b.1) =
      Scheme.Opens.ι (p ⁻¹ᵁ S.basicOpen a.1) := Scheme.homOfLE_ι Y (Scheme.Hom.preimage_mono p (leOfHom h))
  refine (Category.assoc (leg η hη a) ((G V p).map h)
    (Scheme.Opens.ι (p ⁻¹ᵁ S.basicOpen b.1))).trans ?_
  rw [e]
  exact (leg_ι (V := V) (p := p) η hη a).trans (leg_ι (V := V) (p := p) η hη b).symm

/-- The cone with vertex the generic fibre. -/
def cone {K : Type u} [Field K] (η : Spec (CommRingCat.of K) ⟶ S)
    (hη : ∃ e : Spec (CommRingCat.of K) ≅ Spec (S.residueField (genericPoint S)),
      η = e.hom ≫ S.fromSpecResidueField (genericPoint S)) : Cone (G V p) where
  pt := pullback p η
  π :=
    { app := leg η hη
      naturality := fun a b h => by
        simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp]
        exact (leg_map η hη h).symm }

/-- Compatible legs of a cone agree after composing with the open immersions. -/
theorem cone_leg_comp [Nonempty V] (s : Cone (G V p)) (a b : Idx V) :
    s.π.app a ≫ Scheme.Opens.ι (p ⁻¹ᵁ S.basicOpen a.1) =
      s.π.app b ≫ Scheme.Opens.ι (p ⁻¹ᵁ S.basicOpen b.1) := by
  have h : ∀ (c a : Idx V) (f : c ⟶ a), s.π.app c ≫ Scheme.Opens.ι (p ⁻¹ᵁ S.basicOpen c.1) =
      s.π.app a ≫ Scheme.Opens.ι (p ⁻¹ᵁ S.basicOpen a.1) := by
    intro c a f
    have e : (G V p).map f ≫ Scheme.Opens.ι (p ⁻¹ᵁ S.basicOpen a.1) =
        Scheme.Opens.ι (p ⁻¹ᵁ S.basicOpen c.1) :=
      Scheme.homOfLE_ι Y (Scheme.Hom.preimage_mono p (leOfHom f))
    have w := s.w f
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp] at w
    rw [← e, ← Category.assoc]
    exact congrArg (· ≫ Scheme.Opens.ι (p ⁻¹ᵁ S.basicOpen a.1)) w
  exact (h _ a (IsCofiltered.minToLeft a b)).symm.trans (h _ b (IsCofiltered.minToRight a b))

/-- **The generic fibre is the limit of the `p⁻¹ D(g)`** (`V` affine, `V ≠ ∅`). -/
def isLimit_cone [Nonempty V] (hV : IsAffineOpen V) {K : Type u} [Field K]
    (η : Spec (CommRingCat.of K) ⟶ S)
    (hη : ∃ e : Spec (CommRingCat.of K) ≅ Spec (S.residueField (genericPoint S)),
      η = e.hom ≫ S.fromSpecResidueField (genericPoint S)) : IsLimit (cone (V := V) (p := p) η hη) := by
  let j₁ : Idx V := ⟨1, one_ne_zero⟩
  haveI : Mono η := by obtain ⟨e, he⟩ := hη; rw [he]; infer_instance
  -- the factorisation of a cone through `η`
  have fac : ∀ s : Cone (G V p), ∃ w : s.pt ⟶ Spec (CommRingCat.of K),
      w ≫ η = (s.π.app j₁ ≫ Scheme.Opens.ι (p ⁻¹ᵁ S.basicOpen j₁.1)) ≫ p := by
    intro s
    obtain ⟨e, he⟩ := hη
    obtain ⟨w₀, hw₀⟩ := exists_lift_residueField hV
      ((s.π.app j₁ ≫ Scheme.Opens.ι (p ⁻¹ᵁ S.basicOpen j₁.1)) ≫ p) (by
        intro g hg
        rintro _ ⟨z, rfl⟩
        have := cone_leg_comp s ⟨g, hg⟩ j₁
        rw [← this]
        show p (Scheme.Opens.ι (p ⁻¹ᵁ S.basicOpen g) (s.π.app ⟨g, hg⟩ z)) ∈ S.basicOpen g
        exact (s.π.app ⟨g, hg⟩ z).2)
    refine ⟨w₀ ≫ e.inv, ?_⟩
    rw [he, Category.assoc, Iso.inv_hom_id_assoc, hw₀]
  refine
    { lift := fun s => pullback.lift (s.π.app j₁ ≫ Scheme.Opens.ι (p ⁻¹ᵁ S.basicOpen j₁.1))
        (fac s).choose (fac s).choose_spec.symm
      fac := fun s g => ?_
      uniq := fun s m hm => ?_ }
  · refine (cancel_mono (Scheme.Opens.ι (p ⁻¹ᵁ S.basicOpen g.1))).mp ?_
    have h1 := leg_ι (V := V) (p := p) η hη g
    have h2 := pullback.lift_fst (s.π.app j₁ ≫ Scheme.Opens.ι (p ⁻¹ᵁ S.basicOpen j₁.1))
      (fac s).choose (fac s).choose_spec.symm
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h1).trans
      (h2.trans (cone_leg_comp s j₁ g)))
  · have hmfst : m ≫ pullback.fst p η =
        s.π.app j₁ ≫ Scheme.Opens.ι (p ⁻¹ᵁ S.basicOpen j₁.1) :=
      (congrArg (m ≫ ·) (leg_ι (V := V) (p := p) η hη j₁).symm).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ Scheme.Opens.ι (p ⁻¹ᵁ S.basicOpen j₁.1))
          (hm j₁)))
    apply pullback.hom_ext
    · exact hmfst.trans (pullback.lift_fst _ _ _).symm
    · refine (cancel_mono η).mp ?_
      have h2 := pullback.lift_snd (s.π.app j₁ ≫ Scheme.Opens.ι (p ⁻¹ᵁ S.basicOpen j₁.1))
        (fac s).choose (fac s).choose_spec.symm
      have c1 : (m ≫ pullback.snd p η) ≫ η = (m ≫ pullback.fst p η) ≫ p :=
        (Category.assoc _ _ _).trans ((congrArg (m ≫ ·) pullback.condition.symm).trans
          (Category.assoc _ _ _).symm)
      refine c1.trans ((congrArg (· ≫ p) hmfst).trans ?_)
      refine ((fac s).choose_spec).symm.trans ?_
      exact (congrArg (· ≫ η) h2).symm.trans (Category.assoc _ _ _)

theorem isAffineHom_G {a b : Idx V} (hV : IsAffineOpen V) (h : a ⟶ b) :
    IsAffineHom ((G V p).map h) := by
  have hab : S.basicOpen a.1 ≤ S.basicOpen b.1 := leOfHom h
  have hpa : IsAffine (S.basicOpen a.1) := hV.basicOpen a.1
  have hpb : IsAffine (S.basicOpen b.1) := hV.basicOpen b.1
  have hS : IsAffineHom (S.homOfLE hab) := inferInstance
  have h1 := isPullback_morphismRestrict p (S.basicOpen a.1)
  have h2 := isPullback_morphismRestrict p (S.basicOpen b.1)
  have sq : IsPullback ((G V p).map h) (p ∣_ S.basicOpen a.1) (p ∣_ S.basicOpen b.1)
      (S.homOfLE hab) := by
    have e1 : (G V p).map h ≫ Scheme.Opens.ι (p ⁻¹ᵁ S.basicOpen b.1) =
        Scheme.Opens.ι (p ⁻¹ᵁ S.basicOpen a.1) :=
      Scheme.homOfLE_ι Y (Scheme.Hom.preimage_mono p (leOfHom h))
    have e2 : S.homOfLE hab ≫ Scheme.Opens.ι (S.basicOpen b.1) =
        Scheme.Opens.ι (S.basicOpen a.1) := Scheme.homOfLE_ι S hab
    refine IsPullback.of_right (h₁₁ := (G V p).map h) (h₂₁ := S.homOfLE hab)
      (by rw [e1, e2]; exact h1.flip) ?_ h2.flip
    rw [← cancel_mono (Scheme.Opens.ι (S.basicOpen b.1))]
    have c1 := morphismRestrict_ι p (S.basicOpen a.1)
    have c2 := morphismRestrict_ι p (S.basicOpen b.1)
    rw [Category.assoc, Category.assoc, c2, ← Category.assoc, e1, e2, c1]
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback sq.flip hS

/-- `p` quasi-compact, `S` locally Noetherian, `p` locally of finite type, `V` affine open:
the schemes `p⁻¹ D(g)` are quasi-compact and quasi-separated. -/
theorem compact_quasiSeparated_G [QuasiSeparated p] [QuasiCompact p]
    (hV : IsAffineOpen V) (g : Idx V) :
    CompactSpace ((G V p).obj g) ∧ QuasiSeparatedSpace ((G V p).obj g) := by
  haveI : IsAffine (S.basicOpen g.1) := hV.basicOpen g.1
  haveI : QuasiCompact (p ∣_ S.basicOpen g.1) := inferInstance
  haveI : QuasiSeparated (p ∣_ S.basicOpen g.1) := inferInstance
  exact ⟨QuasiCompact.compactSpace_of_compactSpace (p ∣_ S.basicOpen g.1),
    quasiSeparatedSpace_of_quasiSeparated (p ∣_ S.basicOpen g.1)⟩

end KLOS.Neron.Spec.R2.Dense
