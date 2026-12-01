module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.Defs
public import StacksFrontier.AlgebraicGeometry.TensorPowerTrivialize.Power
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeNonvanishingLocus

set_option maxSynthPendingDepth 3

/-!
# Powers of sections of `pw L n`

`(s₀, s₁) ↦ (s₀^j, s₁^j)` as sections of `pw L (n * j)`, with the same nonvanishing loci and
the ratio `f ↦ f^j`, via `Stacks.TensorPowerTrivialize.sectionPow` and the equality
`natTensorPow L m = tensorPowModule L m`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Polynomial

universe u

namespace KLOS.S893

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory

section
variable {C : Scheme.{u}} (L : C.Modules) [SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 L]

/-- Transport of a section along an equality of modules. -/
def tr {A B : C.Modules} (h : A = B) {V : C.Opens} (s : Γ(A, V)) : Γ(B, V) :=
  (eqToHom h).app V s

theorem tr_refl {A : C.Modules} {V : C.Opens} (s : Γ(A, V)) : tr rfl s = s := by
  simp [tr]

theorem nonvanishingLocus_tr {A B : C.Modules} (h : A = B) (s : Γ(A, ⊤)) :
    Stacks.Ample.nonvanishingLocus B (tr h s) = Stacks.Ample.nonvanishingLocus A s := by
  subst h; rw [tr_refl]

theorem resU_tr {A B : C.Modules} (h : A = B) (s : Γ(A, ⊤)) (V : C.Opens) :
    resU V (tr h s) = tr h (resU V s) := by
  subst h; simp only [tr_refl]

theorem smul_tr {A B : C.Modules} (h : A = B) {V : C.Opens} (f : Γ(C, V)) (s : Γ(A, V)) :
    tr h (f • s) = f • tr h s := by
  subst h; simp only [tr_refl]

theorem tr_symm_tr {A B : C.Modules} (h : A = B) {V : C.Opens} (s : Γ(A, V)) :
    tr h.symm (tr h s) = s := by
  subst h; simp only [tr_refl]

theorem exists_pow_sections (n j : ℕ) (s0 s1 : Γ(pw L n, ⊤)) :
    ∃ t0 t1 : Γ(pw L (n * (j + 1)), ⊤),
      Stacks.Ample.nonvanishingLocus _ t0 = Stacks.Ample.nonvanishingLocus _ s0 ∧
      Stacks.Ample.nonvanishingLocus _ t1 = Stacks.Ample.nonvanishingLocus _ s1 ∧
      ∀ (V : C.Opens) (f : Γ(C, V)), resU V s0 = f • resU V s1 →
        resU V t0 = f ^ (j + 1) • resU V t1 := by
  have hn : ∀ m : ℕ, Stacks.TensorPowers.natTensorPow L m = pw L m := fun m =>
    Stacks.SectionRingGeometric.natTensorPow_eq_tensorPow
      (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf C) L m
  have hd : Stacks.TensorPowerTrivialize.powDeg n j = n * (j + 1) :=
    Stacks.TensorPowerTrivialize.powDeg_eq n j
  obtain ⟨a0, ha0⟩ := (Stacks.SectionRingGeometric.schemeGlobalSectionsAddEquiv C
    (Stacks.TensorPowers.natTensorPow L n)).surjective (tr (hn n).symm s0)
  obtain ⟨a1, ha1⟩ := (Stacks.SectionRingGeometric.schemeGlobalSectionsAddEquiv C
    (Stacks.TensorPowers.natTensorPow L n)).surjective (tr (hn n).symm s1)
  have ha0' : Stacks.SectionProduct.globalSection C _ a0 = tr (hn n).symm s0 := ha0
  have ha1' : Stacks.SectionProduct.globalSection C _ a1 = tr (hn n).symm s1 := ha1
  have aux : ∀ m, Stacks.TensorPowerTrivialize.powDeg n j = m →
      ∃ t0 t1 : Γ(pw L m, ⊤),
      Stacks.Ample.nonvanishingLocus _ t0 = Stacks.Ample.nonvanishingLocus _ s0 ∧
      Stacks.Ample.nonvanishingLocus _ t1 = Stacks.Ample.nonvanishingLocus _ s1 ∧
      ∀ (V : C.Opens) (f : Γ(C, V)), resU V s0 = f • resU V s1 →
        resU V t0 = f ^ (j + 1) • resU V t1 := by
    intro m hm
    subst hm
    refine ⟨tr (hn _) <| Stacks.SectionProduct.globalSection C _
        (Stacks.TensorPowerTrivialize.sectionPow L a0 j),
      tr (hn _) <| Stacks.SectionProduct.globalSection C _
        (Stacks.TensorPowerTrivialize.sectionPow L a1 j), ?_, ?_, ?_⟩
    · rw [nonvanishingLocus_tr, Stacks.TensorPowerTrivialize.nonvanishingLocus_sectionPow, ha0',
        nonvanishingLocus_tr]
    · rw [nonvanishingLocus_tr, Stacks.TensorPowerTrivialize.nonvanishingLocus_sectionPow, ha1',
        nonvanishingLocus_tr]
    · intro V f hf
      have h1 : Stacks.TensorPowerTrivialize.resTop (Stacks.TensorPowers.natTensorPow L n)
          (Stacks.SectionProduct.globalSection C _ a0) V =
          f • Stacks.TensorPowerTrivialize.resTop (Stacks.TensorPowers.natTensorPow L n)
          (Stacks.SectionProduct.globalSection C _ a1) V := by
        simp only [Stacks.TensorPowerTrivialize.resTop]
        rw [ha0', ha1']
        change resU V _ = f • resU V _
        rw [resU_tr, resU_tr, ← smul_tr, hf]
      have h2 := Stacks.TensorPowerTrivialize.resTop_sectionPow L a1 a0 f h1 j
      simp only [Stacks.TensorPowerTrivialize.resTop] at h2
      rw [resU_tr, resU_tr, ← smul_tr]
      exact congrArg _ h2
  exact aux _ hd

end

theorem isDominant_spec_of_injective {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    (h : Function.Injective φ) : IsDominant (Spec.map (CommRingCat.ofHom φ)) := by
  constructor
  have := (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical (f := φ)).2 (by
    rw [(RingHom.injective_iff_ker_eq_bot φ).1 h]; exact bot_le)
  exact this

section
variable {C : Scheme.{u}} {k : Type u} [Field k] (fC : C ⟶ Spec (.of k))

/-- `g` of the pencil `(U, f)`, for an arbitrary open and function (`Pencil.g` is this). -/
def gAt (U : C.Opens) (f : Γ(C, U)) : U.toScheme ⟶ AffLine k :=
  U.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
    ((U.topIso.inv.hom).comp (Polynomial.eval₂RingHom (@algebraMap k _ _ _ (algGamma fC U)) f)))

/-- `g` restricted to `D_c ∩ U`. -/
def YgAt (U : C.Opens) (f : Γ(C, U)) (c : C) :
    ((Stacks.Chow.integralComponentAt c).subschemeι ⁻¹ᵁ U).toScheme ⟶ AffLine k :=
  morphismRestrict (Stacks.Chow.integralComponentAt c).subschemeι U ≫ gAt fC U f

/-- The goodness condition for the data `(U, f)`. -/
def GoodAt (U : C.Opens) (f : Γ(C, U)) : Prop :=
  ∀ c : C, coheight c = 0 → c ∈ U ∧ IsDominant (YgAt fC U f c)

/-- The `m`-th power map on `𝔸¹`. -/
def powMap (k : Type u) [Field k] (m : ℕ) : AffLine k ⟶ AffLine k :=
  Spec.map (CommRingCat.ofHom (Polynomial.aeval (Polynomial.X ^ m : k[X])).toRingHom)

theorem ring_aux {k A B : Type u} [Field k] [CommRing A] [CommRing B] [Algebra k A] (f : A)
    (ψ : A →+* B) (m : ℕ) :
    ψ.comp (Polynomial.eval₂RingHom (algebraMap k A) (f ^ m)) =
      (ψ.comp (Polynomial.eval₂RingHom (algebraMap k A) f)).comp
        (Polynomial.aeval (Polynomial.X ^ m : k[X])).toRingHom := by
  apply Polynomial.ringHom_ext
  · intro a; simp
  · simp

theorem gAt_pow (U : C.Opens) (f : Γ(C, U)) (m : ℕ) :
    gAt fC U (f ^ m) = gAt fC U f ≫ powMap k m := by
  unfold gAt powMap
  rw [Category.assoc]
  congr 1
  refine (congrArg Spec.map ?_).trans (Spec.map_comp _ _)
  letI := algGamma fC U
  exact congrArg CommRingCat.ofHom (ring_aux (k := k) f _ m)

theorem goodAt_pow (U : C.Opens) (f : Γ(C, U)) (m : ℕ) (hm : 0 < m)
    (h : GoodAt fC U f) : GoodAt fC U (f ^ m) := by
  intro c hc
  obtain ⟨hcU, hdom⟩ := h c hc
  refine ⟨hcU, ?_⟩
  have : YgAt fC U (f ^ m) c = YgAt fC U f c ≫ powMap k m := by
    unfold YgAt; rw [gAt_pow, Category.assoc]
  rw [this]
  have : IsDominant (powMap k m) := by
    apply isDominant_spec_of_injective
    have h := Polynomial.expand_injective (R := k) hm
    intro p q hpq
    have e : ∀ r : k[X], Polynomial.aeval (Polynomial.X ^ m : k[X]) r = Polynomial.expand k m r := by
      intro r
      have := Polynomial.expand_aeval (A := k[X]) m r Polynomial.X
      simpa [Polynomial.aeval_X_left_apply] using this.symm
    apply h
    rw [← e, ← e]
    exact hpq
  infer_instance

theorem transfer_open (U U' : C.Opens) (h : U' = U) (f : Γ(C, U)) :
    ∃ f' : Γ(C, U'),
      (∀ (M : C.Modules) (t0 t1 : Γ(M, ⊤)), resU U t0 = f • resU U t1 →
        resU U' t0 = f' • resU U' t1) ∧
      (GoodAt fC U f → GoodAt fC U' f') := by
  subst h
  exact ⟨f, fun _ _ _ => id, id⟩

end

section
variable {C : Scheme.{u}} (L : C.Modules) [SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 L]

theorem mem_support_iff {M : C.Modules} [SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 M]
    (s : Γ(M, ⊤)) (x : C) :
    x ∈ ((Stacks.Chow.zeroSchemeOfSection C M s).support : Set C) ↔
      x ∉ Stacks.Ample.nonvanishingLocus M s := by
  rw [AlgebraicGeometry.mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme M s x, not_not]
  rfl

variable {k : Type u} [Field k] (fC : C ⟶ Spec (.of k))

theorem good_pencil_pow {n : ℕ} (P : Pencil L n) (hP : P.Good fC) (j : ℕ) (hj : 0 < j) :
    ∃ P' : Pencil L (n * j), P'.Good fC := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  obtain ⟨t0, t1, h0, h1, hrel⟩ := exists_pow_sections L n j P.s0 P.s1
  have hdisj : Disjoint ((Stacks.Chow.zeroSchemeOfSection C (pw L (n * (j + 1))) t0).support : Set C)
      ((Stacks.Chow.zeroSchemeOfSection C (pw L (n * (j + 1))) t1).support : Set C) := by
    rw [Set.disjoint_left]
    intro x hx0 hx1
    rw [mem_support_iff, h0] at hx0
    rw [mem_support_iff, h1] at hx1
    exact hx1 (by
      by_contra hc
      have := Set.disjoint_left.1 P.disj ((mem_support_iff _ x).2 hx0)
      exact this ((mem_support_iff _ x).2 hc))
  have hU : nvOpen (pw L (n * (j + 1))) t1 = P.U :=
    TopologicalSpace.Opens.ext h1
  obtain ⟨f', hf', hg'⟩ := transfer_open fC P.U _ hU (P.f ^ (j + 1))
  refine ⟨⟨t0, t1, hdisj, f', hf' _ t0 t1 (hrel P.U P.f P.hf)⟩, ?_⟩
  exact hg' (goodAt_pow fC P.U P.f (j + 1) (Nat.succ_pos j) hP)

end
end KLOS.S893
end
