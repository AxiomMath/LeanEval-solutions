module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadSteinAlg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadSteinGeneral
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.IsIsoAppTop
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.Noetherian
public import StacksFrontier.AlgebraicGeometry.ProperGeomConnected.Basic

set_option maxSynthPendingDepth 3

/-!
# Stein data for a proper integral scheme over `Spec K[t]` (abstract part of `exists_stein_data`)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial

universe u

namespace KLOS.Lsim

/-- If `f : X ⟶ Spec A` is proper, `A → Γ(X, ⊤)` is bijective and `f` has a disconnected pullback
along a field-valued point, we get a contradiction (Stein factorisation, `f` geometrically
connected). -/
theorem connectedSpace_pullback_of_bijective_appTop {X : Scheme.{u}} {A : CommRingCat.{u}}
    (f : X ⟶ Spec A) [IsProper f]
    (hb : Function.Bijective ((Scheme.ΓSpecIso A).inv ≫ f.appTop).hom)
    (E : Type u) [Field E] (y : Spec (.of E) ⟶ Spec A) :
    ConnectedSpace (pullback f y : Scheme.{u}) := by
  haveI : IsIso ((Scheme.ΓSpecIso A).inv ≫ f.appTop) := (ConcreteCategory.isIso_iff_bijective _).2 hb
  haveI : IsIso f.appTop := IsIso.of_isIso_comp_left (Scheme.ΓSpecIso A).inv _
  have := Stacks.SteinFactorization.geometricallyConnected_of_isIso_appTop f
  exact pullback_of_geometrically this.geometrically_connectedSpace E y


section Topology

variable {X : Scheme.{u}} {A : CommRingCat.{u}} (f : X ⟶ Spec A)

/-- The ring map `A ⟶ Γ(X, ⊤)` attached to `f : X ⟶ Spec A`. -/
abbrev fRing : A ⟶ Γ(X, ⊤) := (Scheme.ΓSpecIso A).inv ≫ f.appTop

/-- `f` factors as `X ⟶ Spec Γ(X, ⊤) ⟶ Spec A`. -/
theorem eq_toSpecΓ_comp_specMap : f = X.toSpecΓ ≫ Spec.map (fRing f) := by
  have h := Scheme.toSpecΓ_naturality f
  have h2 := toSpecΓ_SpecMap_ΓSpecIso_inv A
  calc f = f ≫ (Spec A).toSpecΓ ≫ Spec.map (Scheme.ΓSpecIso A).inv := by rw [h2, Category.comp_id]
    _ = X.toSpecΓ ≫ Spec.map (fRing f) := by
      rw [← Category.assoc, h, Category.assoc, ← Spec.map_comp]

theorem base_eq_comap (x : X) :
    f.base x = PrimeSpectrum.comap (fRing f).hom (X.toSpecΓ.base x) := by
  conv_lhs => rw [eq_toSpecΓ_comp_specMap f]
  rfl


/-- For `X` integral and proper over an affine scheme, `X ⟶ Spec Γ(X, ⊤)` is surjective (it is proper,
hence closed, and dominant since `Γ(X, ⊤)` is a domain whose nonzero elements have nonempty
non-vanishing locus). -/
theorem surjective_toSpecΓ_of_integral [IsIntegral X] [IsAffine (Spec A)] [IsProper f] :
    Function.Surjective X.toSpecΓ.base := by
  haveI : IsProper X.toSpecΓ := Stacks.AlgebraicGeometry.ProperGeomConnected.isProper_toSpecΓ f
  have hcl : IsClosed (Set.range X.toSpecΓ.base) := X.toSpecΓ.isClosedMap.isClosed_range
  have hdense : Dense (Set.range X.toSpecΓ.base) := by
    refine (PrimeSpectrum.isTopologicalBasis_basic_opens (R := Γ(X, ⊤))).dense_iff.2 ?_
    rintro _ ⟨b, rfl⟩ ⟨𝔮, h𝔮⟩
    have hb : b ≠ 0 := by
      rintro rfl
      exact h𝔮 (by simp)
    have hne : (X.basicOpen b : Set X).Nonempty := by
      rw [← TopologicalSpace.Opens.ne_bot_iff_nonempty]
      exact (basicOpen_eq_bot_iff b).not.2 hb
    obtain ⟨x, hx⟩ := hne
    refine ⟨X.toSpecΓ.base x, ?_, x, rfl⟩
    have hx' : x ∈ X.toSpecΓ ⁻¹ᵁ PrimeSpectrum.basicOpen b := by
      rw [Scheme.toSpecΓ_preimage_basicOpen]; exact hx
    exact hx'
  intro y
  have : y ∈ Set.range X.toSpecΓ.base := by
    rw [← hcl.closure_eq]
    exact hdense.closure_eq ▸ Set.mem_univ y
  exact this


theorem IsIdempotentElem.eq_zero_of_pow_eq_zero' {R : Type*} [CommRing R] {e : R}
    (he : IsIdempotentElem e) {n : ℕ} (hn : e ^ n = 0) : e = 0 := by
  rcases n with _ | n
  · have : (1 : R) = 0 := by simpa using hn
    calc e = e * 1 := (mul_one e).symm
      _ = e * 0 := by rw [this]
      _ = 0 := mul_zero e
  · rw [he.pow_succ_eq] at hn
    exact hn

/-- The fibre `{𝔮 | 𝔮 ∩ A = 𝔭}` of `Spec B ⟶ Spec A` over a maximal ideal `𝔭` is not preconnected
as soon as `B / 𝔭 B` has a nontrivial idempotent. -/
theorem not_isPreconnected_fibre_of_idempotent {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (𝔭 : PrimeSpectrum A) (hmax : 𝔭.asIdeal.IsMaximal)
    (e : B ⧸ Ideal.map φ 𝔭.asIdeal) (he : IsIdempotentElem e) (h0 : e ≠ 0) (h1 : e ≠ 1) :
    ¬ _root_.IsPreconnected {𝔮 : PrimeSpectrum B | PrimeSpectrum.comap φ 𝔮 = 𝔭} := by
  intro hVpre
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective e
  set I := Ideal.map φ 𝔭.asIdeal with hI
  set V : Set (PrimeSpectrum B) := {𝔮 | PrimeSpectrum.comap φ 𝔮 = 𝔭} with hV
  have hVI : ∀ 𝔮 : PrimeSpectrum B, 𝔮 ∈ V ↔ I ≤ 𝔮.asIdeal := by
    intro 𝔮
    rw [hI, Ideal.map_le_iff_le_comap]
    constructor
    · intro h
      have h' : Ideal.comap φ 𝔮.asIdeal = 𝔭.asIdeal := congrArg PrimeSpectrum.asIdeal h
      exact h'.ge
    · intro h
      have hne : Ideal.comap φ 𝔮.asIdeal ≠ ⊤ := (Ideal.comap_isPrime φ 𝔮.asIdeal).ne_top
      exact PrimeSpectrum.ext (hmax.eq_of_le hne h).symm
  have hbb : b * b - b ∈ I := by
    have : Ideal.Quotient.mk I (b * b) = Ideal.Quotient.mk I b := by
      rw [map_mul]; exact he.eq
    rw [← sub_eq_zero, ← map_sub] at this
    exact Ideal.Quotient.eq_zero_iff_mem.1 this
  have hprod : ∀ 𝔮 ∈ V, b * (1 - b) ∈ 𝔮.asIdeal := by
    intro 𝔮 h𝔮
    have := ((hVI 𝔮).1 h𝔮) hbb
    have h2 : b * (1 - b) = -(b * b - b) := by ring
    rw [h2]
    exact (Ideal.neg_mem_iff _).2 this
  have hcover : V ⊆ (PrimeSpectrum.basicOpen b : Set _) ∪
      (PrimeSpectrum.basicOpen (1 - b) : Set _) := by
    intro 𝔮 _
    by_contra hc
    simp only [Set.mem_union, SetLike.mem_coe, PrimeSpectrum.mem_basicOpen, not_or, not_not] at hc
    apply 𝔮.isPrime.ne_top
    rw [Ideal.eq_top_iff_one]
    have := 𝔮.asIdeal.add_mem hc.1 hc.2
    simpa using this
  have hdisj : V ∩ ((PrimeSpectrum.basicOpen b : Set _) ∩
      (PrimeSpectrum.basicOpen (1 - b) : Set _)) = ∅ := by
    ext 𝔮
    simp only [Set.mem_inter_iff, SetLike.mem_coe, PrimeSpectrum.mem_basicOpen,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro h𝔮 h1 h2
    exact (𝔮.isPrime.mem_or_mem (hprod 𝔮 h𝔮)).elim h1 h2
  have hsub := isPreconnected_iff_subset_of_disjoint.1 hVpre _ _
    (PrimeSpectrum.basicOpen b).isOpen (PrimeSpectrum.basicOpen (1 - b)).isOpen hcover hdisj
  have hrad : ∀ c : B, (∀ 𝔮 ∈ V, c ∈ 𝔮.asIdeal) → IsNilpotent (Ideal.Quotient.mk I c) := by
    intro c hc
    have : c ∈ I.radical := by
      rw [Ideal.radical_eq_sInf]
      refine Ideal.mem_sInf.2 fun J hJ => ?_
      exact hc ⟨J, hJ.2⟩ ((hVI ⟨J, hJ.2⟩).2 hJ.1)
    obtain ⟨n, hn⟩ := this
    exact ⟨n, by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 hn⟩
  rcases hsub with h | h
  · apply h1
    obtain ⟨n, hn⟩ := hrad (1 - b) fun 𝔮 h𝔮 => by
      have hb' : b ∉ 𝔮.asIdeal := h h𝔮
      exact (𝔮.isPrime.mem_or_mem (hprod 𝔮 h𝔮)).resolve_left hb'
    have hid : IsIdempotentElem (1 - Ideal.Quotient.mk I b) := he.one_sub
    have := IsIdempotentElem.eq_zero_of_pow_eq_zero' hid (n := n) (by simpa using hn)
    exact (sub_eq_zero.1 this).symm
  · apply h0
    obtain ⟨n, hn⟩ := hrad b fun 𝔮 h𝔮 => by
      have hb' : 1 - b ∉ 𝔮.asIdeal := h h𝔮
      exact (𝔮.isPrime.mem_or_mem (hprod 𝔮 h𝔮)).resolve_right hb'
    exact IsIdempotentElem.eq_zero_of_pow_eq_zero' he hn

/-- A nontrivial idempotent in `Γ(X, ⊤) / 𝔭 Γ(X, ⊤)` (for a maximal ideal `𝔭` of `A`) makes the
fibre of `f : X ⟶ Spec A` over `𝔭` disconnected, provided `X ⟶ Spec Γ(X, ⊤)` is surjective. -/
theorem not_connectedSpace_fiber_of_idempotent
    (hq : Function.Surjective X.toSpecΓ.base) (𝔭 : Spec A) (hmax : 𝔭.asIdeal.IsMaximal)
    (e : Γ(X, ⊤) ⧸ Ideal.map (fRing f).hom 𝔭.asIdeal) (he : IsIdempotentElem e) (h0 : e ≠ 0)
    (h1 : e ≠ 1) : ¬ ConnectedSpace (f.fiber 𝔭) := by
  intro hconn
  refine not_isPreconnected_fibre_of_idempotent (fRing f).hom 𝔭 hmax e he h0 h1 ?_
  have hpre : _root_.IsPreconnected (Set.preimage f {𝔭}) := by
    have := ((f.fiberHomeo 𝔭).connectedSpace_iff.1 hconn)
    exact isPreconnected_iff_preconnectedSpace.2 this.toPreconnectedSpace
  have himg : X.toSpecΓ.base '' (Set.preimage f {𝔭}) =
      {𝔮 | PrimeSpectrum.comap (fRing f).hom 𝔮 = 𝔭} := by
    ext 𝔮
    constructor
    · rintro ⟨x, hx, rfl⟩
      have := base_eq_comap f x
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx
      exact (this.symm.trans hx)
    · intro h
      obtain ⟨x, rfl⟩ := hq 𝔮
      refine ⟨x, ?_, rfl⟩
      show f.base x = 𝔭
      rw [base_eq_comap f x]
      exact h
  rw [← himg]
  exact hpre.image _ (X.toSpecΓ.base.hom.continuous).continuousOn

theorem fRing_comp_specMap {B : CommRingCat.{u}} (h : X ⟶ Spec A) (α : B ⟶ A) :
    fRing (h ≫ Spec.map α) = α ≫ fRing h := by
  unfold fRing
  rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Category.assoc,
    ← Scheme.ΓSpecIso_inv_naturality]

/-- If `f : X ⟶ Spec A` has dense range, `A` is a domain and `X` is arbitrary, then
`A ⟶ Γ(X, ⊤)` is injective. -/
theorem injective_fRing_of_denseRange [IsDomain A] (hd : DenseRange f.base) :
    Function.Injective (fRing f).hom := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra hne
  have hopen : (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A)).Nonempty := by
    rw [← TopologicalSpace.Opens.ne_bot_iff_nonempty, Ne, PrimeSpectrum.basicOpen_eq_bot_iff]
    exact fun h => hne (h.eq_zero)
  obtain ⟨_, hx, x, rfl⟩ := hd.inter_open_nonempty _ (PrimeSpectrum.basicOpen a).isOpen hopen
  have h1 : x ∈ f ⁻¹ᵁ (Spec A).basicOpen ((Scheme.ΓSpecIso A).inv a) := by
    rw [basicOpen_eq_of_affine]
    exact hx
  rw [Scheme.preimage_basicOpen_top] at h1
  have h2 : f.appTop ((Scheme.ΓSpecIso A).inv a) = 0 := ha
  rw [h2] at h1
  simp at h1

end Topology

/-- The closed point `(P)` of `Spec K[t]`. -/
def closedPt {K : Type u} [Field K] (P : K[X]) (hP : Irreducible P) : Spec (.of K[X]) :=
  ⟨Ideal.span {P}, (Ideal.span_singleton_prime hP.ne_zero).2 hP.prime⟩

section Main

variable {K : Type u} [Field K] {X : Scheme.{u}}

instance isDomain_globalSections [IsIntegral X] : IsDomain Γ(X, ⊤) := inferInstance

/-- **Stein data (abstract part).**  Let `f : X ⟶ Spec K[t]` be proper, with `X` integral, `K` of
characteristic zero and algebraically closed in the global functions of `X`, and `K[t] ↪ Γ(X, ⊤)`.
If some pullback of `f` along a field-valued point is disconnected, there is a primitive `g` etc. -/
theorem exists_stein_data_aux [CharZero K] [IsIntegral X] (f : X ⟶ Spec (.of K[X])) [IsProper f]
    (hinj : Function.Injective (fRing f).hom)
    (hK : ∀ b : Γ(X, ⊤), (∃ p : K[X], p ≠ 0 ∧ p.eval₂ ((fRing f).hom.comp C) b = 0) →
      ∃ c : K, (fRing f).hom (C c) = b)
    (hdisc : ∃ (E : Type u) (_ : Field E) (y : Spec (.of E) ⟶ Spec (.of K[X])),
      ¬ ConnectedSpace (pullback f y : Scheme.{u})) :
    ∃ g : K[X][X], g.IsPrimitive ∧ 2 ≤ g.natDegree ∧
      Irreducible (g.map (algebraMap K[X] (RatFunc K))) ∧ (¬ ∃ g₀ : K[X], g = g₀.map C) ∧
      ∃ F : Finset K[X], ∀ (P : K[X]) (hP : Irreducible P), P.Monic → P ∉ F →
        (∃ a : K[X], P ∣ g.eval a) → ¬ ConnectedSpace (f.fiber (closedPt P hP)) := by
  letI : Algebra K[X] Γ(X, ⊤) := (fRing f).hom.toAlgebra
  haveI : Module.Finite K[X] Γ(X, ⊤) := by
    have h1 : f.appTop.hom.Finite :=
      Stacks.SteinFactorization.finite_app_of_isProper f ⊤ (isAffineOpen_top (Spec (.of K[X])))
    have h2 : (Scheme.ΓSpecIso (.of K[X])).inv.hom.Finite :=
      RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso _).2
    exact RingHom.finite_algebraMap.1 (h1.comp h2)
  have hinj' : Function.Injective (algebraMap K[X] Γ(X, ⊤)) := hinj
  have hns : ¬ Function.Surjective (algebraMap K[X] Γ(X, ⊤)) := by
    intro hsurj
    obtain ⟨E, _, y, hy⟩ := hdisc
    exact hy (connectedSpace_pullback_of_bijective_appTop f ⟨hinj', hsurj⟩ E y)
  obtain ⟨θ, g, hg, hθ, hdeg, hirr, F, hF⟩ := exists_stein_alg hinj' hns
  refine ⟨g, hg.isPrimitive, hdeg, hirr, ?_, F, ?_⟩
  · rintro ⟨g₀, hg₀⟩
    have hg0 : g₀ ≠ 0 := by
      rintro rfl
      simp at hg₀
      subst hg₀
      simp at hg
    have halg : ∃ p : K[X], p ≠ 0 ∧ p.eval₂ ((fRing f).hom.comp C) θ = 0 := by
      refine ⟨g₀, hg0, ?_⟩
      have := hθ
      rw [hg₀, aeval_def, eval₂_map] at this
      exact this
    obtain ⟨c, hc⟩ := hK θ halg
    have h1 : algebraMap K[X] Γ(X, ⊤) (g.eval (C c)) = 0 := by
      have h2 := hθ
      rw [← hc] at h2
      have h3 : algebraMap K[X] Γ(X, ⊤) (C c) = (fRing f).hom (C c) := rfl
      rw [← h3, aeval_algebraMap_apply] at h2
      have h5 : aeval (C c) g = g.eval (C c) := by
        rw [aeval_def, Algebra.algebraMap_self]; rfl
      rw [← h5]; exact h2
    have h4 : g.eval (C c) = 0 := hinj' (h1.trans (map_zero (algebraMap K[X] Γ(X, ⊤))).symm)
    have hroot : (g.map (algebraMap K[X] (RatFunc K))).IsRoot (algebraMap K[X] (RatFunc K) (C c)) := by
      rw [IsRoot.def, Polynomial.eval_map, eval₂_at_apply, h4, map_zero]
    have hdeg1 := degree_eq_one_of_irreducible_of_root hirr hroot
    have : (g.map (algebraMap K[X] (RatFunc K))).natDegree = 1 :=
      natDegree_eq_of_degree_eq_some (n := 1) (by rw [hdeg1]; rfl)
    rw [hg.natDegree_map] at this
    omega
  · intro P hP hPm hPF hroot
    obtain ⟨e, he, h0, h1⟩ := hF P hPm hP hPF hroot
    have hmax : (closedPt P hP).asIdeal.IsMaximal :=
      (Ideal.span_singleton_prime hP.ne_zero).2 hP.prime |>.isMaximal (by
        simpa [Ideal.span_singleton_eq_bot] using hP.ne_zero)
    exact not_connectedSpace_fiber_of_idempotent f (surjective_toSpecΓ_of_integral f) _ hmax e he h0 h1

end Main

end KLOS.Lsim

end
