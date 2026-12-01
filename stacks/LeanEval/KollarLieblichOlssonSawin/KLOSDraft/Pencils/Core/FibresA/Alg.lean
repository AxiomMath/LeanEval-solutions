module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.FibresA.Geometry

set_option maxSynthPendingDepth 3

/-!
# The predicate `Alg F x` ("`F ∩ 𝒪_{X,x}` is algebraic over `k`") and the base locus
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Polynomial

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

/-- All elements of `F ∩ 𝒪_{X,x}` are algebraic over `k`. -/
def Alg (f : X ⟶ Spec (.of k)) (F : PencilField f) (x : X) : Prop :=
  ∀ r ∈ pRing f F x, (letI := functionFieldAlgebra f; IsAlgebraic k r)

/-- The valuation property of `F ∩ 𝒪_{X,x}` once it contains a transcendental element. -/
theorem val_of_transcendental (hX : NPVar X k f) (F : PencilField f) (hF : F.IsPencil f)
    {x : X} {r : X.functionField} (hr : r ∈ pRing f F x)
    (hrt : letI := functionFieldAlgebra f; Transcendental k r) :
    ∀ z ∈ F, z ∈ Pencils.Ox X x ∨ z⁻¹ ∈ Pencils.Ox X x := by
  haveI := isNormal_of_isNormalScheme hX.normal
  letI := functionFieldAlgebra f
  haveI : CharZero k := hX.charZero
  let Rx : Subring F := (Pencils.Ox X x).comap (algebraMap F X.functionField)
  have hxF : ∀ z : F, z ∈ Rx ↔ (z : X.functionField) ∈ Pencils.Ox X x := fun z => Iff.rfl
  have hk : ∀ c : k, algebraMap k F c ∈ Rx := fun c =>
    (hxF _).2 (Pencils.functionFieldAlgebra_mem_Ox f x c)
  have hint : ∀ z : F, IsIntegral Rx z → z ∈ Rx := fun z hz =>
    Pencils.isIntegrallyClosed_comap (algebraMap F X.functionField) (Pencils.Ox X x)
      (Pencils.Ox_integral x) z hz
  have hrR : (⟨r, hr.1⟩ : F) ∈ Rx := (hxF _).2 hr.2
  have hrt' : Transcendental k (⟨r, hr.1⟩ : F) := fun h =>
    hrt ((isAlgebraic_algebraMap_iff (R := k) (S := F) (A := X.functionField) (a := ⟨r, hr.1⟩)
      Subtype.val_injective).2 h)
  rcases Pencils.top_or_valuationRing hF Rx hk hint ⟨_, hrR, hrt'⟩ with h | h
  · intro z hz
    left
    have : (⟨z, hz⟩ : F) ∈ Rx := by rw [h]; trivial
    exact (hxF _).1 this
  · intro z hz
    rcases h ⟨z, hz⟩ with h1 | h1
    · exact Or.inl ((hxF _).1 h1)
    · exact Or.inr ((hxF _).1 h1)

theorem exists_transcendental_mem (F : PencilField f) (hF : F.IsPencil f) :
    ∃ t ∈ F, (letI := functionFieldAlgebra f; Transcendental k t) := by
  letI := functionFieldAlgebra f
  have hne : Algebra.trdeg k F ≠ 0 := by
    have : Algebra.trdeg k F = 1 := hF
    rw [this]; exact one_ne_zero
  obtain ⟨t, ht⟩ : ∃ t : F, ¬ IsAlgebraic k t := by
    by_contra h
    push Not at h
    exact hne (trdeg_eq_zero_iff.2 ⟨h⟩)
  refine ⟨t, t.2, fun h => ht ?_⟩
  exact (isAlgebraic_algebraMap_iff (R := k) (S := F) (A := X.functionField) (a := t)
    Subtype.val_injective).1 h

theorem notAlg_iff (hX : NPVar X k f) (F : PencilField f) (hF : F.IsPencil f) (x : X) :
    ¬ Alg f F x ↔ (∀ z ∈ F, z ∈ Pencils.Ox X x) ∨
      (∃ z ∈ F, z ∉ Pencils.Ox X x ∧ z⁻¹ ∈ Pencils.Ox X x) := by
  haveI := isNormal_of_isNormalScheme hX.normal
  letI := functionFieldAlgebra f
  constructor
  · intro h
    unfold Alg at h
    push Not at h
    obtain ⟨r, hr, hrt⟩ := h
    have hv := val_of_transcendental hX F hF hr hrt
    by_cases hall : ∀ z ∈ F, z ∈ Pencils.Ox X x
    · exact Or.inl hall
    · push Not at hall
      obtain ⟨z, hz, hzO⟩ := hall
      exact Or.inr ⟨z, hz, hzO, (hv z hz).resolve_left hzO⟩
  · rintro (h | ⟨z, hz, hzO, hzi⟩) hA
    · obtain ⟨t, htF, htt⟩ := exists_transcendental_mem F hF
      exact htt (hA t ⟨htF, h t htF⟩)
    · have hzinv : z⁻¹ ∈ pRing f F x := ⟨F.inv_mem hz, hzi⟩
      have := hA _ hzinv
      exact hzO (algebraic_mem_Ox hX x (IsAlgebraic.inv_iff.1 this))

/-- Elements algebraic over a subfield contained in `𝒪_{X,x}` lie in `𝒪_{X,x}`. -/
theorem mem_Ox_of_algebraic_over (hX : NPVar X k f) (F : PencilField f) {x : X}
    (hFO : ∀ a ∈ F, a ∈ Pencils.Ox X x) {z : X.functionField}
    (hz : (letI := functionFieldAlgebra f; IsAlgebraic F z)) : z ∈ Pencils.Ox X x := by
  haveI := isNormal_of_isNormalScheme hX.normal
  letI := functionFieldAlgebra f
  obtain ⟨p, hpm, hp⟩ := hz.isIntegral
  let ψ : F →+* Pencils.Ox X x := (algebraMap F X.functionField).codRestrict _ (fun a => hFO a a.2)
  apply Pencils.Ox_integral x
  refine ⟨p.map ψ, hpm.map ψ, ?_⟩
  rw [eval₂_map]
  exact hp

/-- `Alg` is insensitive to passing to an algebraic extension inside `K(X)`. -/
theorem Alg_iff_of_algebraic (hX : NPVar X k f) (F F' : PencilField f) (hF : F.IsPencil f)
    (hF' : F'.IsPencil f) (hle : F ≤ F')
    (halg : ∀ z ∈ F', (letI := functionFieldAlgebra f; IsAlgebraic F z)) (x : X) :
    Alg f F x ↔ Alg f F' x := by
  haveI := isNormal_of_isNormalScheme hX.normal
  letI := functionFieldAlgebra f
  rw [← not_iff_not, notAlg_iff hX F hF, notAlg_iff hX F' hF']
  constructor
  · rintro (h | ⟨z, hz, h1, h2⟩)
    · exact Or.inl fun z hz => mem_Ox_of_algebraic_over hX F h (halg z hz)
    · exact Or.inr ⟨z, hle hz, h1, h2⟩
  · rintro (h | ⟨z, hz, h1, h2⟩)
    · exact Or.inl fun z hz => h z (hle hz)
    · -- `z⁻¹` is a transcendental element of `F' ∩ 𝒪_{X,x}`
      by_cases hFO : ∀ z ∈ F, z ∈ Pencils.Ox X x
      · exact Or.inl hFO
      · push Not at hFO
        obtain ⟨z0, hz0, hz0O⟩ := hFO
        right
        refine ⟨z0, hz0, hz0O, ?_⟩
        have hzinv : z⁻¹ ∈ pRing f F' x := ⟨F'.inv_mem hz, h2⟩
        have hzt : Transcendental k z⁻¹ := fun hal =>
          h1 (algebraic_mem_Ox hX x (IsAlgebraic.inv_iff.1 hal))
        exact (val_of_transcendental hX F' hF' hzinv hzt z0 (hle hz0)).resolve_left hz0O

/-- `F ∩ 𝒪_{X,y}` is not algebraic for a vertical `y`. -/
theorem not_Alg_of_vertical (hX : NPVar X k f) (F : PencilField f) (hF : F.IsPencil f)
    {y : CodimOne X} (hy : pVertical f F y) : ¬ Alg f F y.1 := by
  haveI := isNormal_of_isNormalScheme hX.normal
  haveI := hX.isLocallyNoetherian
  letI := functionFieldAlgebra f
  rw [notAlg_iff hX F hF]
  right
  obtain ⟨z, hz, hzO⟩ : ∃ z ∈ F, z ∉ Pencils.Ox X y.1 := by
    by_contra hall
    push Not at hall
    exact hy (le_antisymm inf_le_left fun a ha => ⟨ha, hall a ha⟩)
  exact ⟨z, hz, hzO, (Ox_mem_or_inv_mem y z).resolve_left hzO⟩

/-- The base locus is exactly the locus where `F ∩ 𝒪_{X,x}` is algebraic over `k`. -/
theorem mem_pBase_iff (hX : NPVar X k f) (F : PencilField f) (hF : F.IsPencil f) (x : X) :
    x ∈ pBase f F ↔ Alg f F x := by
  constructor
  · intro hx
    obtain ⟨y1, y2, hv1, hv2, hne⟩ := exists_two_places hX F hF
    have h1 : pRing f F x ≤ pRing f F y1.1 := Set.mem_iInter₂.1 hx y1 hv1
    have h2 : pRing f F x ≤ pRing f F y2.1 := Set.mem_iInter₂.1 hx y2 hv2
    rcases pRing_eq_or_algebraic hX F hF hv1 h1 with h | h
    · exfalso
      apply hne
      exact pRing_eq_of_le_aux hX F hv2 (h.symm.le.trans h2)
    · exact h
  · intro h
    exact Set.mem_iInter₂.2 fun y _ => mem_pFibre_of_algebraic hX F h y

end KLOS

end
