module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadFormAlg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadFormLocal
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadFormRatio

set_option maxSynthPendingDepth 3

/-!
# `pencilFormZero` of a homogenisation: pointwise description and closedness
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules
  Stacks.Divisors Polynomial

open scoped Stacks.ModuleStalk

universe u

namespace KLOS.Lsim

variable {S : Scheme.{u}} {K : Type u} [Field K] {gS : S ⟶ Spec (.of K)}
  {L : S.Modules} [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]
  {s₀ s₁ : Γ(L, ⊤)} {P : K[X]} {g : MvPolynomial (Fin 2) K}


section aux

variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- Evaluating a polynomial at an element of the maximal ideal is the constant coefficient mod `𝔪`. -/
theorem eval₂_mem_max_iff (φ : K →+* R) (p : K[X]) {s : R} (hs : s ∈ IsLocalRing.maximalIdeal R) :
    p.eval₂ φ s ∈ IsLocalRing.maximalIdeal R ↔ φ (p.coeff 0) ∈ IsLocalRing.maximalIdeal R := by
  rw [← IsLocalRing.residue_eq_zero_iff, ← IsLocalRing.residue_eq_zero_iff]
  have h := Polynomial.hom_eval₂ p φ (IsLocalRing.residue R) s
  rw [(IsLocalRing.residue_eq_zero_iff _).mpr hs] at h
  rw [h, Polynomial.eval₂_at_zero]
  simp

end aux

/-- Base points lie in `pencilFormZero g` (`g(0,0) = 0`). -/
theorem mem_pencilFormZero_of_mem_base (hg : IsHomogenization g P) {x : S}
    (h0 : x ∈ zeroSetOf L s₀) (h1 : x ∈ zeroSetOf L s₁) : x ∈ pencilFormZero L s₀ s₁ gS g := by
  obtain ⟨e, a, b, he, ha, hb⟩ := exists_stalkBasis_data s₀ s₁ x
  rw [mem_pencilFormZero_iff s₀ s₁ x e he a b ha hb g _ hg.homog]
  rw [mem_zeroSetOf_iff_of_basis s₀ x e he a ha] at h0
  rw [mem_zeroSetOf_iff_of_basis s₁ x e he b hb] at h1
  exact hg.mem_ideal _ _ _ _ h0 (Ideal.neg_mem_iff _ |>.mpr h1)

/-- A point where `s₁` vanishes and `s₀` does not is not in `pencilFormZero g` (`g(a,-b) ≡ lc(P) a^d`
is a unit when `a` is a unit and `b ∈ 𝔪`). -/
theorem notMem_pencilFormZero_of_mem_one_notMem_zero (hP0 : P ≠ 0) (hg : IsHomogenization g P)
    {x : S} (h1 : x ∈ zeroSetOf L s₁) (h0 : x ∉ zeroSetOf L s₀) :
    x ∉ pencilFormZero L s₀ s₁ gS g := by
  obtain ⟨e, a, b, he, ha, hb⟩ := exists_stalkBasis_data s₀ s₁ x
  rw [mem_pencilFormZero_iff s₀ s₁ x e he a b ha hb g _ hg.homog]
  rw [mem_zeroSetOf_iff_of_basis s₀ x e he a ha] at h0
  rw [mem_zeroSetOf_iff_of_basis s₁ x e he b hb] at h1
  have hau : IsUnit a := IsLocalRing.notMem_maximalIdeal.mp h0
  obtain ⟨u, rfl⟩ := hau
  have hs : (-b * ↑u⁻¹) * (u : S.presheaf.stalk x) = -b := by simp
  rw [hg.eval_right (stalkAlg gS x) _ _ _ hs]
  have hsm : (-b * ↑u⁻¹ : S.presheaf.stalk x) ∈ IsLocalRing.maximalIdeal _ :=
    Ideal.mul_mem_right _ _ ((Ideal.neg_mem_iff _).mpr h1)
  intro hmem
  have hpow : IsUnit ((u : S.presheaf.stalk x) ^ P.natDegree) := u.isUnit.pow _
  rw [Ideal.unit_mul_mem_iff_mem _ hpow, eval₂_mem_max_iff _ _ hsm, Polynomial.coeff_zero_reverse]
    at hmem
  exact (IsLocalRing.notMem_maximalIdeal.mpr
    ((isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP0)).map _)) hmem

/-- Over `s₁ ≠ 0`: with `s₀ = a e`, `s₁ = b e` and `t (-b) = a`, `x ∈ pencilFormZero g` iff `P(t) ∈ 𝔪_x`
(where `t = -a/b` is the value of the parameter). -/
theorem mem_pencilFormZero_iff_eval_mem (hg : IsHomogenization g P) {x : S}
    (hx : x ∉ zeroSetOf L s₁) (e : L.presheaf.stalk x) (he : IsStalkBasis L x e)
    (a b : S.presheaf.stalk x) (ha : (L.presheaf.Γgerm x).hom s₀ = a • e)
    (hb : (L.presheaf.Γgerm x).hom s₁ = b • e) (t : S.presheaf.stalk x) (ht : t * (-b) = a) :
    x ∈ pencilFormZero L s₀ s₁ gS g ↔
      P.eval₂ (stalkAlg gS x) t ∈ IsLocalRing.maximalIdeal (S.presheaf.stalk x) := by
  rw [mem_pencilFormZero_iff s₀ s₁ x e he a b ha hb g _ hg.homog]
  rw [mem_zeroSetOf_iff_of_basis s₁ x e he b hb] at hx
  have hbu : IsUnit (-b) := (IsLocalRing.notMem_maximalIdeal.mp (by simpa using hx))
  rw [hg.eval_left (stalkAlg gS x) _ _ _ ht]
  exact Ideal.unit_mul_mem_iff_mem _ (hbu.pow _)

/-- The ring map `K → Γ(S, U)`. -/
def resAlg (gS : S ⟶ Spec (.of K)) (U : S.Opens) : K →+* Γ(S, U) :=
  (S.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom.comp (algebraMapΓ gS)

theorem germ_eval₂_resAlg (U : S.Opens) (x : S) (hx : x ∈ U) (f : Γ(S, U)) (p : K[X]) :
    (S.presheaf.germ U x hx).hom (p.eval₂ (resAlg gS U) f) =
      p.eval₂ (stalkAlg gS x) ((S.presheaf.germ U x hx).hom f) := by
  have hcomp : (S.presheaf.germ U x hx).hom.comp (resAlg gS U) = stalkAlg gS x := by
    refine RingHom.ext fun r => ?_
    simp only [RingHom.comp_apply, resAlg, stalkAlg]
    have := S.presheaf.germ_res (homOfLE (le_top : U ≤ ⊤)) x hx
    exact (congrArg (fun h => h.hom (algebraMapΓ gS r)) this)
  rw [Polynomial.hom_eval₂, hcomp]

/-- **`pencilFormZero` of a homogenisation is closed**: on `s₁ ≠ 0` it is the zero set of the
function `P(-s₀/s₁)`, on `s₀ ≠ 0` that of `P^{rev}(-s₁/s₀)`, and it contains the base points. -/
theorem isClosed_pencilFormZero (hP0 : P ≠ 0) (hg : IsHomogenization g P) :
    IsClosed (pencilFormZero L s₀ s₁ gS g) := by
  classical
  obtain ⟨c₁, hc₁⟩ := exists_ratio_fn (L := L) s₀ s₁
  obtain ⟨c₀, hc₀⟩ := exists_ratio_fn (L := L) s₁ s₀
  have memU : ∀ (s : Γ(L, ⊤)) (x : S),
      x ∈ Stacks.NonvanishingOpen.nonvanishingOpen S L s ↔ x ∉ zeroSetOf L s := fun s x => by
    rw [Stacks.NonvanishingOpen.mem_nonvanishingOpen]
    simp [zeroSetOf]
  have key1 : ∀ (x : S) (hx : x ∈ (Stacks.NonvanishingOpen.nonvanishingOpen S L s₁)), x ∈ pencilFormZero L s₀ s₁ gS g ↔
      ¬ IsUnit ((S.presheaf.germ (Stacks.NonvanishingOpen.nonvanishingOpen S L s₁) x hx).hom (P.eval₂ (resAlg gS (Stacks.NonvanishingOpen.nonvanishingOpen S L s₁)) (-c₁))) := by
    intro x hx
    obtain ⟨e, a, b, he, ha, hb⟩ := exists_stalkBasis_data s₀ s₁ x
    have hx' : x ∉ zeroSetOf L s₁ := (memU s₁ x).mp hx
    rw [mem_pencilFormZero_iff_eval_mem hg hx' e he a b ha hb (-(S.presheaf.germ (Stacks.NonvanishingOpen.nonvanishingOpen S L s₁) x hx).hom c₁)
      (by rw [neg_mul_neg]; exact hc₁ x hx e he a b ha hb),
      germ_eval₂_resAlg, map_neg, ← IsLocalRing.notMem_maximalIdeal, not_not]
  have key0 : ∀ (x : S) (hx : x ∈ (Stacks.NonvanishingOpen.nonvanishingOpen S L s₀)), x ∈ pencilFormZero L s₀ s₁ gS g ↔
      ¬ IsUnit ((S.presheaf.germ (Stacks.NonvanishingOpen.nonvanishingOpen S L s₀) x hx).hom (P.reverse.eval₂ (resAlg gS (Stacks.NonvanishingOpen.nonvanishingOpen S L s₀)) (-c₀))) := by
    intro x hx
    obtain ⟨e, a, b, he, ha, hb⟩ := exists_stalkBasis_data s₀ s₁ x
    have hx' : x ∉ zeroSetOf L s₀ := (memU s₀ x).mp hx
    rw [mem_pencilFormZero_iff s₀ s₁ x e he a b ha hb g _ hg.homog,
      hg.eval_right (stalkAlg gS x) a (-b) (-(S.presheaf.germ (Stacks.NonvanishingOpen.nonvanishingOpen S L s₀) x hx).hom c₀)
        (by rw [neg_mul, hc₀ x hx e he b a hb ha]),
      germ_eval₂_resAlg, map_neg, ← IsLocalRing.notMem_maximalIdeal, not_not]
    rw [mem_zeroSetOf_iff_of_basis s₀ x e he a ha] at hx'
    exact Ideal.unit_mul_mem_iff_mem _ ((IsLocalRing.notMem_maximalIdeal.mp hx').pow _)
  rw [← isOpen_compl_iff]
  have : (pencilFormZero L s₀ s₁ gS g)ᶜ =
      (S.basicOpen (P.eval₂ (resAlg gS (Stacks.NonvanishingOpen.nonvanishingOpen S L s₁)) (-c₁)) : Set S) ∪
        (S.basicOpen (P.reverse.eval₂ (resAlg gS (Stacks.NonvanishingOpen.nonvanishingOpen S L s₀)) (-c₀)) : Set S) := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_union, SetLike.mem_coe]
    constructor
    · intro hxT
      by_cases h1 : x ∈ zeroSetOf L s₁
      · by_cases h0 : x ∈ zeroSetOf L s₀
        · exact absurd (mem_pencilFormZero_of_mem_base hg h0 h1) hxT
        · right
          have hxU : x ∈ (Stacks.NonvanishingOpen.nonvanishingOpen S L s₀) := (memU s₀ x).mpr h0
          rw [S.mem_basicOpen _ x hxU]
          by_contra hu
          exact hxT ((key0 x hxU).mpr hu)
      · left
        have hxU : x ∈ (Stacks.NonvanishingOpen.nonvanishingOpen S L s₁) := (memU s₁ x).mpr h1
        rw [S.mem_basicOpen _ x hxU]
        by_contra hu
        exact hxT ((key1 x hxU).mpr hu)
    · rintro (h | h) hxT
      · have hxU : x ∈ (Stacks.NonvanishingOpen.nonvanishingOpen S L s₁) := S.basicOpen_le _ h
        exact ((key1 x hxU).mp hxT) ((S.mem_basicOpen _ x hxU).mp h)
      · have hxU : x ∈ (Stacks.NonvanishingOpen.nonvanishingOpen S L s₀) := S.basicOpen_le _ h
        exact ((key0 x hxU).mp hxT) ((S.mem_basicOpen _ x hxU).mp h)
  rw [this]
  exact (S.basicOpen _).isOpen.union (S.basicOpen _).isOpen

end KLOS.Lsim

end
