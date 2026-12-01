module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.TrueMembers.Final
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.TrueMembers.External

set_option maxSynthPendingDepth 3

/-!
# Rational (conic) non-composite pencils: cofinitely many minimal members, pairwise `~` (book 6.5.3)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.TrueMembers

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsProper f]

theorem exists_pos_ord (hX : NPVar X k f) (d : ℕ) (hdX : topologicalKrullDim X = (d + 1 : ℕ))
    (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hL : Scheme.Modules.IsAmple X L) :
    letI := functionFieldAlgebra f
    ∀ {g : X.functionField}, g ≠ 0 → Transcendental k g → ∃ y : CodimOne X, 0 < X.ord g y.1 := by
  letI := functionFieldAlgebra f
  intro g hg0 hg
  by_contra hno
  push Not at hno
  have hsum := sum_ord_mul_degree_eq_zero hX d hdX L g
  have hfin : (Function.support fun y : CodimOne X => X.ord g y.1 * degree k f d L y).Finite :=
    (finite_support_ord hX hg0).subset fun y hy => by
      simp only [Function.mem_support] at hy ⊢
      exact left_ne_zero_of_mul hy
  have hz := eq_zero_of_finsum_nonpos _ hfin
    (fun y => mul_nonpos_of_nonpos_of_nonneg (hno y) (degree_pos hX d hdX L hL y).le) hsum
  apply hg
  refine isAlgebraic_of_no_poles hX g fun y => ?_
  have := hz y
  rcases mul_eq_zero.1 this with h | h
  · exact h.ge
  · exact absurd h (degree_pos hX d hdX L hL y).ne'

/-- Degree of a principal divisor supported at two points. -/
theorem degree_eq_of_div (hX : NPVar X k f) (d : ℕ) (hdX : topologicalKrullDim X = (d + 1 : ℕ))
    (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    {g : X.functionField} (hg : g ≠ 0) (y y₀ : CodimOne X) (m : ℤ)
    (h : ∀ j : CodimOne X, X.ord g j.1 = Div.ofSet {y} j - m * Div.ofSet {y₀} j) :
    degree k f d L y = m * degree k f d L y₀ := by
  have hsum := sum_ord_mul_degree_eq_zero hX d hdX L g
  have h1 : (Function.support fun j : CodimOne X => Div.ofSet {y} j * degree k f d L j).Finite :=
    (Set.finite_singleton y).subset fun j hj => by
      by_contra hc
      simp only [Function.mem_support, Div.ofSet, if_neg hc, zero_mul] at hj
      exact hj rfl
  have h2 : (Function.support fun j : CodimOne X => m * (Div.ofSet {y₀} j * degree k f d L j)).Finite :=
    (Set.finite_singleton y₀).subset fun j hj => by
      by_contra hc
      simp only [Function.mem_support, Div.ofSet, if_neg hc, zero_mul, mul_zero] at hj
      exact hj rfl
  have : (fun j : CodimOne X => X.ord g j.1 * degree k f d L j) =
      fun j => Div.ofSet {y} j * degree k f d L j - m * (Div.ofSet {y₀} j * degree k f d L j) := by
    funext j; rw [h j]; ring
  rw [this, finsum_sub_distrib h1 h2, ← mul_finsum, ← setDeg_eq_finsum, ← setDeg_eq_finsum] at hsum
  simp only [setDeg, finsum_mem_singleton] at hsum
  linarith

theorem ofSet_singleton (y j : CodimOne X) : Div.ofSet {y} j = if j = y then 1 else 0 := by
  simp [Div.ofSet]

theorem setDeg_singleton (w : CodimOne X → ℤ) (y : CodimOne X) : setDeg w {y} = w y := by
  simp [setDeg, finsum_mem_singleton]

/-- `genmin` is `e` once `{deg < e}` is finite and `{deg = e}` is infinite. -/
theorem pencilGenmin_eq_of (w : CodimOne X → ℤ) (𝒟 : Set (Set (CodimOne X))) (e : ℤ)
    (hfin : {D | D ∈ 𝒟 ∧ setDeg w D < e}.Finite) (hinf : {D | D ∈ 𝒟 ∧ setDeg w D = e}.Infinite) :
    pencilGenmin w 𝒟 = ((e : ℝ) : EReal) := by
  unfold pencilGenmin genmin
  apply le_antisymm
  · apply sSup_le
    intro c hc
    by_contra hlt
    push Not at hlt
    apply hinf
    refine ((hc.image Subtype.val)).subset ?_
    rintro D ⟨hD, hDe⟩
    refine ⟨⟨D, hD⟩, ?_, rfl⟩
    show (((setDeg w D : ℤ) : ℝ) : EReal) < c
    rw [hDe]; exact hlt
  · apply le_sSup
    show {i : 𝒟 | ((((setDeg w i : ℤ) : ℝ) : EReal)) < ((e : ℝ) : EReal)}.Finite
    refine (hfin.preimage Subtype.val_injective.injOn).subset ?_
    intro i hi
    refine ⟨i.2, ?_⟩
    have := EReal.coe_lt_coe_iff.1 hi
    exact_mod_cast this

/-- **Book 6.5.3**, from the conic external. -/
theorem exists_cofinite_aux (hX : NPVar X k f) (d : ℕ) (hdX : topologicalKrullDim X = (d + 1 : ℕ))
    (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hL : Scheme.Modules.IsAmple X L) :
    letI := functionFieldAlgebra f
    ∀ F : IntermediateField k X.functionField, Algebra.trdeg k F = 1 → IsNonComposite F →
      IsRationalPencil F →
      ∃ Λ : Set (Set (CodimOne X)), Λ ⊆ gminMembers (degree k f d L) (algTPencil F) ∧
        (gminMembers (degree k f d L) (algTPencil F) \ Λ).Finite ∧
        ∀ D₁ ∈ Λ, ∀ D₂ ∈ Λ, LinEquiv X (Div.ofSet D₁) (Div.ofSet D₂) := by
  letI := functionFieldAlgebra f
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  have hconst := algebraMap_mem_range_stalk (f := f)
  intro F hF hnc hrat
  obtain ⟨𝒮, π, hinf, h0, hmain⟩ := exists_conic_places hX F hF hrat
  have hv : ∀ j : CodimOne X, IsOrd k (fun g : X.functionField => X.ord g j.1) :=
    fun j => isOrd_ord hconst j
  have hring : ∀ j : CodimOne X, ringOf F (fun g : X.functionField => X.ord g j.1) =
      ((pencilRing F j.1 : Subring X.functionField) : Set X.functionField) := by
    intro j; ext g
    simp only [ringOf, Set.mem_setOf_eq, SetLike.mem_coe, mem_pencilRing_iff]
  have hvertR : ∀ j : CodimOne X, IsVertical F j ↔
      ringOf F (fun g : X.functionField => X.ord g j.1) ≠ (F : Set X.functionField) := by
    intro j
    rw [hring]
    unfold IsVertical
    rw [Ne, Ne, ← SetLike.coe_set_eq]
    rfl
  have hsameR : ∀ j j' : CodimOne X, pencilRing F j'.1 = pencilRing F j.1 ↔
      ringOf F (fun g : X.functionField => X.ord g j'.1) =
        ringOf F (fun g : X.functionField => X.ord g j.1) := by
    intro j j'
    rw [hring, hring, SetLike.coe_set_eq]
  have hw := degree_pos hX d hdX L hL
  -- every place of `𝒮` is realized by a vertical prime divisor
  have hreal : ∀ R : 𝒮, ∃ y : CodimOne X,
      ringOf F (fun g : X.functionField => X.ord g y.1) = R.1 := by
    intro R
    obtain ⟨R₀, hR₀⟩ := (hinf.diff (Set.finite_singleton R.1)).nonempty
    have hR₀' : R₀ ∈ 𝒮 := hR₀.1
    obtain ⟨g, hgF, hg0, hgt, hgv⟩ := (hmain R₀ hR₀').1 R.1 R.2
      (fun h => hR₀.2 (by simp [h]))
    obtain ⟨y, hy⟩ := exists_pos_ord hX d hdX L hL hg0 hgt
    obtain ⟨h1, h2, h3⟩ := hgv (fun g : X.functionField => X.ord g y.1) (hv y)
    by_contra hnot
    by_cases hR0 : ringOf F (fun g : X.functionField => X.ord g y.1) = R₀
    · have := h2 hR0
      have hmem : π R₀ ∈ ringOf F (fun g : X.functionField => X.ord g y.1) := by
        rw [hR0]; exact (h0 R₀ hR₀').2.1
      have hne0 := (h0 R₀ hR₀').2.2.1
      have : 0 ≤ X.ord (π R₀) y.1 := hmem.2.resolve_left hne0
      omega
    · have := h3 (fun h => hnot ⟨y, h⟩) hR0
      omega
  choose Y hY using hreal
  have hYinj : Function.Injective Y := fun R R' h => by
    apply Subtype.ext
    rw [← hY R, ← hY R', h]
  obtain ⟨Bad, hBadDef⟩ : ∃ Bad : Set (CodimOne X), Bad = {y | IsVertical F y ∧
      (¬ (comps F y).Subsingleton ∨ ¬ IsGenReduced F y)} := ⟨_, rfl⟩
  have hbadfin : Bad.Finite := hBadDef ▸ finite_bad hX hF hnc
  haveI : Infinite 𝒮 := hinf.to_subtype
  have hG : {R : 𝒮 | Y R ∉ Bad}.Infinite := (hbadfin.preimage hYinj.injOn).infinite_compl
  have hgood : ∀ y : CodimOne X, IsVertical F y → y ∉ Bad →
      (comps F y = {y} ∧ IsGenReduced F y) := by
    intro y hy hyB
    have h1 : (comps F y).Subsingleton := by
      by_contra h; exact hyB (hBadDef ▸ ⟨hy, Or.inl h⟩)
    have h2 : IsGenReduced F y := by
      by_contra h; exact hyB (hBadDef ▸ ⟨hy, Or.inr h⟩)
    exact ⟨comps_eq_singleton hy h1, h2⟩
  have hvertY : ∀ R : 𝒮, IsVertical F (Y R) := fun R =>
    (hvertR _).2 (by rw [hY R]; exact (h0 R.1 R.2).1)
  have hK2 : ∀ R : 𝒮, Y R ∉ Bad → ∀ j : CodimOne X,
      ringOf F (fun g : X.functionField => X.ord g j.1) = R.1 → j = Y R := by
    intro R hR j hj
    have hgd := hgood (Y R) (hvertY R) hR
    have : j ∈ comps F (Y R) :=
      ⟨(hvertR j).2 (by rw [hj]; exact (h0 R.1 R.2).1), (hsameR (Y R) j).2 (by rw [hj, hY R])⟩
    rw [hgd.1] at this; exact this
  have hK3 : ∀ R : 𝒮, Y R ∉ Bad → X.ord (π R.1) (Y R).1 = 1 := by
    intro R hR
    obtain ⟨π', hπ'F, hπ'0, hπ'1⟩ := (hgood (Y R) (hvertY R) hR).2
    obtain ⟨n, hn⟩ := (h0 R.1 R.2).2.2.2 π' hπ'F hπ'0
    have h1 := hn (fun g : X.functionField => X.ord g (Y R).1) (hv _) (hY R)
    have hmem : π R.1 ∈ ringOf F (fun g : X.functionField => X.ord g (Y R).1) := by
      rw [hY R]; exact (h0 R.1 R.2).2.1
    have hnn : 0 ≤ X.ord (π R.1) (Y R).1 := hmem.2.resolve_left (h0 R.1 R.2).2.2.1
    exact Int.eq_one_of_mul_eq_one_right hnn (by rw [mul_comm, ← h1, hπ'1])
  obtain ⟨R₀, hR₀⟩ := hG.nonempty
  have hR₀' : R₀.1 ∈ 𝒮 := R₀.2
  set y₀ := Y R₀ with hy₀
  set e₀ := degree k f d L y₀ with he₀
  have he₀pos : 0 < e₀ := hw y₀
  have hne_Y : ∀ R : 𝒮, R ≠ R₀ → Y R ≠ y₀ := fun R hR h => hR (hYinj h)
  have hK4 : ∀ R : 𝒮, Y R ∉ Bad → R ≠ R₀ → degree k f d L (Y R) = e₀ := by
    intro R hR hne
    obtain ⟨g, hgF, hg0, -, hgv⟩ := (hmain R₀.1 hR₀').1 R.1 R.2 (fun h => hne (Subtype.ext h))
    have := degree_eq_of_div hX d hdX L hg0 (Y R) y₀ 1 (fun j => by
      obtain ⟨a1, a2, a3⟩ := hgv (fun g : X.functionField => X.ord g j.1) (hv j)
      by_cases hjR : j = Y R
      · have hr : ringOf F (fun g : X.functionField => X.ord g j.1) = R.1 := by
          rw [hjR]; exact hY R
        have e1 := a1 hr
        have h3 : X.ord (π R.1) j.1 = 1 := by rw [hjR]; exact hK3 R hR
        rw [e1, h3, ofSet_singleton, ofSet_singleton, if_pos hjR, if_neg (hjR ▸ hne_Y R hne)]
        ring
      · by_cases hj0 : j = y₀
        · have hr : ringOf F (fun g : X.functionField => X.ord g j.1) = R₀.1 := by
            rw [hj0]; exact hY R₀
          have e2 := a2 hr
          have h3 : X.ord (π R₀.1) j.1 = 1 := by rw [hj0]; exact hK3 R₀ hR₀
          rw [e2, h3, ofSet_singleton, ofSet_singleton, if_pos hj0, if_neg hjR]
          ring
        · have h1 : ringOf F (fun g : X.functionField => X.ord g j.1) ≠ R.1 := fun h =>
            hjR (hK2 R hR j h)
          have h2 : ringOf F (fun g : X.functionField => X.ord g j.1) ≠ R₀.1 := fun h =>
            hj0 (hK2 R₀ hR₀ j h)
          have e3 := a3 h1 h2
          rw [e3, ofSet_singleton, ofSet_singleton, if_neg hjR, if_neg hj0]
          ring)
    rw [this, one_mul]
  have hK5 : ∀ y : CodimOne X, IsVertical F y → y ∉ Bad →
      ∃ (m : ℤ) (g : X.functionField), 1 ≤ m ∧ g ≠ 0 ∧
        ∀ j : CodimOne X, X.ord g j.1 = Div.ofSet {y} j - m * Div.ofSet {y₀} j := by
    intro y hy hyB
    obtain ⟨hc, hgr⟩ := hgood y hy hyB
    by_cases hring0 : ringOf F (fun g : X.functionField => X.ord g y.1) = R₀.1
    · have hyy : y = y₀ := hK2 R₀ hR₀ y hring0
      refine ⟨1, 1, le_rfl, one_ne_zero, fun j => ?_⟩
      rw [ord_one, hyy]; ring
    · obtain ⟨π', hπ'F, hπ'0, hπ'1⟩ := hgr
      obtain ⟨m, hm1, g, hgF, hg0, hgv⟩ := (hmain R₀.1 hR₀').2 π' hπ'F hπ'0
        (fun g : X.functionField => X.ord g y.1) (hv y) hπ'1 ((hvertR y).1 hy) hring0
      have hyy0 : y ≠ y₀ := fun h => hring0 (by rw [h, hY R₀])
      refine ⟨m, g, by exact_mod_cast hm1, hg0, fun j => ?_⟩
      obtain ⟨a1, a2, a3⟩ := hgv (fun g : X.functionField => X.ord g j.1) (hv j)
      by_cases hjy : j = y
      · subst hjy
        have e1 := a1 rfl
        rw [e1, hπ'1, ofSet_singleton, ofSet_singleton, if_pos rfl, if_neg hyy0]
        ring
      · by_cases hj0 : j = y₀
        · have hr : ringOf F (fun g : X.functionField => X.ord g j.1) = R₀.1 := by
            rw [hj0]; exact hY R₀
          have e2 := a2 hr
          have h3 : X.ord (π R₀.1) j.1 = 1 := by rw [hj0]; exact hK3 R₀ hR₀
          rw [e2, h3, ofSet_singleton, ofSet_singleton, if_pos hj0, if_neg hjy]
          ring
        · have h1 : ringOf F (fun g : X.functionField => X.ord g j.1) ≠
              ringOf F (fun g : X.functionField => X.ord g y.1) := fun h => by
            apply hjy
            have : j ∈ comps F y := ⟨(hvertR j).2 (by rw [h]; exact (hvertR y).1 hy),
              (hsameR y j).2 h⟩
            rw [hc] at this; exact this
          have h2 : ringOf F (fun g : X.functionField => X.ord g j.1) ≠ R₀.1 := fun h =>
            hj0 (hK2 R₀ hR₀ j h)
          have e3 := a3 h1 h2
          rw [e3, ofSet_singleton, ofSet_singleton, if_neg hjy, if_neg hj0]
          ring
  have hmemberSingle : ∀ y : CodimOne X, IsVertical F y → y ∉ Bad → memberOf F y = {y} :=
    fun y hy hyB => memberOf_eq_singleton hy
      (by rw [(hgood y hy hyB).1]; exact Set.subsingleton_singleton)
  have hlt : {D | D ∈ algTPencil F ∧ setDeg (degree k f d L) D < e₀}.Finite := by
    refine (hbadfin.image (memberOf F)).subset ?_
    rintro D ⟨hD, hlt⟩
    obtain ⟨y, hy, rfl⟩ := (mem_algTPencil_iff _ _).1 hD
    by_contra hno
    have hyB : y ∉ Bad := fun h => hno ⟨y, h, rfl⟩
    rw [hmemberSingle y hy hyB, setDeg_singleton] at hlt
    obtain ⟨m, g, hm1, hg0, hg⟩ := hK5 y hy hyB
    have := degree_eq_of_div hX d hdX L hg0 y y₀ m hg
    nlinarith
  have heq : {D | D ∈ algTPencil F ∧ setDeg (degree k f d L) D = e₀}.Infinite := by
    refine Set.Infinite.mono ?_ (hG.image (f := fun R : 𝒮 => ({Y R} : Set (CodimOne X))) ?_)
    · rintro _ ⟨R, hR, rfl⟩
      have hR' : Y R ∉ Bad := hR
      refine ⟨?_, ?_⟩
      · rw [mem_algTPencil_iff]
        exact ⟨Y R, hvertY R, (hmemberSingle _ (hvertY R) hR').symm⟩
      · rw [setDeg_singleton]
        by_cases hRR : R = R₀
        · rw [hRR]
        · exact hK4 R hR' hRR
    · intro R _ R' _ h
      exact hYinj (Set.singleton_eq_singleton_iff.1 h)
  have hgm := pencilGenmin_eq_of (degree k f d L) (algTPencil F) e₀ hlt heq
  have hdeg_of_gmin : ∀ D, IsGenMinMember (degree k f d L) (algTPencil F) D →
      setDeg (degree k f d L) D = e₀ := by
    intro D hD
    have := hD.2
    rw [hgm] at this
    have := EReal.coe_eq_coe_iff.1 this
    exact_mod_cast this
  have key : ∀ D ∈ {D | D ∈ algTPencil F ∧ D ∉ memberOf F '' Bad ∧
      setDeg (degree k f d L) D = e₀}, LinEquiv X (Div.ofSet D) (Div.ofSet {y₀}) := by
    rintro D ⟨hD, hnot, hdeg⟩
    obtain ⟨y, hy, rfl⟩ := (mem_algTPencil_iff _ _).1 hD
    have hyB : y ∉ Bad := fun h => hnot ⟨y, h, rfl⟩
    rw [hmemberSingle y hy hyB, setDeg_singleton] at hdeg
    rw [hmemberSingle y hy hyB]
    obtain ⟨m, g, hm1, hg0, hg⟩ := hK5 y hy hyB
    have h1 := degree_eq_of_div hX d hdX L hg0 y y₀ m hg
    have hm : m = 1 := by nlinarith
    subst hm
    exact ⟨g, hg0, fun j => by rw [hg j]; simp⟩
  refine ⟨{D | D ∈ algTPencil F ∧ D ∉ memberOf F '' Bad ∧
      setDeg (degree k f d L) D = e₀}, ?_, ?_, ?_⟩
  · rintro D ⟨hD, -, hdeg⟩
    refine ⟨hD, ?_⟩
    rw [hgm, hdeg]
  · refine (hbadfin.image (memberOf F)).subset ?_
    rintro D ⟨hD, hnot⟩
    by_contra hx
    exact hnot ⟨hD.1, hx, hdeg_of_gmin D hD⟩
  · intro D₁ h₁ D₂ h₂
    exact (key D₁ h₁).trans (key D₂ h₂).symm

end KLOS.TrueMembers

end
