module

public import LeanEval.NikolovSegal.Inputs.Quasisimple.Width.Om.Setup
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import CFSG.ClassicalGroups.Orthogonal.Hyperbolic

/-!
# The existence lemma for the Bruhat decomposition (node `wOm-el`)

Abstract statement about a nondegenerate quadratic space: two totally isotropic subspaces `X₁, X₂`
of dimension `r` in a space of dimension `≥ 2r+1` have a common opposite totally isotropic `Z` of
dimension
`r` (`Z ∩ X₁^⊥ = 0 = Z ∩ X₂^⊥`).  Proof by induction on `r`: pick `a ∈ X₁`, an isotropic
`z = z₀ + w - Q(w) a` with polar `(z,a) = 1` and `z ∉ X₂^⊥` (exists since `⟨a,z₀⟩^⊥ ≠ 0` is
nondegenerate), pass to `V' = ⟨a,z⟩^⊥`, `X₁' = X₁ ∩ z^⊥`, `X₂' = proj (X₂ ∩ z^⊥)`.
-/

public section

namespace NikolovSegal.Quasisimple.Width.Om

open QuadraticMap Module CFSG.ClassicalGroups.Orthogonal

theorem om_el_finrank_inf_ker {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (U : Submodule K V) (g : V →ₗ[K] K) :
    finrank K U ≤ finrank K ↥(U ⊓ LinearMap.ker g) + 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker (g.domRestrict U)
  have h1 : finrank K (LinearMap.range (g.domRestrict U)) ≤ 1 := by
    simpa using Submodule.finrank_le (LinearMap.range (g.domRestrict U))
  have h2 : (U ⊓ LinearMap.ker g) = (LinearMap.ker (g.domRestrict U)).map U.subtype := by
    ext x
    simp only [Submodule.mem_inf, LinearMap.mem_ker, Submodule.mem_map, LinearMap.domRestrict_apply,
      Submodule.subtype_apply]
    constructor
    · rintro ⟨hx, hg⟩; exact ⟨⟨x, hx⟩, hg, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩
  rw [h2, Submodule.finrank_map_subtype_eq]
  omega


theorem om_el_finrank_perp {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (W : Submodule K V) (g h : V →ₗ[K] K) :
    finrank K W ≤ finrank K ↥(W ⊓ (LinearMap.ker g ⊓ LinearMap.ker h)) + 2 := by
  rw [← inf_assoc]
  have h1 := om_el_finrank_inf_ker W g
  have h2 := om_el_finrank_inf_ker (W ⊓ LinearMap.ker g) h
  omega

theorem om_el_polar_zero {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} {X : Submodule K V} (h : ∀ x ∈ X, Q x = 0) {x y : V}
    (hx : x ∈ X) (hy : y ∈ X) : polar Q x y = 0 := by
  have := h _ (X.add_mem hx hy)
  rw [QuadraticMap.map_add Q x y, h x hx, h y hy] at this
  simpa using this

theorem om_el_choose_z {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (Q : QuadraticForm K V) {W X₂ : Submodule K V}
    (hW : PolarNondegOn Q W) (hX₂ : X₂ ≤ W) (hX0 : X₂ ≠ ⊥) (hd : 3 ≤ finrank K W) {a : V}
    (haW : a ∈ W) (ha0 : a ≠ 0) (haQ : Q a = 0) :
    ∃ z ∈ W, Q z = 0 ∧ polar Q a z = 1 ∧ ∃ b ∈ X₂, polar Q z b ≠ 0 := by
  obtain ⟨y, hyW, hy⟩ := hW.exists_polar_ne_zero haW ha0
  have h1 : polar Q a ((polar Q a y)⁻¹ • y) = 1 := by
    rw [polar_smul_right_eq, inv_mul_cancel₀ hy]
  set y' := (polar Q a y)⁻¹ • y with hy'
  have hy'W : y' ∈ W := W.smul_mem _ hyW
  set P := HypPair.ofPolarEqOne haQ h1 with hP
  have hPe : P.e = a := rfl
  have hPf : P.f = y' - Q y' • a := rfl
  have hfW : P.f ∈ W := by rw [hPf]; exact W.sub_mem hy'W (W.smul_mem _ haW)
  by_cases hz0 : ∃ b ∈ X₂, polar Q P.f b ≠ 0
  · obtain ⟨b, hb, hb'⟩ := hz0
    exact ⟨P.f, hfW, P.Q_f, by simpa [hPe] using P.polar_ef, b, hb, hb'⟩
  push Not at hz0
  have hV' : PolarNondegOn Q (W ⊓ P.perp) := hW.inf_perp P (by rw [hPe]; exact haW) hfW
  have hdim : 1 ≤ finrank K ↥(W ⊓ P.perp) := by
    have := om_el_finrank_perp W (polarBilin Q P.e) (polarBilin Q P.f)
    have e : W ⊓ P.perp = W ⊓ (LinearMap.ker (polarBilin Q P.e) ⊓
      LinearMap.ker (polarBilin Q P.f)) := rfl
    rw [e]
    omega
  have key : ∃ w ∈ W ⊓ P.perp, ∃ b ∈ X₂, polar Q w b ≠ Q w * polar Q a b := by
    by_contra H
    push Not at H
    by_cases hc : ∃ b₀ ∈ X₂, polar Q a b₀ ≠ 0
    · obtain ⟨b₀, hb₀, hc⟩ := hc
      have hzero : ∀ w ∈ W ⊓ P.perp, w = 0 := by
        intro w hw
        apply hV' w hw
        intro w' hw'
        have e1 := H w hw b₀ hb₀
        have e2 := H w' hw' b₀ hb₀
        have e3 := H (w + w') ((W ⊓ P.perp).add_mem hw hw') b₀ hb₀
        rw [polar_add_left, QuadraticMap.map_add Q w w'] at e3
        have : polar Q w w' * polar Q a b₀ = 0 := by
          rw [e1, e2] at e3; linear_combination -e3
        exact (mul_eq_zero.mp this).resolve_right hc
      have : finrank K ↥(W ⊓ P.perp) = 0 := by
        rw [finrank_zero_iff_forall_zero]
        intro x
        exact Subtype.ext (hzero x x.2)
      omega
    · push Not at hc
      apply hX0
      rw [Submodule.eq_bot_iff]
      intro b hb
      have hbV : b ∈ W ⊓ P.perp := by
        refine ⟨hX₂ hb, HypPair.mem_perp.mpr ?_⟩
        rw [hPe]
        exact ⟨hc b hb, hz0 b hb⟩
      apply hV' b hbV
      intro w hw
      rw [polar_comm]
      have := H w hw b hb
      rw [hc b hb] at this
      simpa using this
  obtain ⟨w, hw, b, hb, hwb⟩ := key
  have hwW : w ∈ W := hw.1
  have hw1 : polar Q a w = 0 := (HypPair.mem_perp.mp hw.2).1
  have hw2 : polar Q P.f w = 0 := (HypPair.mem_perp.mp hw.2).2
  refine ⟨P.f + w - Q w • a, W.sub_mem (W.add_mem hfW hwW) (W.smul_mem _ haW), ?_, ?_, b, hb, ?_⟩
  · rw [sub_eq_add_neg, QuadraticMap.map_add Q (P.f + w), QuadraticMap.map_add Q P.f w,
      QuadraticMap.map_neg,
      map_smul_eq_sq, haQ, P.Q_f, polar_neg_right, polar_smul_right_eq, polar_add_left, hw2]
    have e1 : polar Q P.f a = 1 := P.polar_fe
    have e2 : polar Q w a = 0 := by rw [polar_comm]; exact hw1
    rw [e1, e2]; ring
  · rw [polar_sub_right, polar_add_right, polar_smul_right_eq, hw1, polar_self_eq_zero haQ]
    have := P.polar_ef
    simp [hPe] at this ⊢
    exact this
  · rw [sub_eq_add_neg, polar_add_left, polar_add_left, polar_neg_left, polar_smul_left_eq,
      hz0 b hb]
    intro h
    apply hwb
    linear_combination h


theorem om_el_aux {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (Q : QuadraticForm K V) (r : ℕ) :
    ∀ (W X₁ X₂ : Submodule K V), PolarNondegOn Q W → 2 * r + 1 ≤ finrank K W →
      X₁ ≤ W → X₂ ≤ W → (∀ x ∈ X₁, Q x = 0) → (∀ x ∈ X₂, Q x = 0) →
      r ≤ finrank K X₁ → r ≤ finrank K X₂ →
      ∃ Z : Submodule K V, Z ≤ W ∧ (∀ z ∈ Z, Q z = 0) ∧ finrank K Z = r ∧
        (∀ z ∈ Z, (∀ x ∈ X₁, polar Q z x = 0) → z = 0) ∧
        (∀ z ∈ Z, (∀ x ∈ X₂, polar Q z x = 0) → z = 0) := by
  induction r with
  | zero =>
    intro W X₁ X₂ _ _ _ _ _ _ _ _
    refine ⟨⊥, bot_le, ?_, by simp, ?_, ?_⟩
    · intro z hz
      rw [Submodule.mem_bot] at hz
      simp [hz]
    · intro z hz _
      exact (Submodule.mem_bot K).mp hz
    · intro z hz _
      exact (Submodule.mem_bot K).mp hz
  | succ r ih =>
    intro W X₁ X₂ hW hdim h1W h2W hQ1 hQ2 hd1 hd2
    have hX1 : X₁ ≠ ⊥ := by
      rintro rfl
      simp at hd1
    have hX2 : X₂ ≠ ⊥ := by
      rintro rfl
      simp at hd2
    obtain ⟨a, haX, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hX1
    obtain ⟨z, hzW, hzQ, haz, b₂, hb₂, hzb₂⟩ :=
      om_el_choose_z Q hW h2W hX2 (by omega) (h1W haX) ha0 (hQ1 a haX)
    let P : HypPair Q := ⟨a, z, hQ1 a haX, hzQ, haz⟩
    have hW'' : PolarNondegOn Q (W ⊓ P.perp) := hW.inf_perp P (h1W haX) hzW
    have hdimW'' : 2 * r + 1 ≤ finrank K ↥(W ⊓ P.perp) := by
      have := om_el_finrank_perp W (polarBilin Q P.e) (polarBilin Q P.f)
      have e : W ⊓ P.perp = W ⊓ (LinearMap.ker (polarBilin Q P.e) ⊓
        LinearMap.ker (polarBilin Q P.f)) := rfl
      rw [e]
      omega
    have hmem : ∀ u ∈ W ⊓ P.perp, u ∈ W ∧ polar Q a u = 0 ∧ polar Q z u = 0 :=
      fun u hu => ⟨hu.1, (HypPair.mem_perp.mp hu.2).1, (HypPair.mem_perp.mp hu.2).2⟩
    have hz0 : z ≠ 0 := by
      rintro rfl
      simp at haz
    -- X₁'
    set X₁' := X₁ ⊓ LinearMap.ker (polarBilin Q z) with hX₁'
    have hX₁'W : X₁' ≤ W ⊓ P.perp := by
      intro x hx
      refine ⟨h1W hx.1, HypPair.mem_perp.mpr ⟨om_el_polar_zero hQ1 haX hx.1, ?_⟩⟩
      simpa using hx.2
    have hd1' : r ≤ finrank K ↥(X₁ ⊓ LinearMap.ker (polarBilin Q z)) := by
      have := om_el_finrank_inf_ker X₁ (polarBilin Q z)
      omega
    -- X₂'
    set X₂0 := X₂ ⊓ LinearMap.ker (polarBilin Q z) with hX₂0
    let p : V →ₗ[K] V := LinearMap.id - ((polarBilin Q).flip a).smulRight z
    have hp : ∀ v, p v = v - polar Q v a • z := by
      intro v; simp [p]
    have hpinj : Function.Injective (p.domRestrict X₂0) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      have hx' : p x = 0 := by simpa using hx
      rw [hp] at hx'
      have hxc : (x : V) = polar Q x a • z := sub_eq_zero.mp hx'
      generalize hcc : polar Q (x : V) a = c at hxc
      by_cases hc : c = 0
      · rw [hc, zero_smul] at hxc
        exact Subtype.ext hxc
      · exfalso
        have hzX : z ∈ X₂ := by
          have : z = c⁻¹ • (x : V) := by
            rw [hxc, smul_smul, inv_mul_cancel₀ hc, one_smul]
          rw [this]
          exact X₂.smul_mem _ x.2.1
        exact hzb₂ (om_el_polar_zero hQ2 hzX hb₂)
    have hpmem : ∀ x ∈ X₂0, p x ∈ W ⊓ P.perp ∧ Q (p x) = 0 := by
      intro x hx
      have hxz : polar Q z x = 0 := by simpa using hx.2
      have hxz' : polar Q x z = 0 := by rw [polar_comm]; exact hxz
      rw [hp]
      refine ⟨⟨W.sub_mem (h2W hx.1) (W.smul_mem _ hzW), HypPair.mem_perp.mpr ⟨?_, ?_⟩⟩, ?_⟩
      · show polar Q a (x - polar Q x a • z) = 0
        rw [polar_sub_right, polar_smul_right_eq, haz, polar_comm Q a x]
        ring
      · show polar Q z (x - polar Q x a • z) = 0
        rw [polar_sub_right, polar_smul_right_eq, polar_self_eq_zero hzQ, hxz]
        ring
      · rw [sub_eq_add_neg, QuadraticMap.map_add Q x, QuadraticMap.map_neg, map_smul_eq_sq, hzQ,
          polar_neg_right, polar_smul_right_eq, hxz', hQ2 x hx.1]
        ring
    have hd2' : r ≤ finrank K ↥(X₂0.map p) := by
      have h3 : finrank K X₂ ≤ finrank K ↥(X₂ ⊓ LinearMap.ker (polarBilin Q z)) + 1 :=
        om_el_finrank_inf_ker X₂ (polarBilin Q z)
      have h4 := LinearMap.finrank_range_of_inj hpinj
      rw [LinearMap.range_domRestrict] at h4
      have h5 : finrank K ↥X₂0 = finrank K ↥(X₂ ⊓ LinearMap.ker (polarBilin Q z)) := rfl
      omega
    obtain ⟨Z'', hZ''W, hZ''Q, hZ''d, hZ''1, hZ''2⟩ := ih (W ⊓ P.perp) X₁' (X₂0.map p) hW'' hdimW''
      hX₁'W (by
        rintro _ ⟨x, hx, rfl⟩
        exact (hpmem x hx).1)
      (fun x hx => hQ1 x hx.1) (by
        rintro _ ⟨x, hx, rfl⟩
        exact (hpmem x hx).2) hd1' hd2'
    refine ⟨Z'' ⊔ Submodule.span K {z}, ?_, ?_, ?_, ?_, ?_⟩
    · exact sup_le (hZ''W.trans inf_le_left) ((Submodule.span_singleton_le_iff_mem _ _).mpr hzW)
    · intro v hv
      obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hv
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
      have huz := (hmem u (hZ''W hu)).2.2
      rw [QuadraticMap.map_add Q u, hZ''Q u hu, QuadraticMap.map_smul, polar_smul_right_eq,
        polar_comm Q u z, huz, smul_eq_mul, hzQ]
      ring
    · have h1 := Submodule.finrank_sup_add_finrank_inf_eq Z'' (Submodule.span K {z})
      have h2 : Z'' ⊓ Submodule.span K {z} = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro x hx
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx.2
        by_cases hc : c = 0
        · simp [hc]
        · exfalso
          have : z ∈ Z'' := by
            have := Z''.smul_mem c⁻¹ hx.1
            rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
          have := (hmem z (hZ''W this)).2.1
          rw [haz] at this
          exact one_ne_zero this
      rw [h2, finrank_bot, finrank_span_singleton hz0] at h1
      omega
    · intro v hv hv1
      obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hv
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
      have hua := (hmem u (hZ''W hu)).2.1
      have hc : c = 0 := by
        have := hv1 a haX
        rw [polar_add_left, polar_smul_left_eq, polar_comm Q u a, hua, polar_comm Q z a,
          haz] at this
        simpa using this
      subst hc
      rw [zero_smul, add_zero] at hv1 ⊢
      exact hZ''1 u hu (fun x hx => hv1 x hx.1)
    · intro v hv hv1
      obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hv
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
      have hu0 : u = 0 := by
        apply hZ''2 u hu
        rintro _ ⟨x, hx, rfl⟩
        have hxz : polar Q z x = 0 := by simpa using hx.2
        have h := hv1 x hx.1
        rw [polar_add_left, polar_smul_left_eq, hxz] at h
        have huz := (hmem u (hZ''W hu)).2.2
        rw [hp, polar_sub_right, polar_smul_right_eq, polar_comm Q u z, huz]
        linear_combination h
      subst hu0
      have := hv1 b₂ hb₂
      rw [zero_add, polar_smul_left_eq] at this
      have hc : c = 0 := (mul_eq_zero.mp this).resolve_right hzb₂
      subst hc
      simp


theorem om_EL {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (Q : QuadraticForm K V) (hQ : (polarBilin Q).Nondegenerate) (r : ℕ)
    (hdim : 2 * r + 1 ≤ finrank K V) (X₁ X₂ : Submodule K V)
    (h₁ : ∀ x ∈ X₁, Q x = 0) (h₂ : ∀ x ∈ X₂, Q x = 0)
    (hd₁ : finrank K X₁ = r) (hd₂ : finrank K X₂ = r) :
    ∃ Z : Submodule K V, (∀ z ∈ Z, Q z = 0) ∧ finrank K Z = r ∧
      (∀ z ∈ Z, (∀ x ∈ X₁, polar Q z x = 0) → z = 0) ∧
      (∀ z ∈ Z, (∀ x ∈ X₂, polar Q z x = 0) → z = 0) := by
  obtain ⟨Z, -, h⟩ := om_el_aux Q r ⊤ X₁ X₂ (polarNondegOn_top hQ) (by simpa using hdim)
    le_top le_top h₁ h₂ hd₁.ge hd₂.ge
  exact ⟨Z, h⟩

end NikolovSegal.Quasisimple.Width.Om
