module

public import CFSG.ClassicalGroups.Orthogonal.Perfect

/-! # Generation of root groups of an orthogonal space from a hyperbolic frame

Abstract (basis-free) lemmas used for the bounded generation of `Ω`: let `Y` be a subgroup of the
orthogonal group of `Q` and let `p i, q i` (`i ∈ ι`) be a hyperbolic frame, `ζ k` a basis of the
orthogonal complement.  If `Y` contains the Eichler elements `e(p i₀, c ζ_k)`, `e(q i₀, c ζ_k)` and
"permutes the frame", then `Y` contains the whole root group of `p i₀`
(`root_of_frame`); if moreover all root groups of `p j`, `q j` are in `Y` and the complement is
anisotropic, `Y` is transitive on singular points up to scalars (`orbit_of_frame`).
-/

public section

namespace NikolovSegal.TwoGen.EichlerFrame

open CFSG.ClassicalGroups.Orthogonal QuadraticMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}

/-- `x ∼ y` : some element of `Y` maps `x` to a nonzero multiple of `y`. -/
def Orb (Y : Subgroup (V ≃ₗ[K] V)) (x y : V) : Prop :=
  ∃ g ∈ Y, ∃ μ : K, μ ≠ 0 ∧ g x = μ • y

theorem Orb.refl (Y : Subgroup (V ≃ₗ[K] V)) (x : V) : Orb Y x x :=
  ⟨1, Y.one_mem, 1, one_ne_zero, by simp⟩

theorem Orb.trans {Y : Subgroup (V ≃ₗ[K] V)} {x y z : V} (h₁ : Orb Y x y) (h₂ : Orb Y y z) :
    Orb Y x z := by
  obtain ⟨g, hg, μ, hμ, hgx⟩ := h₁
  obtain ⟨g', hg', ν, hν, hgy⟩ := h₂
  refine ⟨g' * g, Y.mul_mem hg' hg, ν * μ, mul_ne_zero hν hμ, ?_⟩
  rw [LinearEquiv.mul_apply, hgx, map_smul, hgy, smul_smul, mul_comm]

theorem Orb.symm {Y : Subgroup (V ≃ₗ[K] V)} {x y : V} (h : Orb Y x y) : Orb Y y x := by
  obtain ⟨g, hg, μ, hμ, hgx⟩ := h
  refine ⟨g⁻¹, Y.inv_mem hg, μ⁻¹, inv_ne_zero hμ, ?_⟩
  have : g⁻¹ (g x) = x := LinearEquiv.symm_apply_apply g x
  rw [hgx, map_smul] at this
  rw [← this, smul_smul, inv_mul_cancel₀ hμ, one_smul]

/-- Conjugating by an element of `Y` fixing `u`. -/
theorem eichler_mem_of_fix {Y : Subgroup (V ≃ₗ[K] V)}
    (hY : Y ≤ TauCeti.QuadraticMap.orthogonalGroup Q) {g : V ≃ₗ[K] V} (hg : g ∈ Y) {u v : V}
    (hgu : g u = u) (hv : polar Q u v = 0) (he : eichler Q u v ∈ Y) :
    eichler Q u (g v - v) ∈ Y := by
  rw [← commutatorElement_eichler (hY hg) hgu hv]
  rw [commutatorElement_def]
  exact Y.mul_mem (Y.mul_mem (Y.mul_mem hg he) (Y.inv_mem hg)) (Y.inv_mem he)

/-- A root element moving `b` to a multiple of any singular `x` with `polar x a ≠ 0`. -/
theorem exists_eichler_apply_eq_smul {a b x : V} (ha : Q a = 0) (hb : Q b = 0)
    (hab : polar Q a b = 1) (hx : Q x = 0) (hxa : polar Q x a ≠ 0) :
    ∃ (w : V) (μ : K), polar Q a w = 0 ∧ μ ≠ 0 ∧ eichler Q a w b = μ • x := by
  have hy : polar Q a ((polar Q x a)⁻¹ • x) = 1 := by
    rw [polar_smul_right_eq, polar_comm Q a x, inv_mul_cancel₀ hxa]
  have hQy : Q ((polar Q x a)⁻¹ • x) = Q b := by
    rw [map_smul_eq_sq, hx, hb, mul_zero]
  have key := eichler_apply_eq_of_polar_eq ha hQy.symm hab hy one_ne_zero
  refine ⟨_, _, ?_, inv_ne_zero hxa, key⟩
  rw [polar_smul_right_eq, polar_sub_right, hy, hab, sub_self, mul_zero]

/-- Root groups in `Y` give `Orb`. -/
theorem orb_of_root {Y : Subgroup (V ≃ₗ[K] V)} {a b x : V} (ha : Q a = 0) (hb : Q b = 0)
    (hab : polar Q a b = 1) (hx : Q x = 0) (hxa : polar Q x a ≠ 0)
    (hroot : ∀ w, polar Q a w = 0 → eichler Q a w ∈ Y) : Orb Y b x := by
  obtain ⟨w, μ, hw, hμ, h⟩ := exists_eichler_apply_eq_smul ha hb hab hx hxa
  exact ⟨_, hroot w hw, μ, hμ, h⟩


/-- If `Y` contains the root group of `f` and `f` is `Y`-equivalent to every nonzero singular
vector, then `Y` contains all Eichler elements. -/
theorem eichler_mem_of_orb {Y : Subgroup (V ≃ₗ[K] V)}
    (hY : Y ≤ TauCeti.QuadraticMap.orthogonalGroup Q) {f : V}
    (hRf : ∀ w, polar Q f w = 0 → eichler Q f w ∈ Y)
    (horb : ∀ x : V, Q x = 0 → x ≠ 0 → Orb Y f x) {u w : V} (hu : Q u = 0)
    (hw : polar Q u w = 0) : eichler Q u w ∈ Y := by
  by_cases hu0 : u = 0
  · rw [hu0, eichler_zero_left]
    exact Y.one_mem
  obtain ⟨g, hg, μ, hμ, hgf⟩ := horb u hu hu0
  have hgO := hY hg
  have hgz : g (g⁻¹ (μ⁻¹ • w)) = μ⁻¹ • w := LinearEquiv.apply_inv_apply' g _
  have hfz : polar Q f (g⁻¹ (μ⁻¹ • w)) = 0 := by
    rw [← polar_map_of_mem hgO, hgf, hgz, polar_smul_left_eq, polar_smul_right_eq, hw]
    ring
  have hconj : eichler Q u w = g * eichler Q f (g⁻¹ (μ⁻¹ • w)) * g⁻¹ := by
    rw [eichler_conj hgO, hgf, hgz, eichler_smul_left, smul_smul, mul_inv_cancel₀ hμ, one_smul]
  rw [hconj]
  exact Y.mul_mem (Y.mul_mem hg (hRf _ hfz)) (Y.inv_mem hg)

/-- Root groups of `g p` for `g ∈ Y`. -/
theorem root_conj {Y : Subgroup (V ≃ₗ[K] V)} (hY : Y ≤ TauCeti.QuadraticMap.orthogonalGroup Q)
    {g : V ≃ₗ[K] V} (hg : g ∈ Y) {a b : V} (hga : g a = b)
    (hroot : ∀ w, polar Q a w = 0 → eichler Q a w ∈ Y) :
    ∀ w, polar Q b w = 0 → eichler Q b w ∈ Y := by
  intro w hw
  have hgO := hY hg
  have hgz : g (g⁻¹ w) = w := LinearEquiv.apply_inv_apply' g _
  have h1 : polar Q a (g⁻¹ w) = 0 := by
    rw [← polar_map_of_mem hgO, hga, hgz, hw]
  have := eichler_conj hgO a (g⁻¹ w)
  rw [hga, hgz] at this
  rw [← this]
  exact Y.mul_mem (Y.mul_mem hg (hroot _ h1)) (Y.inv_mem hg)

section Frame

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- The relations of a hyperbolic frame together with an orthogonal complement basis. -/
structure IsFrame (Q : QuadraticForm K V) (p q : ι → V) (ζ : κ → V) : Prop where
  hp : ∀ i, Q (p i) = 0
  hq : ∀ i, Q (q i) = 0
  hpq : ∀ i j, polar Q (p i) (q j) = if i = j then 1 else 0
  hpp : ∀ i j, polar Q (p i) (p j) = 0
  hqq : ∀ i j, polar Q (q i) (q j) = 0
  hpz : ∀ i k, polar Q (p i) (ζ k) = 0
  hqz : ∀ i k, polar Q (q i) (ζ k) = 0

theorem IsFrame.swap {p q : ι → V} {ζ : κ → V} (h : IsFrame Q p q ζ) : IsFrame Q q p ζ where
  hp := h.hq
  hq := h.hp
  hpq i j := by
    rw [polar_comm, h.hpq]
    by_cases e : i = j
    · simp [e]
    · simp [e, Ne.symm e]
  hpp := h.hqq
  hqq := h.hpp
  hpz := h.hqz
  hqz := h.hpz

theorem IsFrame.hqp {p q : ι → V} {ζ : κ → V} (h : IsFrame Q p q ζ) (i j : ι) :
    polar Q (q i) (p j) = if i = j then 1 else 0 := by
  rw [polar_comm, h.hpq]
  by_cases e : i = j
  · simp [e]
  · simp [e, Ne.symm e]

/-- Root group of `p i₀` is contained in `Y`. -/
theorem root_of_frame {Y : Subgroup (V ≃ₗ[K] V)}
    (hY : Y ≤ TauCeti.QuadraticMap.orthogonalGroup Q) {p q : ι → V} {ζ : κ → V}
    (h : IsFrame Q p q ζ) (i₀ : ι) (hB : ∃ k l, polar Q (ζ k) (ζ l) ≠ 0)
    (hdec : ∀ w, ∃ c : κ → K, w = ∑ j, polar Q w (q j) • p j + ∑ j, polar Q w (p j) • q j +
      ∑ k, c k • ζ k)
    (hseed : ∀ (c : K) k, eichler Q (p i₀) (c • ζ k) ∈ Y ∧ eichler Q (q i₀) (c • ζ k) ∈ Y)
    (hperm : ∀ j, ∃ g ∈ Y, g (p i₀) = p j ∧ g (q i₀) = q j ∧ ∀ k, g (ζ k) = ζ k) :
    ∀ w, polar Q (p i₀) w = 0 → eichler Q (p i₀) w ∈ Y := by
  obtain ⟨k, l, hkl⟩ := hB
  have hpoleζ : ∀ i (c : K) k, polar Q (p i) (c • ζ k) = 0 := fun i c k => by
    rw [polar_smul_right_eq, h.hpz, mul_zero]
  have hqoleζ : ∀ i (c : K) k, polar Q (q i) (c • ζ k) = 0 := fun i c k => by
    rw [polar_smul_right_eq, h.hqz, mul_zero]
  -- conjugated seeds
  have hseed' : ∀ j (c : K) k, eichler Q (p j) (c • ζ k) ∈ Y ∧ eichler Q (q j) (c • ζ k) ∈ Y := by
    intro j c k
    obtain ⟨g, hg, hgp, hgq, hgz⟩ := hperm j
    have e1 := eichler_conj (hY hg) (p i₀) (c • ζ k)
    have e2 := eichler_conj (hY hg) (q i₀) (c • ζ k)
    rw [hgp, map_smul, hgz] at e1
    rw [hgq, map_smul, hgz] at e2
    refine ⟨?_, ?_⟩
    · rw [← e1]; exact Y.mul_mem (Y.mul_mem hg (hseed c k).1) (Y.inv_mem hg)
    · rw [← e2]; exact Y.mul_mem (Y.mul_mem hg (hseed c k).2) (Y.inv_mem hg)
  -- the action of an Eichler element of a frame vector on `ζ k`
  have hact : ∀ (r : V) (hr : Q r = 0) (c' : K) (k' l' : κ),
      polar Q r (ζ k') = 0 → polar Q r (ζ l') = 0 →
      eichler Q r (c' • ζ l') (ζ k') = ζ k' - (c' * polar Q (ζ k') (ζ l')) • r := by
    intro r hr c' k' l' hrk hrl
    have hw : polar Q r (c' • ζ l') = 0 := by rw [polar_smul_right_eq, hrl, mul_zero]
    have h1 : polar Q (ζ k') r = 0 := by rw [polar_comm]; exact hrk
    rw [eichler_apply hr hw]
    simp [h1, polar_smul_right_eq, sub_eq_add_neg, neg_smul]
  have hc0 : ∀ c : K, ∃ c' : K, c' * polar Q (ζ k) (ζ l) = c := fun c =>
    ⟨c * (polar Q (ζ k) (ζ l))⁻¹, by field_simp⟩
  -- the pieces
  set u := p i₀ with hu
  have hpol0 : polar Q u (0 : V) = 0 := polar_zero_right Q u
  have piece_p : ∀ j (c : K), polar Q u (c • p j) = 0 ∧ eichler Q u (c • p j) ∈ Y := by
    intro j c
    refine ⟨by rw [polar_smul_right_eq, hu, h.hpp, mul_zero], ?_⟩
    obtain ⟨c', hc'⟩ := hc0 (-c)
    have hg := (hseed' j c' l).1
    have hgu : eichler Q (p j) (c' • ζ l) u = u := by
      apply eichler_apply_of_polar_eq_zero
      · rw [hu, h.hpp]
      · rw [hu]; exact hpoleζ i₀ c' l
    have := eichler_mem_of_fix hY hg hgu (v := ζ k) (by rw [hu, h.hpz]) (by
      have := (hseed 1 k).1; rwa [one_smul] at this)
    rw [hact (p j) (h.hp j) c' k l (h.hpz _ _) (h.hpz _ _)] at this
    have e : ζ k - (c' * polar Q (ζ k) (ζ l)) • p j - ζ k = c • p j := by
      rw [hc']; simp [neg_smul]
    rwa [e] at this
  have piece_q : ∀ j, j ≠ i₀ → ∀ (c : K), polar Q u (c • q j) = 0 ∧ eichler Q u (c • q j) ∈ Y := by
    intro j hj c
    have hj' : polar Q u (q j) = 0 := by rw [hu, h.hpq]; simp [hj.symm]
    refine ⟨by rw [polar_smul_right_eq, hj', mul_zero], ?_⟩
    obtain ⟨c', hc'⟩ := hc0 (-c)
    have hg := (hseed' j c' l).2
    have hgu : eichler Q (q j) (c' • ζ l) u = u := by
      apply eichler_apply_of_polar_eq_zero
      · exact hj'
      · rw [hu]; exact hpoleζ i₀ c' l
    have := eichler_mem_of_fix hY hg hgu (v := ζ k) (by rw [hu, h.hpz]) (by
      have := (hseed 1 k).1; rwa [one_smul] at this)
    rw [hact (q j) (h.hq j) c' k l (h.hqz _ _) (h.hqz _ _)] at this
    have e : ζ k - (c' * polar Q (ζ k) (ζ l)) • q j - ζ k = c • q j := by
      rw [hc']; simp [neg_smul]
    rwa [e] at this
  have piece_z : ∀ k (c : K), polar Q u (c • ζ k) = 0 ∧ eichler Q u (c • ζ k) ∈ Y :=
    fun k c => ⟨hpoleζ i₀ c k, (hseed c k).1⟩
  intro w hw
  obtain ⟨c, hc⟩ := hdec w
  let P : V → Prop := fun w => polar Q u w = 0 ∧ eichler Q u w ∈ Y
  have hadd : ∀ a b, P a → P b → P (a + b) := by
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    refine ⟨by rw [polar_add_right, ha1, hb1, add_zero], ?_⟩
    rw [← eichler_mul ha1 hb1]
    exact Y.mul_mem ha2 hb2
  have hzero : P 0 := ⟨hpol0, by rw [eichler_zero_right]; exact Y.one_mem⟩
  have hsum : P (∑ j, polar Q w (q j) • p j + ∑ j, polar Q w (p j) • q j + ∑ k, c k • ζ k) := by
    refine hadd _ _ (hadd _ _ ?_ ?_) ?_
    · exact Finset.sum_induction _ P hadd hzero (fun j _ => piece_p j _)
    · refine Finset.sum_induction _ P hadd hzero (fun j _ => ?_)
      by_cases hj : j = i₀
      · subst hj
        have : polar Q w (p j) = 0 := by rw [polar_comm]; exact hw
        rw [this, zero_smul]; exact hzero
      · exact piece_q j hj _
    · exact Finset.sum_induction _ P hadd hzero (fun k _ => piece_z k _)
  rw [← hc] at hsum
  exact hsum.2

/-- Transitivity of `Y` on singular points up to scalars. -/
theorem orbit_of_frame {Y : Subgroup (V ≃ₗ[K] V)} {p q : ι → V} {ζ : κ → V}
    (h : IsFrame Q p q ζ) (i₀ i₁ : ι) (hi : i₁ ≠ i₀)
    (hroot : ∀ j, (∀ w, polar Q (p j) w = 0 → eichler Q (p j) w ∈ Y) ∧
      (∀ w, polar Q (q j) w = 0 → eichler Q (q j) w ∈ Y))
    (hperm : ∀ j, ∃ g ∈ Y, g (p i₀) = p j ∧ g (q i₀) = q j)
    (hani : ∀ u, Q u = 0 → (∀ j, polar Q u (p j) = 0) → (∀ j, polar Q u (q j) = 0) → u = 0)
    {u : V} (hu : Q u = 0) (hu0 : u ≠ 0) : Orb Y (p i₀) u := by
  have hpperm : ∀ j, Orb Y (p i₀) (p j) := fun j => by
    obtain ⟨g, hg, hgp, -⟩ := hperm j
    exact ⟨g, hg, 1, one_ne_zero, by rw [hgp, one_smul]⟩
  have hqperm : ∀ j, Orb Y (q i₀) (q j) := fun j => by
    obtain ⟨g, hg, -, hgq⟩ := hperm j
    exact ⟨g, hg, 1, one_ne_zero, by rw [hgq, one_smul]⟩
  have hpq1 : ∀ j, polar Q (p j) (q j) = 1 := fun j => by rw [h.hpq]; simp
  have hqp1 : ∀ j, polar Q (q j) (p j) = 1 := fun j => by rw [h.hqp]; simp
  -- `p i₀ ∼ q i₀`
  have hpq : Orb Y (p i₀) (q i₀) := by
    set v := p i₁ + q i₀ with hv
    have hQv : Q v = 0 := by
      rw [hv, QuadraticMap.map_add Q, h.hp, h.hq, h.hpq]; simp [hi]
    have h1 : polar Q v (p i₀) = 1 := by
      rw [hv, polar_add_left, h.hpp, h.hqp]; simp
    have h2 : polar Q v (q i₁) = 1 := by
      rw [hv, polar_add_left, h.hpq, h.hqq]; simp
    have o1 : Orb Y (q i₀) v :=
      orb_of_root (h.hp i₀) (h.hq i₀) (hpq1 i₀) hQv (by rw [h1]; exact one_ne_zero) (hroot i₀).1
    have o2 : Orb Y (p i₁) v :=
      orb_of_root (h.hq i₁) (h.hp i₁) (hqp1 i₁) hQv (by rw [h2]; exact one_ne_zero) (hroot i₁).2
    exact (hpperm i₁).trans (o2.trans o1.symm)
  by_cases hA : ∃ j, polar Q u (q j) ≠ 0
  · obtain ⟨j, hj⟩ := hA
    exact (hpperm j).trans
      (orb_of_root (h.hq j) (h.hp j) (hqp1 j) hu hj (hroot j).2)
  by_cases hB : ∃ j, polar Q u (p j) ≠ 0
  · obtain ⟨j, hj⟩ := hB
    exact hpq.trans ((hqperm j).trans
      (orb_of_root (h.hp j) (h.hq j) (hpq1 j) hu hj (hroot j).1))
  exfalso
  push Not at hA hB
  exact hu0 (hani u hu hB hA)

end Frame

end NikolovSegal.TwoGen.EichlerFrame
