module

public import LeanEval.Ore.Lie.PSp.Gauss.Split

/-!
# Existence of a good hyperbolic pair

Paper proof of `exists_pair_good` (dim `V ≥ 4`, `h` an isometry, `∃ x, h x ≠ -x`):
* if `h` is a scalar `c`, then `c² = 1`, and `c = 1` (since `c = -1` is excluded); take any
  hyperbolic pair `(v,w)` and any `0 ≠ x ∈ ⟨v,w⟩^⊥`: then `h x + x = 2 x ∉ span{v, w}` (char ≠ 2
  because `∃ x, h x ≠ -x`).
* otherwise pick `x` which is not an eigenvector of `h`; `y := h x + x ≠ 0`.
  `H := x^⊥` (dim ≥ 3).  Choose `v ∈ H` with `v ∉ K x` and `ω x (h v) ≠ 0` (avoids two proper
  subspaces of `H`; `{v ∈ H | ω x (h v) = 0}` is proper because `h⁻¹ x ∉ K x`).
  Then `v, h v, x` are linearly independent, so there is `w₀` with `ω v w₀ = 1`, `ω (h v) w₀ = 1`,
  `ω x w₀ = 0`; the solution set is `w₀ + D`, `D = ⟨v,h v,x⟩^⊥ ≠ 0` (dim ≥ 1).
  `D ⊄ Π := span{y, h v}`: `d = α y + β h v ∈ D` forces `α ω(h v, y) = 0` and `β ω(x, h v) = 0`, and
  `ω (h v) y = -ω x (h v) ≠ 0`, so `d = 0`.  So some `w ∈ w₀ + D` has `w ∉ Π`.
  Then `y ∉ span{h v, w}` (since `y ∉ K (h v)` as `ω y (h v) = ω x (h v) ≠ 0`).
-/

public section

namespace CFSG.LeanEval.Ore.PSpGauss

open Module
open LinearMap (BilinForm)

variable {K : Type} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- evaluation surjectivity: for linearly independent `u₁,…,u_k` and nondegenerate `ω`, any prescribed
values `ω (u i) w = t i` are attained. -/
theorem exists_dual_of_linearIndependent [FiniteDimensional K V] {ω : BilinForm K V}
    (hnd : ω.SeparatingLeft) {ι : Type*} [Fintype ι] {u : ι → V} (hu : LinearIndependent K u)
    (t : ι → K) : ∃ w, ∀ i, ω (u i) w = t i := by
  classical
  have hψinj : Function.Injective (ω : V →ₗ[K] Module.Dual K V) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact hnd x fun y => LinearMap.congr_fun hx y
  have hg : LinearIndependent K (fun i => (ω : V →ₗ[K] Module.Dual K V) (u i)) :=
    hu.map' _ (LinearMap.ker_eq_bot.2 hψinj)
  have hinj : Function.Injective
      (Fintype.linearCombination K (fun i => (ω : V →ₗ[K] Module.Dual K V) (u i))) :=
    by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    funext i
    exact Fintype.linearIndependent_iff.mp hg c (by simpa [Fintype.linearCombination_apply] using hc) i
  obtain ⟨g, hg'⟩ := LinearMap.exists_leftInverse_of_injective
    (Fintype.linearCombination K (fun i => (ω : V →ₗ[K] Module.Dual K V) (u i)))
    (LinearMap.ker_eq_bot.2 hinj)
  let F : Module.Dual K (Module.Dual K V) := ∑ i, t i • (LinearMap.proj i ∘ₗ g)
  obtain ⟨w, hw⟩ := (Module.evalEquiv K V).surjective F
  refine ⟨w, fun j => ?_⟩
  have h1 : g ((ω : V →ₗ[K] Module.Dual K V) (u j)) = Pi.single j 1 := by
    have := LinearMap.congr_fun hg' (Pi.single j 1)
    simpa using this
  have h2 : F ((ω : V →ₗ[K] Module.Dual K V) (u j)) = t j := by
    simp [F, h1, Pi.single_apply]
  rw [← h2, ← hw]
  simp

/-- dimension 2 (and any dimension ≥ 2 when `v, h v` are independent): admissible pair. -/
theorem exists_pair_of_indep [FiniteDimensional K V] {ω : BilinForm K V}
    (hnd : ω.SeparatingLeft) (h : V →ₗ[K] V) {v : V} (hv : LinearIndependent K ![v, h v]) :
    ∃ w, ω v w = 1 ∧ ω (h v) w = 1 := by
  obtain ⟨w, hw⟩ := exists_dual_of_linearIndependent hnd hv (fun _ => 1)
  exact ⟨w, by simpa using hw 0, by simpa using hw 1⟩

theorem skew_of_isAlt {ω : BilinForm K V} (hω : ω.IsAlt) (a b : V) : ω a b = - ω b a := by
  have := hω (a + b)
  simp only [map_add, LinearMap.add_apply, hω a, hω b] at this
  linear_combination this

theorem exists_ker_ne_zero [FiniteDimensional K V] {ι : Type*} [Fintype ι]
    (f : V →ₗ[K] (ι → K)) (hd : Fintype.card ι < finrank K V) : ∃ z, z ≠ 0 ∧ f z = 0 := by
  by_contra hno
  push Not at hno
  have hker : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro z hz
    by_contra h
    exact hno z h hz
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  rw [hker, finrank_bot] at h1
  have h2 : finrank K (LinearMap.range f) ≤ Fintype.card ι :=
    (Submodule.finrank_le _).trans (by simp)
  omega

theorem exists_ker_not_mem_span [FiniteDimensional K V] {ι : Type*} [Fintype ι]
    (f : V →ₗ[K] (ι → K)) (hd : Fintype.card ι + 2 ≤ finrank K V) (x : V) :
    ∃ u, f u = 0 ∧ u ∉ Submodule.span K {x} := by
  by_contra hno
  push Not at hno
  have hle : LinearMap.ker f ≤ Submodule.span K {x} := fun u hu => hno u hu
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have h2 : finrank K (LinearMap.range f) ≤ Fintype.card ι :=
    (Submodule.finrank_le _).trans (by simp)
  have h3 : finrank K (LinearMap.ker f) ≤ 1 :=
    (Submodule.finrank_mono hle).trans ((finrank_span_le_card ({x} : Set V)).trans (by simp))
  omega

theorem scalar_one {ω : BilinForm K V} (hnd : ω.SeparatingLeft) (h : V →ₗ[K] V)
    (hh : ∀ x y, ω (h x) (h y) = ω x y) (hne : ∃ x, h x ≠ -x) (c : K)
    (hc : h = c • LinearMap.id) : ∀ x, h x = x := by
  obtain ⟨x, hx⟩ := hne
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  obtain ⟨y, hy⟩ : ∃ y, ω x y ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hx0 (hnd x hno)
  have h1 := hh x y
  rw [hc] at h1
  simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul] at h1
  have h2 : (c - 1) * (c + 1) * ω x y = 0 := by linear_combination h1
  have hc1 : c = 1 := by
    rcases mul_eq_zero.mp h2 with h3 | h3
    · rcases mul_eq_zero.mp h3 with h4 | h4
      · linear_combination h4
      · exfalso
        apply hx
        rw [hc]
        simp [show c = -1 by linear_combination h4]
    · exact absurd h3 hy
  intro z
  rw [hc, hc1]
  simp

theorem exists_dual_one {ω : BilinForm K V} (hnd : ω.SeparatingLeft) {x : V} (hx : x ≠ 0) :
    ∃ z, ω x z = 1 := by
  obtain ⟨y, hy⟩ : ∃ y, ω x y ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hx (hnd x hno)
  exact ⟨(ω x y)⁻¹ • y, by simp [hy]⟩

theorem exists_pair_two [FiniteDimensional K V] {ω : BilinForm K V} (hω : ω.IsAlt)
    (hnd : ω.SeparatingLeft) (h : V →ₗ[K] V) (hh : ∀ x y, ω (h x) (h y) = ω x y)
    (hdim : finrank K V = 2) (hne : ∃ x, h x ≠ -x) :
    ∃ v w, ω v w = 1 ∧ ω (h v) w = 1 := by
  by_cases hex : ∃ v, LinearIndependent K ![v, h v]
  · obtain ⟨v, hv⟩ := hex
    obtain ⟨w, h1, h2⟩ := exists_pair_of_indep hnd h hv
    exact ⟨v, w, h1, h2⟩
  · push Not at hex
    obtain ⟨c, hc⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent hex
    have h1 := scalar_one hnd h hh hne c hc
    obtain ⟨x, hx⟩ := hne
    have hx0 : x ≠ 0 := by rintro rfl; simp at hx
    obtain ⟨z, hz⟩ := exists_dual_one hnd hx0
    exact ⟨x, z, hz, by rw [h1 x]; exact hz⟩

theorem pair_good_nonscalar [FiniteDimensional K V] {ω : BilinForm K V} (hω : ω.IsAlt)
    (hnd : ω.SeparatingLeft) (h : V →ₗ[K] V) (hh : ∀ x y, ω (h x) (h y) = ω x y)
    (hdim : 4 ≤ finrank K V) (x : V) (hx : ∀ c : K, h x ≠ c • x) :
    ∃ v w x, ω v w = 1 ∧ ω (h v) w = 1 ∧ ω v x = 0 ∧ ω w x = 0 ∧
      h x + x ∉ Submodule.span K {h v, w} := by
  have hx0 : x ≠ 0 := by rintro rfl; exact hx 0 (by simp)
  have hinj : Function.Injective h := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    apply hnd z
    intro y
    rw [← hh z y, hz]
    simp
  have hsurj : Function.Surjective h := LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨x₀, hx₀⟩ := hsurj x
  obtain ⟨z, hz⟩ := exists_dual_one hnd hx0
  have hxx : ω x x = 0 := hω x
  -- Step B
  obtain ⟨v1, hv1, hv1'⟩ : ∃ v1, ω x v1 = 0 ∧ ω x (h v1) ≠ 0 := by
    by_contra hno
    push Not at hno
    set c := ω x (h z) with hcdef
    have hall : ∀ v, ω x (h v) = c * ω x v := by
      intro v
      have := hno (v - (ω x v) • z) (by simp [hz])
      simp only [map_sub, map_smul, smul_eq_mul, LinearMap.sub_apply, LinearMap.smul_apply] at this
      linear_combination this
    have h1 : ∀ v, ω (x₀ - c • x) v = 0 := by
      intro v
      have e1 : ω x (h v) = ω x₀ v := by rw [← hx₀, hh]
      have := hall v
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      linear_combination e1.symm.trans this
    have h2 : x₀ = c • x := sub_eq_zero.mp (hnd _ h1)
    have hc0 : c ≠ 0 := by
      rintro hc0
      rw [hc0, zero_smul] at h2
      rw [h2] at hx₀
      apply hx0
      rw [← hx₀]; simp
    apply hx c⁻¹
    have : x = c • h x := by
      conv_lhs => rw [← hx₀, h2]
      simp
    calc h x = c⁻¹ • (c • h x) := by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
      _ = c⁻¹ • x := by rw [← this]
  -- Step C
  obtain ⟨v, hxv, hvx, hm⟩ : ∃ v, ω x v = 0 ∧ v ∉ Submodule.span K {x} ∧ ω x (h v) ≠ 0 := by
    by_cases hmem : v1 ∈ Submodule.span K {x}
    · obtain ⟨u, hu, hu'⟩ := exists_ker_not_mem_span
        (LinearMap.pi ![ω x, (ω x) ∘ₗ h]) (by simp; omega) x
      have hu1 : ω x u = 0 := by simpa using congr_fun hu 0
      have hu2 : ω x (h u) = 0 := by simpa using congr_fun hu 1
      refine ⟨v1 + u, by simp [hv1, hu1], ?_, by simp [hu2, hv1']⟩
      intro hm
      exact hu' (by simpa using Submodule.sub_mem _ hm hmem)
    · exact ⟨v1, hv1, hmem, hv1'⟩
  set m := ω x (h v) with hmdef
  have hvx' : ω v x = 0 := by rw [skew_of_isAlt hω, hxv]; simp
  have hhvx : ω (h v) x = - m := skew_of_isAlt hω _ _
  have hLI : LinearIndependent K ![v, h v, x] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_three] at hg
    simp at hg
    have e1 : g 1 = 0 := by
      have := congrArg (fun z => ω x z) hg
      simp [hxv, hxx, ← hmdef] at this
      rcases this with h3 | h3
      · exact h3
      · exact absurd h3 hm
    rw [e1, zero_smul, add_zero] at hg
    have e0 : g 0 = 0 := by
      by_contra h0
      apply hvx
      rw [Submodule.mem_span_singleton]
      refine ⟨-(g 0)⁻¹ * g 2, ?_⟩
      have : v = (g 0)⁻¹ • (g 0 • v + g 2 • x) - (g 0)⁻¹ • g 2 • x := by
        rw [smul_add, smul_smul, inv_mul_cancel₀ h0, one_smul]; abel
      rw [this, hg]
      simp [smul_smul]
    rw [e0, zero_smul, zero_add] at hg
    have e2 : g 2 = 0 := (smul_eq_zero.mp hg).resolve_right hx0
    intro i
    fin_cases i <;> simp [e0, e1, e2]
  obtain ⟨w0, hw0⟩ := exists_dual_of_linearIndependent hnd hLI ![1, 1, 0]
  have hw01 : ω v w0 = 1 := by simpa using hw0 0
  have hw02 : ω (h v) w0 = 1 := by simpa using hw0 1
  have hw03 : ω x w0 = 0 := by simpa using hw0 2
  -- y and Π
  set y := h x + x with hy
  have hhvy : ω (h v) y = - m := by
    rw [hy, map_add, hh, hvx', hhvx]; ring
  obtain ⟨d, hd0, hd⟩ := exists_ker_ne_zero (LinearMap.pi ![ω v, ω (h v), ω x])
    (by simp; omega)
  have hd1 : ω v d = 0 := by simpa using congr_fun hd 0
  have hd2 : ω (h v) d = 0 := by simpa using congr_fun hd 1
  have hd3 : ω x d = 0 := by simpa using congr_fun hd 2
  have hdP : d ∉ Submodule.span K {y, h v} := by
    intro hmem
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hmem
    have ha : a = 0 := by
      have := congrArg (fun u => ω (h v) u) hab
      simp only [map_add, map_smul, hhvy, hω (h v), hd2, smul_eq_mul] at this
      have : a * m = 0 := by linear_combination -this
      exact (mul_eq_zero.mp this).resolve_right hm
    subst ha
    have hb : b = 0 := by
      have := congrArg (fun u => ω x u) hab
      simp only [zero_smul, zero_add, map_smul, hd3, smul_eq_mul] at this
      have : b * m = 0 := by rw [hmdef]; linear_combination this
      exact (mul_eq_zero.mp this).resolve_right hm
    subst hb
    simp at hab
    exact hd0 hab.symm
  obtain ⟨w, hw1, hw2, hw3, hwP⟩ : ∃ w, ω v w = 1 ∧ ω (h v) w = 1 ∧ ω x w = 0 ∧
      w ∉ Submodule.span K {y, h v} := by
    by_cases hmem : w0 ∈ Submodule.span K {y, h v}
    · refine ⟨w0 + d, by simp [hw01, hd1], by simp [hw02, hd2], by simp [hw03, hd3], ?_⟩
      intro hm2
      exact hdP (by simpa using Submodule.sub_mem _ hm2 hmem)
    · exact ⟨w0, hw01, hw02, hw03, hmem⟩
  refine ⟨v, w, x, hw1, hw2, hvx', ?_, ?_⟩
  · rw [skew_of_isAlt hω, hw3]; simp
  · intro hmem
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hmem
    by_cases hb : b = 0
    · subst hb
      simp only [zero_smul, add_zero] at hab
      have := congrArg (fun u => ω u (h v)) hab
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hω (h v),
        smul_eq_mul, mul_zero, hh, hxv, zero_add] at this
      exact hm (by rw [hmdef]; exact this.symm)
    · apply hwP
      have hbw : b • w = y - a • h v := by rw [hy, ← hab]; abel
      rw [Submodule.mem_span_pair]
      refine ⟨b⁻¹, -(b⁻¹ * a), ?_⟩
      calc b⁻¹ • y + (-(b⁻¹ * a)) • h v = b⁻¹ • (y - a • h v) := by module
        _ = w := by rw [← hbw, smul_smul, inv_mul_cancel₀ hb, one_smul]

theorem exists_pair_good [FiniteDimensional K V] {ω : BilinForm K V} (hω : ω.IsAlt)
    (hnd : ω.SeparatingLeft) (h : V →ₗ[K] V) (hh : ∀ x y, ω (h x) (h y) = ω x y)
    (hdim : 4 ≤ finrank K V) (hne : ∃ x, h x ≠ -x) :
    ∃ v w x, ω v w = 1 ∧ ω (h v) w = 1 ∧ ω v x = 0 ∧ ω w x = 0 ∧
      h x + x ∉ Submodule.span K {h v, w} := by
  by_cases hex : ∃ x, LinearIndependent K ![x, h x]
  · obtain ⟨x, hx⟩ := hex
    apply pair_good_nonscalar hω hnd h hh hdim x
    intro c hc
    have := LinearIndependent.pair_iff.mp hx c (-1) (by simp [hc])
    simpa using this.2
  · push Not at hex
    obtain ⟨c, hc⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent hex
    have h1 := scalar_one hnd h hh hne c hc
    obtain ⟨x0, hx0⟩ := hne
    rw [h1 x0] at hx0
    have hx00 : x0 ≠ 0 := by rintro rfl; simp at hx0
    have h2 : (2 : K) ≠ 0 := by
      intro h2
      apply hx0
      have : x0 + x0 = (2 : K) • x0 := by rw [two_smul]
      rw [h2, zero_smul] at this
      exact eq_neg_of_add_eq_zero_left this
    obtain ⟨w, hw⟩ := exists_dual_one hnd hx00
    obtain ⟨z, hz0, hz⟩ := exists_ker_ne_zero (LinearMap.pi ![ω x0, ω w]) (by simp; omega)
    have hz1 : ω x0 z = 0 := by simpa using congr_fun hz 0
    have hz2 : ω w z = 0 := by simpa using congr_fun hz 1
    refine ⟨x0, w, z, hw, by rw [h1]; exact hw, hz1, hz2, ?_⟩
    intro hmem
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hmem
    rw [h1, h1] at hab
    have hb : b = 0 := by
      have := congrArg (fun u => ω x0 u) hab
      simp only [map_add, map_smul, hz1, hω x0, hw, smul_eq_mul] at this
      linear_combination this
    subst hb
    have ha : a = 0 := by
      have := congrArg (fun u => ω u w) hab
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hw, smul_eq_mul,
        zero_smul, add_zero, zero_apply] at this
      rw [skew_of_isAlt hω z w, hz2] at this
      simp at this
      linear_combination this
    subst ha
    simp at hab
    have : (2 : K) • z = 0 := by rw [two_smul]; simpa using hab.symm
    exact hz0 ((smul_eq_zero.mp this).resolve_left h2)

end CFSG.LeanEval.Ore.PSpGauss
