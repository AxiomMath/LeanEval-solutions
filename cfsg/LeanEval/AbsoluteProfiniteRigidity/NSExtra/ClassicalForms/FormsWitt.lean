module

public import Mathlib

/-!
# Classification of forms over finite fields and Witt's extension theorem

For a finite field `K` and a finite-dimensional `K`-space `V` we state (and partly prove):

* `alternating_equiv`: any two nondegenerate alternating forms are equivalent;
* `symmetric_two_classes`: nondegenerate symmetric forms (char `≠ 2`) fall into at most two classes
  (the discriminant square class);
* `hermitian_equiv`: any two nondegenerate hermitian forms are equivalent;
* `quadratic_two_classes`: quadratic forms with nondegenerate polar form fall into at most two
  classes (Witt index / Arf invariant);
* Witt's extension theorems `witt_extension_bilin`, `witt_extension_quad`, `witt_extension_herm`;
* orbit counts: the isometry group has at most `2 (n+1)²` orbits on subspaces
  (`subspaceOrbits_le_alt`, `subspaceOrbits_le_symm`).
-/

@[expose] public section

namespace RandomGeneration

open LinearMap

universe v

namespace FormsWitt

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- Two bilinear forms are equivalent if they differ by a linear automorphism of `V`. -/
def BilinEquiv (B B' : LinearMap.BilinForm K V) : Prop :=
  ∃ g : V ≃ₗ[K] V, ∀ x y, B' x y = B (g x) (g y)

/-- Two quadratic forms are equivalent if they differ by a linear automorphism of `V`. -/
def QuadEquiv (Q Q' : QuadraticForm K V) : Prop :=
  ∃ g : V ≃ₗ[K] V, ∀ x, Q' x = Q (g x)

section Alternating

/-- Expansion of an alternating form along a hyperbolic pair. -/
private theorem alt_pair_expand {B : LinearMap.BilinForm K V} (hA : B.IsAlt) {x y : V} (hxy : B x y = 1)
    {p p₂ : V} (hpx : B x p = 0) (hpy : B y p = 0) (hqx : B x p₂ = 0) (hqy : B y p₂ = 0)
    (a b a₂ b₂ : K) :
    B (a • x + b • y + p) (a₂ • x + b₂ • y + p₂) = a * b₂ - b * a₂ + B p p₂ := by
  have hyx : B y x = -1 := by rw [← hA.neg_eq x y, hxy]
  have hpx' : B p x = 0 := by rw [← hA.neg_eq x p, hpx]; simp
  have hpy' : B p y = 0 := by rw [← hA.neg_eq y p, hpy]; simp
  have hxx := hA.self_eq_zero x
  have hyy := hA.self_eq_zero y
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hxy, hyx,
    hpx, hpy, hpx', hpy', hqx, hqy, hxx, hyy]
  ring

/-- Induction step data: the complement of a hyperbolic pair. -/
private noncomputable def pairProj (B : LinearMap.BilinForm K V) (x y : V) : V →ₗ[K] K × K :=
  (B x).prod (B y)

private theorem pairProj_surj [Nontrivial K] {B : LinearMap.BilinForm K V} (hA : B.IsAlt) {x y : V}
    (hxy : B x y = 1) : Function.Surjective (pairProj B x y) := by
  have hyx : B y x = -1 := by rw [← hA.neg_eq x y, hxy]
  have hxx := hA.self_eq_zero x
  have hyy := hA.self_eq_zero y
  rintro ⟨s, t⟩
  refine ⟨s • y - t • x, ?_⟩
  simp [pairProj, hxy, hyx, hxx, hyy]

/-- The projection onto the orthogonal complement of a hyperbolic pair. -/
private noncomputable def pairPi {B : LinearMap.BilinForm K V} (hA : B.IsAlt) {x y : V}
    (hxy : B x y = 1) : V →ₗ[K] LinearMap.ker (pairProj B x y) :=
  LinearMap.codRestrict _ (LinearMap.id + (B y).smulRight x - (B x).smulRight y) (by
    intro v
    have hyx : B y x = -1 := by rw [← hA.neg_eq x y, hxy]
    have hxx := hA.self_eq_zero x
    have hyy := hA.self_eq_zero y
    simp [pairProj, hxy, hyx, hxx, hyy])

private theorem mem_pairProj_ker {B : LinearMap.BilinForm K V} {x y q : V} :
    q ∈ LinearMap.ker (pairProj B x y) ↔ B x q = 0 ∧ B y q = 0 := by
  simp [pairProj, Prod.ext_iff]

private theorem pairPi_coe {B : LinearMap.BilinForm K V} (hA : B.IsAlt) {x y : V}
    (hxy : B x y = 1) (v : V) :
    (pairPi hA hxy v : V) = v + B y v • x - B x v • y := by
  rfl

private theorem restrict_nondeg {B : LinearMap.BilinForm K V} (hB : B.Nondegenerate)
    (hA : B.IsAlt) {x y : V} (hxy : B x y = 1) :
    (B.restrict (LinearMap.ker (pairProj B x y))).Nondegenerate ∧
      (B.restrict (LinearMap.ker (pairProj B x y))).IsAlt := by
  have key : ∀ q : LinearMap.ker (pairProj B x y),
      (∀ q' : LinearMap.ker (pairProj B x y), B q q' = 0) → q = 0 := by
    intro q hq
    apply Subtype.ext
    apply hB.1
    intro w
    obtain ⟨hqx, hqy⟩ := mem_pairProj_ker.mp q.2
    have hqx' : B q x = 0 := by rw [← hA.neg_eq x q, hqx]; simp
    have hqy' : B q y = 0 := by rw [← hA.neg_eq y q, hqy]; simp
    have h := hq (pairPi hA hxy w)
    rw [pairPi_coe] at h
    simp only [map_add, map_sub, map_smul, hqx', hqy', smul_eq_mul, mul_zero, add_zero,
      sub_zero] at h
    simpa using h
  refine ⟨⟨fun q hq => key q hq, fun q hq => key q fun q' => ?_⟩, fun q => hA.self_eq_zero _⟩
  have h : B (q' : V) (q : V) = 0 := hq q'
  show B (q : V) (q' : V) = 0
  rw [← hA.neg_eq (q' : V) (q : V), h]; simp

private theorem exists_hyperbolic_pair [Nontrivial V] {B : LinearMap.BilinForm K V}
    (hB : B.Nondegenerate) : ∃ x y : V, B x y = 1 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  have : ∃ y, B x y ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (hB.1 x h)
  obtain ⟨y, hy⟩ := this
  exact ⟨x, (B x y)⁻¹ • y, by simp [hy]⟩

private theorem finrank_ker_pair [FiniteDimensional K V] {B : LinearMap.BilinForm K V}
    (hA : B.IsAlt) {x y : V} (hxy : B x y = 1) :
    Module.finrank K (LinearMap.ker (pairProj B x y)) + 2 = Module.finrank K V := by
  have h := LinearMap.finrank_range_add_finrank_ker (pairProj B x y)
  rw [LinearMap.range_eq_top.mpr (pairProj_surj hA hxy), finrank_top] at h
  simp at h
  omega

private theorem alt_isometry_aux : ∀ (n : ℕ) (V₁ V₂ : Type v) [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₁] [FiniteDimensional K V₂]
    (B : LinearMap.BilinForm K V₁) (B' : LinearMap.BilinForm K V₂),
    B.Nondegenerate → B'.Nondegenerate → B.IsAlt → B'.IsAlt →
    Module.finrank K V₁ = n → Module.finrank K V₂ = n →
    ∃ g : V₁ ≃ₗ[K] V₂, ∀ x y, B' (g x) (g y) = B x y := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V₁ V₂ _ _ _ _ _ _ B B' hB hB' hA hA' h1 h2
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have s1 : Subsingleton V₁ := Module.finrank_zero_iff.mp h1
    have s2 : Subsingleton V₂ := Module.finrank_zero_iff.mp h2
    refine ⟨LinearEquiv.ofBijective 0 ⟨fun a b _ => Subsingleton.elim a b,
      fun w => ⟨0, Subsingleton.elim _ _⟩⟩, fun x y => ?_⟩
    rw [Subsingleton.elim x 0, Subsingleton.elim y 0]
    simp
  · haveI : Nontrivial V₁ := Module.nontrivial_of_finrank_pos (h1 ▸ hn)
    haveI : Nontrivial V₂ := Module.nontrivial_of_finrank_pos (h2 ▸ hn)
    obtain ⟨x, y, hxy⟩ := exists_hyperbolic_pair hB
    obtain ⟨x', y', hxy'⟩ := exists_hyperbolic_pair hB'
    have k1 := finrank_ker_pair hA hxy
    have k2 := finrank_ker_pair hA' hxy'
    obtain ⟨hnd, hal⟩ := restrict_nondeg hB hA hxy
    obtain ⟨hnd', hal'⟩ := restrict_nondeg hB' hA' hxy'
    obtain ⟨φ, hφ⟩ := ih (Module.finrank K (LinearMap.ker (pairProj B x y))) (by omega) _ _
      (B.restrict _) (B'.restrict _) hnd hnd' hal hal' rfl (by omega)
    let g0 : V₁ →ₗ[K] V₂ := (-(B y)).smulRight x' + (B x).smulRight y' +
      (LinearMap.ker (pairProj B' x' y')).subtype ∘ₗ φ.toLinearMap ∘ₗ pairPi hA hxy
    have hiso : ∀ v w, B' (g0 v) (g0 w) = B v w := by
      intro v w
      have hv : v = (-B y v) • x + (B x v) • y + (pairPi hA hxy v : V₁) := by
        rw [pairPi_coe]; simp [sub_eq_add_neg]; abel
      have hw : w = (-B y w) • x + (B x w) • y + (pairPi hA hxy w : V₁) := by
        rw [pairPi_coe]; simp [sub_eq_add_neg]; abel
      have e1 : B v w = (-B y v) * (B x w) - (B x v) * (-B y w) +
          B (pairPi hA hxy v : V₁) (pairPi hA hxy w : V₁) := by
        rw [← alt_pair_expand hA hxy (mem_pairProj_ker.mp (pairPi hA hxy v).2).1
          (mem_pairProj_ker.mp (pairPi hA hxy v).2).2 (mem_pairProj_ker.mp (pairPi hA hxy w).2).1
          (mem_pairProj_ker.mp (pairPi hA hxy w).2).2]
        rw [← hv, ← hw]
      have e2 : B' (g0 v) (g0 w) = (-B y v) * (B x w) - (B x v) * (-B y w) +
          B' (φ (pairPi hA hxy v) : V₂) (φ (pairPi hA hxy w) : V₂) := by
        have := alt_pair_expand hA' hxy' (mem_pairProj_ker.mp (φ (pairPi hA hxy v)).2).1
          (mem_pairProj_ker.mp (φ (pairPi hA hxy v)).2).2
          (mem_pairProj_ker.mp (φ (pairPi hA hxy w)).2).1
          (mem_pairProj_ker.mp (φ (pairPi hA hxy w)).2).2 (-B y v) (B x v) (-B y w) (B x w)
        rw [← this]
        simp [g0, add_assoc]
      rw [e1, e2]
      have h3 : B' (φ (pairPi hA hxy v) : V₂) (φ (pairPi hA hxy w) : V₂) =
          B (pairPi hA hxy v : V₁) (pairPi hA hxy w : V₁) := hφ _ _
      rw [h3]
    have hinj : Function.Injective g0 := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      apply hB.1 v
      intro w
      rw [← hiso, hv]; simp
    have hsurj : Function.Surjective g0 :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (h1.trans h2.symm)).mp hinj
    exact ⟨LinearEquiv.ofBijective g0 ⟨hinj, hsurj⟩, hiso⟩

end Alternating

/-- Any two nondegenerate alternating forms on a finite-dimensional space over a field are
equivalent (symplectic basis). -/
theorem alternating_equiv [FiniteDimensional K V] {B B' : LinearMap.BilinForm K V}
    (hB : B.Nondegenerate) (hB' : B'.Nondegenerate) (hA : B.IsAlt) (hA' : B'.IsAlt) :
    BilinEquiv B B' := by
  obtain ⟨g, hg⟩ := alt_isometry_aux _ V V B' B hB' hB hA' hA rfl rfl
  exact ⟨g, fun x y => (hg x y).symm⟩

namespace Sym

section Diag

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The diagonal bilinear form with weights `a`, as a function. -/
def dq (a : ι → K) (x y : ι → K) : K := ∑ k, a k * x k * y k

/-- Diagonal forms `a` and `a'` are isometric. -/
def IsoD (a a' : ι → K) : Prop :=
  ∃ g : (ι → K) ≃ₗ[K] (ι → K), ∀ x y, dq a' x y = dq a (g x) (g y)

theorem IsoD.refl (a : ι → K) : IsoD a a := ⟨LinearEquiv.refl K _, fun _ _ => rfl⟩

theorem IsoD.symm {a a' : ι → K} (h : IsoD a a') : IsoD a' a := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g.symm, fun x y => ?_⟩
  rw [hg]; simp

theorem IsoD.trans {a a' a'' : ι → K} (h : IsoD a a') (h' : IsoD a' a'') : IsoD a a'' := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨g', hg'⟩ := h'
  exact ⟨g'.trans g, fun x y => by rw [hg', hg]; simp⟩

theorem isoD_of_linear {a a' : ι → K} (ha' : ∀ k, a' k ≠ 0) (g : (ι → K) →ₗ[K] (ι → K))
    (hg : ∀ x y, dq a' x y = dq a (g x) (g y)) : IsoD a a' := by
  have hinj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    funext k
    have := hg x (Pi.single k 1)
    rw [hx] at this
    have h0 : dq a (0 : ι → K) (g (Pi.single k 1)) = 0 := by simp [dq]
    rw [h0] at this
    have h1 : dq a' x (Pi.single k 1) = a' k * x k := by
      simp [dq, Pi.single_apply]
    rw [h1] at this
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (ha' k)
    · simpa using h
  have hsurj : Function.Surjective g := LinearMap.injective_iff_surjective.mp hinj
  exact ⟨LinearEquiv.ofBijective g ⟨hinj, hsurj⟩, hg⟩

theorem isoD_scale (a w : ι → K) (hw : ∀ k, w k ≠ 0) : IsoD a (fun k => w k ^ 2 * a k) := by
  refine ⟨LinearEquiv.piCongrRight (fun k => LinearEquiv.smulOfNeZero K K (w k) (hw k)),
    fun x y => ?_⟩
  simp only [dq]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [LinearEquiv.smulOfNeZero_apply]
  ring

theorem isoD_pair [Finite K] (h2 : (2 : K) ≠ 0) {a : ι → K} (ha : ∀ k, a k ≠ 0) {i j : ι}
    (hij : i ≠ j) :
    IsoD a (fun k => if k = j then a i * a j else if k = i then 1 else a k) := by
  classical
  haveI : Fintype K := Fintype.ofFinite K
  have hodd : Fintype.card K % 2 = 1 := by
    apply FiniteField.odd_card_of_char_ne_two
    intro h
    apply h2
    have := ringChar.Nat.cast_ringChar (R := K)
    rw [h] at this
    exact_mod_cast this
  obtain ⟨u, v, huv⟩ := FiniteField.exists_root_sum_quadratic
    (f := Polynomial.C (a i) * Polynomial.X ^ 2 - Polynomial.C 1)
    (g := Polynomial.C (a j) * Polynomial.X ^ 2)
    (by rw [Polynomial.degree_sub_C (by rw [Polynomial.degree_C_mul_X_pow 2 (ha i)]; decide),
        Polynomial.degree_C_mul_X_pow 2 (ha i)]; rfl)
    (by rw [Polynomial.degree_C_mul_X_pow 2 (ha j)]; rfl) hodd
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X] at huv
  have key : a i * u ^ 2 + a j * v ^ 2 = 1 := by linear_combination huv
  let g : (ι → K) →ₗ[K] (ι → K) := LinearMap.pi fun k =>
    if k = i then u • LinearMap.proj i + (a j * v) • LinearMap.proj j
    else if k = j then v • LinearMap.proj i - (a i * u) • LinearMap.proj j
    else LinearMap.proj k
  have hg : ∀ (x : ι → K) k, g x k = if k = i then u * x i + a j * v * x j
      else if k = j then v * x i - a i * u * x j else x k := by
    intro x k
    by_cases hki : k = i
    · simp [g, hki]
    · by_cases hkj : k = j
      · subst hkj
        simp [g, hki, hij.symm]
      · simp [g, hkj, hki]
  refine isoD_of_linear (fun k => ?_) g (fun x y => ?_)
  · by_cases hkj : k = j
    · simp [hkj, ha i, ha j]
    · by_cases hki : k = i
      · simp [hki, hkj, hij]
      · simp [hkj, hki, ha k]
  · simp only [dq]
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    rw [Fintype.sum_eq_add i j hij]
    · simp only [hg, if_pos, hij, hij.symm, if_false, if_true]
      linear_combination (-(x i * y i + a i * a j * x j * y j)) * key
    · intro k hk
      simp only [hg, hk.1, hk.2, if_false]
      simp
  

theorem prod_pair (a : ι → K) {i j : ι} (hij : i ≠ j) :
    ∏ k, (fun k => if k = j then a i * a j else if k = i then 1 else a k) k = ∏ k, a k := by
  have hj : j ∈ (Finset.univ.erase i) := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ hj,
    ← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ a hj]
  have : ∀ k ∈ (Finset.univ.erase i).erase j,
      (if k = j then a i * a j else if k = i then 1 else a k) = a k := by
    intro k hk
    have h1 := (Finset.mem_erase.mp hk).1
    have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp [h1, h2]
  rw [Finset.prod_congr rfl this]
  simp [hij, hij.symm]
  ring

theorem isoD_normal [Finite K] (h2 : (2 : K) ≠ 0) (i₀ : ι) :
    ∀ (S : Finset ι) (a : ι → K), (∀ k, a k ≠ 0) → (∀ k, k ≠ i₀ → k ∉ S → a k = 1) →
      IsoD a (fun k => if k = i₀ then ∏ l, a l else 1) := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro a ha h1
    have hp : ∏ l, a l = a i₀ :=
      Finset.prod_eq_single i₀ (fun b _ hb => h1 b hb (by simp)) (by simp)
    have : (fun k => if k = i₀ then ∏ l, a l else 1) = a := by
      funext k
      by_cases hk : k = i₀
      · subst hk; simp [hp]
      · simp [hk, h1 k hk (by simp)]
    rw [this]
    exact IsoD.refl a
  | insert j S hj ih =>
    intro a ha h1
    by_cases hj0 : j = i₀
    · subst hj0
      refine ih a ha fun k hk hkS => h1 k hk ?_
      simp [hk, hkS]
    · have hp := isoD_pair h2 ha hj0
      set a' : ι → K := fun k => if k = i₀ then a j * a i₀ else if k = j then 1 else a k with ha'
      have hne : ∀ k, a' k ≠ 0 := by
        intro k
        by_cases hk : k = i₀
        · simp [ha', hk, ha j, ha i₀]
        · by_cases hk' : k = j
          · simp [ha', hk, hk', hj0]
          · simp [ha', hk, hk', ha k]
      have h1' : ∀ k, k ≠ i₀ → k ∉ S → a' k = 1 := by
        intro k hk hkS
        by_cases hk' : k = j
        · simp [ha', hk, hk', hj0]
        · simp only [ha', if_neg hk, if_neg hk']
          exact h1 k hk (by simp [hk', hkS])
      have := ih a' hne h1'
      have hprod : ∏ l, a' l = ∏ l, a l := prod_pair a hj0
      rw [hprod] at this
      exact hp.trans this

end Diag

section Link

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem bilin_eq_dq {B : LinearMap.BilinForm K V} (ob : Module.Basis ι K V)
    (ho : ∀ i j, i ≠ j → B (ob i) (ob j) = 0) (x y : V) :
    B x y = dq (fun i => B (ob i) (ob i)) (ob.equivFun x) (ob.equivFun y) := by
  conv_lhs => rw [← ob.sum_equivFun x, ← ob.sum_equivFun y]
  simp only [dq, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp only [Module.Basis.equivFun_apply]; ring
  · intro j _ hji; rw [ho j i hji]; simp
  · simp

end Link

section Disc

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem det_change_basis (b₁ b₂ : Module.Basis ι K V) (B : LinearMap.BilinForm K V) :
    (LinearMap.BilinForm.toMatrix b₂ B).det =
      (b₁.toMatrix b₂).det ^ 2 * (LinearMap.BilinForm.toMatrix b₁ B).det := by
  rw [← LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b₁ b₂ B, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose]
  ring

theorem det_ortho {B : LinearMap.BilinForm K V} (ob : Module.Basis ι K V)
    (ho : ∀ i j, i ≠ j → B (ob i) (ob j) = 0) :
    (LinearMap.BilinForm.toMatrix ob B).det = ∏ i, B (ob i) (ob i) := by
  have : LinearMap.BilinForm.toMatrix ob B = Matrix.diagonal fun i => B (ob i) (ob i) := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h, ho i j h]
  rw [this, Matrix.det_diagonal]

theorem exists_ortho_basis [Finite K] (h2 : (2 : K) ≠ 0) (b : Module.Basis ι K V)
    {B : LinearMap.BilinForm K V} (s : B.IsSymm) :
    ∃ ob : Module.Basis ι K V, ∀ i j, i ≠ j → B (ob i) (ob j) = 0 := by
  haveI := Module.Finite.of_basis b
  haveI : Invertible (2 : K) := invertibleOfNonzero h2
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis (LinearMap.BilinForm.isSymm_iff.mp s)
  let e : Fin (Module.finrank K V) ≃ ι :=
    Fintype.equivOfCardEq (by simp [Module.finrank_eq_card_basis b])
  refine ⟨v.reindex e, fun i j hij => ?_⟩
  simp only [Module.Basis.reindex_apply]
  exact hv (fun h => hij (by simpa using h))

theorem ortho_weight_ne_zero {B : LinearMap.BilinForm K V} (hB : B.Nondegenerate)
    (ob : Module.Basis ι K V) (ho : ∀ i j, i ≠ j → B (ob i) (ob j) = 0) (i : ι) :
    B (ob i) (ob i) ≠ 0 := by
  intro h
  apply ob.ne_zero i
  apply hB.1
  intro w
  rw [← ob.sum_equivFun w]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hij : j = i
  · subst hij; simp [h]
  · simp [ho i j (Ne.symm hij)]

theorem det_eq_sq_mul [Finite K] (h2 : (2 : K) ≠ 0) (b : Module.Basis ι K V)
    {B : LinearMap.BilinForm K V} (hB : B.Nondegenerate) (s : B.IsSymm) :
    (LinearMap.BilinForm.toMatrix b B).det ≠ 0 := by
  obtain ⟨ob, ho⟩ := exists_ortho_basis h2 b s
  have h := det_change_basis ob b B
  rw [det_ortho ob ho] at h
  rw [h]
  refine mul_ne_zero (pow_ne_zero _ ?_) (Finset.prod_ne_zero_iff.mpr fun i _ =>
    ortho_weight_ne_zero hB ob ho i)
  have := ob.isUnit_det b
  rw [Module.Basis.det_apply] at this
  exact this.ne_zero

theorem sq_trichotomy [Finite K] (h2 : (2 : K) ≠ 0) {x y z : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (hz : z ≠ 0) :
    (∃ c, y = c ^ 2 * x) ∨ (∃ c, z = c ^ 2 * x) ∨ (∃ c, z = c ^ 2 * y) := by
  classical
  haveI : Fintype K := Fintype.ofFinite K
  have key : ∀ {x y : K}, x ≠ 0 → y ≠ 0 → quadraticChar K x = quadraticChar K y →
      ∃ c, y = c ^ 2 * x := by
    intro x y hx hy h
    have h1 : quadraticChar K (x * y) = 1 := by
      rw [map_mul, ← h]
      rcases quadraticChar_dichotomy hx with h | h <;> simp [h]
    obtain ⟨e, he⟩ := (quadraticChar_one_iff_isSquare (mul_ne_zero hx hy)).mp h1
    refine ⟨e / x, ?_⟩
    field_simp
    linear_combination he
  rcases quadraticChar_dichotomy hx with h1 | h1 <;> rcases quadraticChar_dichotomy hy with h2' | h2' <;>
    rcases quadraticChar_dichotomy hz with h3 | h3
  all_goals first
    | exact Or.inl (key hx hy (h1.trans h2'.symm))
    | exact Or.inr (Or.inl (key hx hz (h1.trans h3.symm)))
    | exact Or.inr (Or.inr (key hy hz (h2'.trans h3.symm)))

end Disc

theorem bilinEquiv_of_ortho [Finite K] (h2 : (2 : K) ≠ 0) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B B' : LinearMap.BilinForm K V} (ob ob' : Module.Basis ι K V)
    (ho : ∀ i j, i ≠ j → B (ob i) (ob j) = 0) (ho' : ∀ i j, i ≠ j → B' (ob' i) (ob' j) = 0)
    (hB : B.Nondegenerate) (hB' : B'.Nondegenerate) (w : K)
    (hw : ∏ i, B' (ob' i) (ob' i) = w ^ 2 * ∏ i, B (ob i) (ob i)) :
    BilinEquiv B B' := by
  have hne' : ∀ k, B' (ob' k) (ob' k) ≠ 0 := ortho_weight_ne_zero hB' ob' ho'
  have hne : ∀ k, B (ob k) (ob k) ≠ 0 := ortho_weight_ne_zero hB ob ho
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · have hx : ∀ x : V, x = 0 := fun x => by rw [← ob.sum_equivFun x]; simp
    exact ⟨LinearEquiv.refl K V, fun x y => by simp [hx x, hx y]⟩
  have hw0 : w ≠ 0 := by
    rintro rfl
    have : ∏ i, B' (ob' i) (ob' i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hne' i
    exact this (by simpa using hw)
  set P := ∏ i, B (ob i) (ob i)
  set P' := ∏ i, B' (ob' i) (ob' i)
  have I1 := isoD_normal h2 i₀ Finset.univ (fun i => B (ob i) (ob i)) hne (by simp)
  have I2 := isoD_normal h2 i₀ Finset.univ (fun i => B' (ob' i) (ob' i)) hne' (by simp)
  have hs := isoD_scale (fun k : ι => if k = i₀ then P else 1)
    (fun k => if k = i₀ then w else 1) (fun k => by by_cases h : k = i₀ <;> simp [h, hw0])
  have heq : (fun k : ι => (if k = i₀ then w else 1) ^ 2 * (if k = i₀ then P else 1)) =
      fun k => if k = i₀ then P' else 1 := by
    funext k; by_cases h : k = i₀ <;> simp [h, hw]
  rw [heq] at hs
  obtain ⟨g, hg⟩ := I1.trans (hs.trans I2.symm)
  refine ⟨ob'.equivFun.trans (g.trans ob.equivFun.symm), fun x y => ?_⟩
  rw [bilin_eq_dq ob' ho', bilin_eq_dq ob ho]
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, hg]

end Sym

/-- Discriminant criterion: nondegenerate symmetric forms are equivalent iff their Gram
determinants (in any bases) differ by a square. -/
theorem symmetric_equiv_iff_disc [Finite K] (h2 : (2 : K) ≠ 0) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b b' : Module.Basis ι K V) {B B' : LinearMap.BilinForm K V}
    (h : B.Nondegenerate) (h' : B'.Nondegenerate) (s : B.IsSymm) (s' : B'.IsSymm) :
    BilinEquiv B B' ↔ ∃ c : K, (LinearMap.BilinForm.toMatrix b' B').det = c ^ 2 * (LinearMap.BilinForm.toMatrix b B).det := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨(b.toMatrix (b'.map g)).det, ?_⟩
    rw [← Sym.det_change_basis b (b'.map g) B]
    congr 1
    ext i j
    simp [LinearMap.BilinForm.toMatrix_apply, hg]
  · rintro ⟨c, hc⟩
    obtain ⟨ob, ho⟩ := Sym.exists_ortho_basis h2 b s
    obtain ⟨ob', ho'⟩ := Sym.exists_ortho_basis h2 b' s'
    have e1 := Sym.det_change_basis ob b B
    have e2 := Sym.det_change_basis ob' b' B'
    rw [Sym.det_ortho ob ho] at e1
    rw [Sym.det_ortho ob' ho'] at e2
    have hp : (ob.toMatrix b).det ≠ 0 := by
      have := ob.isUnit_det b
      rw [Module.Basis.det_apply] at this
      exact this.ne_zero
    have hp' : (ob'.toMatrix b').det ≠ 0 := by
      have := ob'.isUnit_det b'
      rw [Module.Basis.det_apply] at this
      exact this.ne_zero
    refine Sym.bilinEquiv_of_ortho h2 ob ob' ho ho' h h'
      (c * (ob.toMatrix b).det / (ob'.toMatrix b').det) ?_
    rw [e1, e2] at hc
    field_simp
    linear_combination hc

/-- Nondegenerate symmetric forms over a finite field of odd characteristic fall into at most two
equivalence classes: among any three, two are equivalent. -/
theorem symmetric_two_classes [Finite K] [FiniteDimensional K V] (h2 : (2 : K) ≠ 0)
    {B₁ B₂ B₃ : LinearMap.BilinForm K V} (h₁ : B₁.Nondegenerate) (h₂ : B₂.Nondegenerate)
    (h₃ : B₃.Nondegenerate) (s₁ : B₁.IsSymm) (s₂ : B₂.IsSymm) (s₃ : B₃.IsSymm) :
    BilinEquiv B₁ B₂ ∨ BilinEquiv B₁ B₃ ∨ BilinEquiv B₂ B₃ := by
  classical
  let b := Module.finBasis K V
  have d1 := Sym.det_eq_sq_mul h2 b h₁ s₁
  have d2 := Sym.det_eq_sq_mul h2 b h₂ s₂
  have d3 := Sym.det_eq_sq_mul h2 b h₃ s₃
  rcases Sym.sq_trichotomy h2 d1 d2 d3 with ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨c, hc⟩
  · exact Or.inl ((symmetric_equiv_iff_disc h2 b b h₁ h₂ s₁ s₂).mpr ⟨c, hc⟩)
  · exact Or.inr (Or.inl ((symmetric_equiv_iff_disc h2 b b h₁ h₃ s₁ s₃).mpr ⟨c, hc⟩))
  · exact Or.inr (Or.inr ((symmetric_equiv_iff_disc h2 b b h₂ h₃ s₂ s₃).mpr ⟨c, hc⟩))

namespace Sym

section Char2

universe w

theorem exists_mul_self [Finite K] (h2 : (2 : K) = 0) (a : K) : ∃ r, r * r = a := by
  have hinj : Function.Injective fun x : K => x * x := by
    intro x y h
    have h : x * x = y * y := h
    have h' : (x - y) * (x - y) = 0 := by linear_combination h + (y * y - x * y) * h2
    exact sub_eq_zero.mp (mul_self_eq_zero.mp h')
  exact Finite.injective_iff_surjective.mp hinj a

/-- In characteristic `2`, a nondegenerate symmetric non-alternating form has a vector `u` with
`B u u ≠ 0` whose orthogonal complement is again non-alternating (or zero). -/
theorem exists_good_vector [FiniteDimensional K V] (h2 : (2 : K) = 0)
    {B : LinearMap.BilinForm K V} (hB : B.Nondegenerate) (s : B.IsSymm) (hna : ¬ B.IsAlt) :
    ∃ u : V, B u u ≠ 0 ∧
      (¬ (B.restrict (B.orthogonal (K ∙ u))).IsAlt ∨ B.orthogonal (K ∙ u) = ⊥) := by
  have hna' : ∃ v, B v v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hna hcon
  obtain ⟨v, hv⟩ := hna'
  by_cases hW : B.orthogonal (K ∙ v) = ⊥
  · exact ⟨v, hv, Or.inr hW⟩
  by_cases hA : (B.restrict (B.orthogonal (K ∙ v))).IsAlt
  swap
  · exact ⟨v, hv, Or.inl hA⟩
  have hR := LinearMap.BilinForm.restrict_nondegenerate_orthogonal_spanSingleton B hB s.isRefl hv
  obtain ⟨x₀, hx₀, hx₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  have hex : ∃ y : B.orthogonal (K ∙ v), B x₀ y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have := hR.1 ⟨x₀, hx₀⟩ hcon
    exact hx₀ne (by simpa using congrArg Subtype.val this)
  obtain ⟨y, hy⟩ := hex
  have hyW : (y : V) ∈ B.orthogonal (K ∙ v) := y.2
  set c := B x₀ y with hc
  set x := c⁻¹ • x₀ with hxdef
  have hxW : x ∈ B.orthogonal (K ∙ v) := Submodule.smul_mem _ _ hx₀
  have hxy : B x y = 1 := by
    rw [hxdef, map_smul, LinearMap.smul_apply, smul_eq_mul, ← hc]
    exact inv_mul_cancel₀ hy
  have hxx : B x x = 0 := (hA ⟨x, hxW⟩ : B x x = 0)
  have hyy : B y y = 0 := (hA y : B y y = 0)
  have hvx : B v x = 0 := LinearMap.BilinForm.mem_orthogonal_iff.mp hxW v (Submodule.mem_span_singleton_self v)
  have hvy : B v y = 0 := LinearMap.BilinForm.mem_orthogonal_iff.mp hyW v (Submodule.mem_span_singleton_self v)
  have hxv : B x v = 0 := by rw [s.eq]; exact hvx
  have hyv : B y v = 0 := by rw [s.eq]; exact hvy
  have huu : B (v + x) (v + x) = B v v := by
    simp only [map_add, LinearMap.add_apply]; rw [hvx, hxv, hxx]; ring
  refine ⟨v + x, by rw [huu]; exact hv, Or.inl ?_⟩
  set w := v + B v v • y with hwdef
  have hwmem : w ∈ B.orthogonal (K ∙ (v + x)) := by
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro n hn
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hn
    show B (t • (v + x)) w = 0
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    have : B (v + x) w = 0 := by
      rw [hwdef]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hvy,
        hxv, hxy]
      linear_combination (B v v) * h2
    rw [this, mul_zero]
  have hww : B w w = B v v := by
    rw [hwdef]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hvy,
      hyv, hyy]
    ring
  intro hall
  have := (hall ⟨w, hwmem⟩ : B w w = 0)
  exact hv (hww ▸ this)

theorem exists_ortho_basis_aux (h2 : (2 : K) = 0) (n : ℕ) :
    ∀ {V : Type w} [AddCommGroup V] [Module K V] [FiniteDimensional K V],
      Module.finrank K V = n → ∀ {B : LinearMap.BilinForm K V}, B.Nondegenerate → B.IsSymm →
      ¬ B.IsAlt → ∃ (ι : Type) (ob : Module.Basis ι K V), ∀ i j, i ≠ j → B (ob i) (ob j) = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ _ hn B hB s hna
  obtain ⟨u, hu, hcase⟩ := exists_good_vector h2 hB s hna
  have hu0 : u ≠ 0 := fun h => hu (by simp [h])
  have hc : IsCompl (K ∙ u) (B.orthogonal (K ∙ u)) :=
    LinearMap.BilinForm.isCompl_span_singleton_orthogonal hu
  obtain ⟨ι', ob', hob'⟩ : ∃ (ι' : Type) (ob' : Module.Basis ι' K (B.orthogonal (K ∙ u))),
      ∀ i j, i ≠ j → B (ob' i) (ob' j) = 0 := by
    rcases hcase with h | h
    · have hlt : Module.finrank K (B.orthogonal (K ∙ u)) < n := by
        rw [← hn]
        apply Submodule.finrank_lt
        intro htop
        have : u ∈ B.orthogonal (K ∙ u) := htop ▸ Submodule.mem_top
        exact hu ((LinearMap.BilinForm.mem_orthogonal_iff.mp this) u
          (Submodule.mem_span_singleton_self u))
      obtain ⟨ι', ob', ho⟩ := ih _ hlt rfl
        (LinearMap.BilinForm.restrict_nondegenerate_orthogonal_spanSingleton B hB s.isRefl hu)
        (s.restrict _) h
      exact ⟨ι', ob', fun i j hij => ho i j hij⟩
    · haveI : Subsingleton (B.orthogonal (K ∙ u)) := Submodule.subsingleton_iff_eq_bot.mpr h
      exact ⟨PEmpty, Module.Basis.empty _, fun i => i.elim⟩
  let ob := (((Module.Basis.singleton Unit K).map
    (LinearEquiv.toSpanNonzeroSingleton K V u hu0)).prod ob').map
    (Submodule.prodEquivOfIsCompl _ _ hc)
  have hl : ∀ i, ob (Sum.inl i) = u := by
    intro i; simp [ob, Submodule.coe_prodEquivOfIsCompl']
  have hr : ∀ j, ob (Sum.inr j) = (ob' j : V) := by
    intro j; simp [ob, Submodule.coe_prodEquivOfIsCompl']
  have horth : ∀ j, B u (ob' j) = 0 := fun j =>
    LinearMap.BilinForm.mem_orthogonal_iff.mp (ob' j).2 u (Submodule.mem_span_singleton_self u)
  refine ⟨Unit ⊕ ι', ob, ?_⟩
  intro i j hij
  rcases i with i | i <;> rcases j with j | j
  · exact absurd (by rw [Subsingleton.elim i j]) hij
  · rw [hl, hr]; exact horth j
  · rw [hl, hr, s.eq]; exact horth i
  · rw [hr, hr]; exact hob' i j (fun h => hij (by rw [h]))

/-- Over a finite field of characteristic `2`, a nondegenerate symmetric non-alternating form
has an orthogonal basis. -/
theorem exists_ortho_basis_char2 [FiniteDimensional K V] (h2 : (2 : K) = 0)
    {B : LinearMap.BilinForm K V} (hB : B.Nondegenerate) (s : B.IsSymm) (hna : ¬ B.IsAlt) :
    ∃ (ι : Type) (ob : Module.Basis ι K V), ∀ i j, i ≠ j → B (ob i) (ob j) = 0 :=
  exists_ortho_basis_aux h2 _ rfl hB s hna

theorem exists_unit_basis [Finite K] [FiniteDimensional K V] (h2 : (2 : K) = 0)
    {B : LinearMap.BilinForm K V} (hB : B.Nondegenerate) {ι : Type} [DecidableEq ι] (ob : Module.Basis ι K V)
    (ho : ∀ i j, i ≠ j → B (ob i) (ob j) = 0) :
    ∃ ob' : Module.Basis ι K V, ∀ i j, B (ob' i) (ob' j) = if i = j then 1 else 0 := by
  classical
  haveI : Finite ι := Module.Finite.finite_basis ob
  haveI : Fintype ι := Fintype.ofFinite ι
  have hne := ortho_weight_ne_zero hB ob ho
  choose w hw using fun i => exists_mul_self h2 (B (ob i) (ob i))
  have hw0 : ∀ i, w i ≠ 0 := fun i h => hne i (by rw [← hw i, h]; ring)
  refine ⟨ob.unitsSMul (fun i => Units.mk0 (w i)⁻¹ (inv_ne_zero (hw0 i))), fun i j => ?_⟩
  simp only [Module.Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0, map_smul, LinearMap.smul_apply,
    smul_eq_mul]
  by_cases h : i = j
  · subst h
    simp only [if_true, ← hw i]
    field_simp [hw0 i]
  · simp [h, ho i j h]

theorem bilinEquiv_nonalt [Finite K] [FiniteDimensional K V] (h2 : (2 : K) = 0)
    {B₁ B₂ : LinearMap.BilinForm K V} (h₁ : B₁.Nondegenerate) (h₂ : B₂.Nondegenerate)
    (s₁ : B₁.IsSymm) (s₂ : B₂.IsSymm) (n₁ : ¬ B₁.IsAlt) (n₂ : ¬ B₂.IsAlt) :
    BilinEquiv B₁ B₂ := by
  classical
  obtain ⟨ι₁, ob₁, ho₁⟩ := exists_ortho_basis_char2 h2 h₁ s₁ n₁
  obtain ⟨ι₂, ob₂, ho₂⟩ := exists_ortho_basis_char2 h2 h₂ s₂ n₂
  obtain ⟨u₁, hu₁⟩ := exists_unit_basis h2 h₁ ob₁ ho₁
  obtain ⟨u₂, hu₂⟩ := exists_unit_basis h2 h₂ ob₂ ho₂
  haveI : Finite ι₁ := Module.Finite.finite_basis u₁
  haveI : Finite ι₂ := Module.Finite.finite_basis u₂
  haveI : Fintype ι₁ := Fintype.ofFinite ι₁
  haveI : Fintype ι₂ := Fintype.ofFinite ι₂
  have e : ι₂ ≃ ι₁ := Fintype.equivOfCardEq
    (by rw [← Module.finrank_eq_card_basis u₁, ← Module.finrank_eq_card_basis u₂])
  let u₁' := u₁.reindex e.symm
  have gram : ∀ {B : LinearMap.BilinForm K V} {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K V),
      (∀ i j, B (b i) (b j) = if i = j then 1 else 0) → ∀ x y,
      B x y = ∑ k, b.equivFun x k * b.equivFun y k := by
    intro B ι _ _ b hb x y
    rw [bilin_eq_dq b (fun i j hij => by rw [hb]; simp [hij])]
    simp [dq, hb]
  have hg : ∀ x, u₁'.equivFun ((u₂.equivFun.trans u₁'.equivFun.symm) x) = u₂.equivFun x :=
    fun x => by rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  refine ⟨u₂.equivFun.trans u₁'.equivFun.symm, fun x y => ?_⟩
  rw [gram u₂ hu₂, gram u₁' (by intro i j; simp [u₁', hu₁]), hg x, hg y]

end Char2

end Sym

/-- Nondegenerate symmetric forms over a finite field of characteristic `2` fall into at most two
equivalence classes (alternating, and non-alternating): among any three, two are equivalent. -/
theorem symmetric_two_classes_char2 [Finite K] [FiniteDimensional K V] (h2 : (2 : K) = 0)
    {B₁ B₂ B₃ : LinearMap.BilinForm K V} (h₁ : B₁.Nondegenerate) (h₂ : B₂.Nondegenerate)
    (h₃ : B₃.Nondegenerate) (s₁ : B₁.IsSymm) (s₂ : B₂.IsSymm) (s₃ : B₃.IsSymm) :
    BilinEquiv B₁ B₂ ∨ BilinEquiv B₁ B₃ ∨ BilinEquiv B₂ B₃ := by
  have key : ∀ {A A' : LinearMap.BilinForm K V}, A.Nondegenerate → A'.Nondegenerate →
      A.IsSymm → A'.IsSymm → (A.IsAlt ↔ A'.IsAlt) → BilinEquiv A A' := by
    intro A A' hA hA' sA sA' hiff
    by_cases a : A.IsAlt
    · exact alternating_equiv hA hA' a (hiff.mp a)
    · exact Sym.bilinEquiv_nonalt h2 hA hA' sA sA' a (fun h => a (hiff.mpr h))
  by_cases a1 : B₁.IsAlt <;> by_cases a2 : B₂.IsAlt <;> by_cases a3 : B₃.IsAlt <;>
  first
    | exact Or.inl (key h₁ h₂ s₁ s₂ (by tauto))
    | exact Or.inr (Or.inl (key h₁ h₃ s₁ s₃ (by tauto)))
    | exact Or.inr (Or.inr (key h₂ h₃ s₂ s₃ (by tauto)))

section Hermitian

/-- In a finite field with a nontrivial involution `σ`, every `σ`-fixed element is a norm
`a * σ a`. -/
private theorem exists_norm_eq {L : Type*} [Field L] [Finite L] (σ : L ≃+* L)
    (hσ : ∀ x, σ (σ x) = x) (hne : σ ≠ RingEquiv.refl L) (c : L) (hc : σ c = c) :
    ∃ a : L, a * σ a = c := by
  classical
  let σ' : RingAut L := σ
  let H : Subgroup (RingAut L) := Subgroup.zpowers σ'
  haveI : Finite (RingAut L) := Finite.of_injective (fun f : RingAut L => (f : L → L))
    DFunLike.coe_injective
  haveI : Fintype H := Fintype.ofFinite H
  have hord : orderOf σ' = 2 := by
    apply orderOf_eq_prime
    · ext x; simpa [σ', pow_two] using hσ x
    · exact hne
  have hcard : Fintype.card H = 2 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, hord]
  let F := FixedPoints.subfield H L
  have hfin : Module.finrank F L = 2 := by
    rw [FixedPoints.finrank_eq_card H L, hcard]
  haveI : IsGalois F L := IsGalois.of_fixed_field L H
  haveI : FiniteDimensional F L := Module.finite_of_finrank_pos (by omega)
  have hF : ∀ a : F, σ (a : L) = a := by
    intro a
    have := a.2 ⟨σ', Subgroup.mem_zpowers _⟩
    exact this
  let τ : L ≃ₐ[F] L := { σ with commutes' := fun a => hF a }
  have hτ : τ ≠ 1 := by
    intro h
    apply hne
    ext x
    exact congrArg (fun f : L ≃ₐ[F] L => f x) h
  have hcardG : Nat.card (L ≃ₐ[F] L) = 2 := by
    rw [IsGalois.card_aut_eq_finrank, hfin]
  have huniv : (Finset.univ : Finset (L ≃ₐ[F] L)) = {1, τ} := by
    symm
    apply Finset.eq_univ_of_card
    rw [Finset.card_pair hτ.symm, ← Nat.card_eq_fintype_card, hcardG]
  have hinv : σ'⁻¹ = σ' := by
    rw [inv_eq_iff_mul_eq_one]; ext x; simpa [σ', pow_two] using hσ x
  have hz : ∀ n : ℤ, (σ' ^ n) c = c := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih => rw [zpow_add_one]; simpa [σ', hc] using ih
    | pred k ih => rw [zpow_sub_one, hinv]; simpa [σ', hc] using ih
  have hcF : c ∈ F := fun g => by
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp g.2
    show (g : RingAut L) c = c
    rw [← hn]
    exact hz n
  obtain ⟨a, ha⟩ := FiniteField.norm_surjective F L ⟨c, hcF⟩
  refine ⟨a, ?_⟩
  have := Algebra.norm_eq_prod_automorphisms F a
  rw [ha, huniv, Finset.prod_pair hτ.symm] at this
  exact this.symm

variable (σ : K ≃+* K)

/-- A nondegenerate hermitian form on a nontrivial space has a non-isotropic vector. -/
theorem herm_exists_self_ne_zero [Nontrivial V] (hne : σ ≠ RingEquiv.refl K)
    {B : V →ₗ[K] V →ₛₗ[(σ : K →+* K)] K} (hB : B.Nondegenerate)
    (hh : ∀ x y, B y x = σ (B x y)) : ∃ v, B v v ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  apply hx
  apply hB.1 x
  intro y
  have h1 := h (x + y)
  have hxx := h x
  have hyy := h y
  have ha : ∃ a : K, σ a ≠ a := by
    by_contra hc
    push Not at hc
    exact hne (RingEquiv.ext hc)
  obtain ⟨a, ha⟩ := ha
  have h2 := h (x + a • y)
  simp only [map_add, map_smul, map_smulₛₗ, LinearMap.add_apply, LinearMap.smul_apply, hxx, hyy,
    smul_eq_mul, mul_zero, RingHom.coe_coe] at h1 h2
  rw [hh x y] at h1
  rw [hh x y] at h2
  have e1 : σ (B x y) = - B x y := by linear_combination h1
  rw [e1] at h2
  have : (σ a - a) * B x y = 0 := by linear_combination h2
  rcases mul_eq_zero.mp this with h3 | h3
  · exact absurd (sub_eq_zero.mp h3) ha
  · exact h3

/-- A nondegenerate hermitian form over a finite field has a vector of norm `1`. -/
private theorem herm_exists_one [Finite K] [Nontrivial V] (hσ : ∀ x, σ (σ x) = x)
    (hne : σ ≠ RingEquiv.refl K)
    {B : V →ₗ[K] V →ₛₗ[(σ : K →+* K)] K} (hB : B.Nondegenerate)
    (hh : ∀ x y, B y x = σ (B x y)) : ∃ x, B x x = 1 := by
  obtain ⟨v, hv⟩ := herm_exists_self_ne_zero σ hne hB hh
  have hfix : σ (B v v)⁻¹ = (B v v)⁻¹ := by
    rw [map_inv₀, ← hh v v]
  obtain ⟨a, ha⟩ := exists_norm_eq σ hσ hne _ hfix
  refine ⟨a • v, ?_⟩
  simp only [map_smul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, RingHom.coe_coe]
  calc σ a * (a * B v v) = (a * σ a) * B v v := by ring
    _ = 1 := by rw [ha]; exact inv_mul_cancel₀ hv

/-- The linear functional `v ↦ B v x`. -/
private def hl (B : V →ₗ[K] V →ₛₗ[(σ : K →+* K)] K) (x : V) : V →ₗ[K] K where
  toFun v := B v x
  map_add' a b := by simp
  map_smul' c v := by simp

private theorem hl_apply (B : V →ₗ[K] V →ₛₗ[(σ : K →+* K)] K) (x v : V) : hl σ B x v = B v x :=
  rfl

private theorem hl_surj {B : V →ₗ[K] V →ₛₗ[(σ : K →+* K)] K} {x : V} (hx : B x x = 1) :
    Function.Surjective (hl σ B x) := fun c => ⟨c • x, by simp [hl_apply, hx]⟩

private theorem hl_pi_mem {B : V →ₗ[K] V →ₛₗ[(σ : K →+* K)] K} {x : V} (hx : B x x = 1) (v : V) :
    ((LinearMap.id : V →ₗ[K] V) - (hl σ B x).smulRight x) v ∈ LinearMap.ker (hl σ B x) := by
  simp [LinearMap.mem_ker, hl_apply, hx]

/-- Projection onto the orthogonal complement of `x`. -/
private noncomputable def hpi {B : V →ₗ[K] V →ₛₗ[(σ : K →+* K)] K} {x : V} (hx : B x x = 1) :
    V →ₗ[K] LinearMap.ker (hl σ B x) :=
  LinearMap.codRestrict _ ((LinearMap.id : V →ₗ[K] V) - (hl σ B x).smulRight x) (hl_pi_mem σ hx)

private theorem hpi_coe {B : V →ₗ[K] V →ₛₗ[(σ : K →+* K)] K} {x : V} (hx : B x x = 1) (v : V) :
    (hpi σ hx v : V) = v - B v x • x := rfl

/-- Restriction of a hermitian form to the orthogonal complement of `x`. -/
private noncomputable def hres (B : V →ₗ[K] V →ₛₗ[(σ : K →+* K)] K) (x : V) :
    LinearMap.ker (hl σ B x) →ₗ[K] LinearMap.ker (hl σ B x) →ₛₗ[(σ : K →+* K)] K :=
  LinearMap.mk₂'ₛₗ (RingHom.id K) (σ : K →+* K) (fun u v => B u v)
    (fun a b c => by simp) (fun a b c => by simp) (fun a b c => by simp) (fun a b c => by simp)

private theorem hres_apply (B : V →ₗ[K] V →ₛₗ[(σ : K →+* K)] K) (x : V)
    (u v : LinearMap.ker (hl σ B x)) : hres σ B x u v = B u v := rfl

private theorem herm_expand {B : V →ₗ[K] V →ₛₗ[(σ : K →+* K)] K} (hh : ∀ x y, B y x = σ (B x y))
    {x : V} (hx : B x x = 1) {p q : V} (hp : B p x = 0) (hq : B q x = 0) (a b : K) :
    B (a • x + p) (b • x + q) = a * σ b + B p q := by
  have hp' : B x p = 0 := by rw [hh p x, hp]; simp
  have hq' : B x q = 0 := by rw [hh q x, hq]; simp
  simp only [map_add, map_smul, map_smulₛₗ, LinearMap.add_apply, LinearMap.smul_apply, hx, hp',
    hq', hp, hq, smul_eq_mul, RingHom.coe_coe]
  ring

private theorem hres_nondeg {B : V →ₗ[K] V →ₛₗ[(σ : K →+* K)] K} (hB : B.Nondegenerate)
    (hh : ∀ x y, B y x = σ (B x y)) {x : V} (hx : B x x = 1) :
    (hres σ B x).Nondegenerate := by
  have key : ∀ q : LinearMap.ker (hl σ B x),
      (∀ q' : LinearMap.ker (hl σ B x), hres σ B x q q' = 0) → q = 0 := by
    intro q hq
    apply Subtype.ext
    apply hB.1
    intro w
    have hqx : B (q : V) x = 0 := q.2
    have h := hq (hpi σ hx w)
    rw [hres_apply, hpi_coe] at h
    have hqx' : B x (q : V) = 0 := by rw [hh q x, hqx]; simp
    simp only [map_sub, map_smulₛₗ, hqx, hqx', smul_eq_mul, mul_zero, sub_zero, RingHom.coe_coe] at h
    exact h
  refine ⟨fun q hq => key q hq, fun q hq => key q fun q' => ?_⟩
  have h : hres σ B x q' q = 0 := hq q'
  rw [hres_apply] at h ⊢
  rw [hh, h]; simp

private theorem hl_finrank [FiniteDimensional K V] {B : V →ₗ[K] V →ₛₗ[(σ : K →+* K)] K} {x : V}
    (hx : B x x = 1) :
    Module.finrank K (LinearMap.ker (hl σ B x)) + 1 = Module.finrank K V := by
  have h := LinearMap.finrank_range_add_finrank_ker (hl σ B x)
  rw [LinearMap.range_eq_top.mpr (hl_surj σ hx), finrank_top] at h
  simp at h
  omega

private theorem herm_isometry_aux [Finite K] (hσ : ∀ x, σ (σ x) = x) (hne : σ ≠ RingEquiv.refl K) :
    ∀ (n : ℕ) (V₁ V₂ : Type v) [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₁] [FiniteDimensional K V₂]
    (B : V₁ →ₗ[K] V₁ →ₛₗ[(σ : K →+* K)] K) (B' : V₂ →ₗ[K] V₂ →ₛₗ[(σ : K →+* K)] K),
    B.Nondegenerate → B'.Nondegenerate → (∀ x y, B y x = σ (B x y)) →
    (∀ x y, B' y x = σ (B' x y)) →
    Module.finrank K V₁ = n → Module.finrank K V₂ = n →
    ∃ g : V₁ ≃ₗ[K] V₂, ∀ x y, B' (g x) (g y) = B x y := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V₁ V₂ _ _ _ _ _ _ B B' hB hB' hh hh' h1 h2
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have s1 : Subsingleton V₁ := Module.finrank_zero_iff.mp h1
    have s2 : Subsingleton V₂ := Module.finrank_zero_iff.mp h2
    refine ⟨LinearEquiv.ofBijective 0 ⟨fun a b _ => Subsingleton.elim a b,
      fun w => ⟨0, Subsingleton.elim _ _⟩⟩, fun x y => ?_⟩
    rw [Subsingleton.elim x 0, Subsingleton.elim y 0]
    simp
  · haveI : Nontrivial V₁ := Module.nontrivial_of_finrank_pos (h1 ▸ hn)
    haveI : Nontrivial V₂ := Module.nontrivial_of_finrank_pos (h2 ▸ hn)
    obtain ⟨x, hx⟩ := herm_exists_one σ hσ hne hB hh
    obtain ⟨x', hx'⟩ := herm_exists_one σ hσ hne hB' hh'
    have k1 := hl_finrank σ hx
    have k2 := hl_finrank σ hx'
    obtain ⟨φ, hφ⟩ := ih (Module.finrank K (LinearMap.ker (hl σ B x))) (by omega) _ _
      (hres σ B x) (hres σ B' x') (hres_nondeg σ hB hh hx) (hres_nondeg σ hB' hh' hx')
      (fun u v => by rw [hres_apply, hh]; rfl) (fun u v => by rw [hres_apply, hh']; rfl)
      rfl (by omega)
    let g0 : V₁ →ₗ[K] V₂ := (hl σ B x).smulRight x' +
      (LinearMap.ker (hl σ B' x')).subtype ∘ₗ φ.toLinearMap ∘ₗ hpi σ hx
    have hdec : ∀ v : V₁, v = (hl σ B x v) • x + (hpi σ hx v : V₁) := by
      intro v; rw [hpi_coe]; simp [hl_apply]
    have hker : ∀ v : V₁, B (hpi σ hx v : V₁) x = 0 := fun v => (hpi σ hx v).2
    have hiso : ∀ v w, B' (g0 v) (g0 w) = B v w := by
      intro v w
      have e1 : B v w = hl σ B x v * σ (hl σ B x w) + B (hpi σ hx v : V₁) (hpi σ hx w : V₁) := by
        conv_lhs => rw [hdec v, hdec w]
        exact herm_expand σ hh hx (hker v) (hker w) _ _
      have e2 : B' (g0 v) (g0 w) = hl σ B x v * σ (hl σ B x w) +
          B' (φ (hpi σ hx v) : V₂) (φ (hpi σ hx w) : V₂) := by
        have := herm_expand σ hh' hx' (φ (hpi σ hx v)).2 (φ (hpi σ hx w)).2 (hl σ B x v)
          (hl σ B x w)
        rw [← this]
        simp [g0]
      rw [e1, e2]
      have h3 : B' (φ (hpi σ hx v) : V₂) (φ (hpi σ hx w) : V₂) =
          B (hpi σ hx v : V₁) (hpi σ hx w : V₁) := hφ _ _
      rw [h3]
    have hinj : Function.Injective g0 := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      apply hB.1 v
      intro w
      rw [← hiso, hv]; simp
    have hsurj : Function.Surjective g0 :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (h1.trans h2.symm)).mp hinj
    exact ⟨LinearEquiv.ofBijective g0 ⟨hinj, hsurj⟩, hiso⟩

end Hermitian

/-- Any two nondegenerate hermitian forms (for the involution `σ ≠ id` of a finite field) on a
finite-dimensional space are equivalent. -/
theorem hermitian_equiv [Finite K] [FiniteDimensional K V] (σ : K ≃+* K) (hσ : ∀ x, σ (σ x) = x)
    (hne : σ ≠ RingEquiv.refl K)
    {B B' : V →ₗ[K] V →ₛₗ[(σ : K →+* K)] K} (hB : B.Nondegenerate) (hB' : B'.Nondegenerate)
    (hh : ∀ x y, B y x = σ (B x y)) (hh' : ∀ x y, B' y x = σ (B' x y)) :
    ∃ g : V ≃ₗ[K] V, ∀ x y, B' x y = B (g x) (g y) := by
  obtain ⟨g, hg⟩ := herm_isometry_aux σ hσ hne _ V V B' B hB' hB hh' hh rfl rfl
  exact ⟨g, fun x y => (hg x y).symm⟩

section QuadChar2

private theorem q_pair_expand {Q : QuadraticForm K V} {x y p : V} (hxy : Q.polarBilin x y = 1)
    (hpx : Q.polarBilin x p = 0) (hpy : Q.polarBilin y p = 0) (a b : K) :
    Q (a • x + b • y + p) = a ^ 2 * Q x + b ^ 2 * Q y + a * b + Q p := by
  simp only [QuadraticMap.polarBilin_apply_apply] at hxy hpx hpy
  rw [QuadraticMap.map_add Q (a • x + b • y) p, QuadraticMap.map_add Q (a • x) (b • y), QuadraticMap.map_smul,
    QuadraticMap.map_smul]
  simp only [QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left,
    QuadraticMap.polar_smul_right, hxy, hpx, hpy, smul_eq_mul]
  ring

private theorem q_polarBilin_isAlt (h2 : (2 : K) = 0) (Q : QuadraticForm K V) :
    LinearMap.BilinForm.IsAlt Q.polarBilin := by
  intro x
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, nsmul_eq_mul]
  simp [h2]

/-- The restriction of `Q` to the complement of a hyperbolic pair. -/
private noncomputable def restrQ (Q : QuadraticForm K V) (x y : V) :
    QuadraticForm K (LinearMap.ker (pairProj Q.polarBilin x y)) :=
  Q.comp (LinearMap.ker (pairProj Q.polarBilin x y)).subtype

private theorem restrQ_nondeg (h2 : (2 : K) = 0) {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) {x y : V} (hxy : Q.polarBilin x y = 1) :
    (restrQ Q x y).polarBilin.Nondegenerate := by
  have : (restrQ Q x y).polarBilin =
      LinearMap.BilinForm.restrict Q.polarBilin (LinearMap.ker (pairProj Q.polarBilin x y)) := by
    ext p q
    simp only [restrQ, QuadraticMap.polarBilin_apply_apply, LinearMap.BilinForm.restrict_apply]
    rfl
  rw [this]
  exact (restrict_nondeg hQ (q_polarBilin_isAlt h2 Q) hxy).1

private theorem q_glue [FiniteDimensional K V] {W : Type v} [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (h2 : (2 : K) = 0) {Q₁ : QuadraticForm K V} {Q₂ : QuadraticForm K W}
    (hQ₁ : Q₁.polarBilin.Nondegenerate) (hQ₂ : Q₂.polarBilin.Nondegenerate)
    {x y : V} {x' y' : W} (hxy : Q₁.polarBilin x y = 1) (hxy' : Q₂.polarBilin x' y' = 1)
    (hx : Q₁ x = Q₂ x') (hy : Q₁ y = Q₂ y')
    (φ : LinearMap.ker (pairProj Q₁.polarBilin x y) ≃ₗ[K]
      LinearMap.ker (pairProj Q₂.polarBilin x' y'))
    (hφ : ∀ p, Q₂ (φ p : W) = Q₁ (p : V)) :
    ∃ g : V ≃ₗ[K] W, ∀ v, Q₂ (g v) = Q₁ v := by
  have hA := q_polarBilin_isAlt h2 Q₁
  have hA' := q_polarBilin_isAlt h2 Q₂
  have k1 := finrank_ker_pair hA hxy
  have k2 := finrank_ker_pair hA' hxy'
  have hdim : Module.finrank K V = Module.finrank K W := by
    have := LinearEquiv.finrank_eq φ
    omega
  let g0 : V →ₗ[K] W := (-(Q₁.polarBilin y)).smulRight x' + (Q₁.polarBilin x).smulRight y' +
      (LinearMap.ker (pairProj Q₂.polarBilin x' y')).subtype ∘ₗ φ.toLinearMap ∘ₗ pairPi hA hxy
  have hiso : ∀ v, Q₂ (g0 v) = Q₁ v := by
    intro v
    have hv : v = (-Q₁.polarBilin y v) • x + (Q₁.polarBilin x v) • y +
        (pairPi hA hxy v : V) := by
      rw [pairPi_coe]; simp [sub_eq_add_neg]; abel
    have hg : g0 v = (-Q₁.polarBilin y v) • x' + (Q₁.polarBilin x v) • y' +
        (φ (pairPi hA hxy v) : W) := by
      simp [g0, add_assoc]
    have hm := mem_pairProj_ker.mp (pairPi hA hxy v).2
    have hm' := mem_pairProj_ker.mp (φ (pairPi hA hxy v)).2
    have e1 := q_pair_expand hxy hm.1 hm.2 (-Q₁.polarBilin y v) (Q₁.polarBilin x v)
    have e2 := q_pair_expand hxy' hm'.1 hm'.2 (-Q₁.polarBilin y v) (Q₁.polarBilin x v)
    rw [← hv] at e1
    rw [hg, e2, e1, ← hx, ← hy, hφ]
  have hpol : ∀ v w, Q₂.polarBilin (g0 v) (g0 w) = Q₁.polarBilin v w := by
    intro v w
    simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, ← map_add, hiso]
  have hinj : Function.Injective g0 := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    apply hQ₁.1 v
    intro w
    rw [← hpol, hv]; simp
  have hsurj : Function.Surjective g0 :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
  exact ⟨LinearEquiv.ofBijective g0 ⟨hinj, hsurj⟩, hiso⟩

private theorem artin_schreier_coset [Finite K] (h2 : (2 : K) = 0) (c₁ c₂ : K)
    (h₁ : ∀ k : K, k ^ 2 + k ≠ c₁) (h₂ : ∀ k : K, k ^ 2 + k ≠ c₂) :
    ∃ k : K, k ^ 2 + k = c₁ + c₂ := by
  let wp : K →+ K :=
    { toFun := fun k => k ^ 2 + k
      map_zero' := by simp
      map_add' := by
        intro a b
        have : (a + b) ^ 2 = a ^ 2 + b ^ 2 := by rw [add_sq]; simp [h2]
        simp only [this]; abel }
  have hker : (wp.ker : Set K) = {0, 1} := by
    ext k
    simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, Set.mem_insert_iff, Set.mem_singleton_iff]
    show k ^ 2 + k = 0 ↔ _
    have : k ^ 2 + k = k * (k + 1) := by ring
    rw [this, mul_eq_zero]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · right; linear_combination h - h2
    · rintro (h | h)
      · exact Or.inl h
      · right; rw [h]; linear_combination h2
  have hkc : Nat.card wp.ker = 2 := by
    have h : Nat.card (wp.ker : Set K) = 2 := by
      rw [Nat.card_coe_set_eq, hker, Set.ncard_pair zero_ne_one]
    exact h
  have hmul := AddSubgroup.card_ker_mul_card_range wp
  rw [hkc] at hmul
  let S : Set K := (wp.range : Set K)
  let T : Set K := (fun s => c₁ + s) '' S
  have hS : S.ncard * 2 = Nat.card K := by
    have : S.ncard = Nat.card wp.range := (Nat.card_coe_set_eq S).symm
    omega
  have hT : T.ncard = S.ncard := Set.ncard_image_of_injective _ (add_right_injective c₁)
  have hdis : Disjoint S T := by
    rw [Set.disjoint_left]
    rintro s hs ⟨s', hs', rfl⟩
    have : c₁ ∈ wp.range := by
      have := wp.range.sub_mem hs hs'
      simpa using this
    obtain ⟨k, hk⟩ := this
    exact h₁ k hk
  have hfin : (S ∪ T).Finite := Set.toFinite _
  have hU : S ∪ T = Set.univ := by
    apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _) _ Set.finite_univ
    rw [Set.ncard_union_eq hdis (Set.toFinite _) (Set.toFinite _), hT, Set.ncard_univ]
    omega
  have hc : c₂ ∈ S ∪ T := by rw [hU]; trivial
  rcases hc with hc | ⟨s, ⟨k, hk⟩, hs⟩
  · obtain ⟨k, hk⟩ := hc
    exact absurd hk (h₂ k)
  · refine ⟨k, ?_⟩
    have hk' : k ^ 2 + k = s := hk
    simp only at hs
    linear_combination hk' + hs + (-c₁) * h2

private theorem q_exists_isotropic [Finite K] [FiniteDimensional K V] (h2 : (2 : K) = 0)
    {Q : QuadraticForm K V} (hQ : Q.polarBilin.Nondegenerate) (hn : 3 ≤ Module.finrank K V) :
    ∃ v : V, v ≠ 0 ∧ Q v = 0 := by
  haveI : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).2 h2
  haveI : Nontrivial V := Module.nontrivial_of_finrank_pos (R := K) (M := V) (by omega)
  obtain ⟨x, hx0⟩ := exists_ne (0 : V)
  by_cases hx : Q x = 0
  · exact ⟨x, hx0, hx⟩
  have hker : 2 ≤ Module.finrank K (LinearMap.ker (Q.polarBilin x)) := by
    have h := LinearMap.finrank_range_add_finrank_ker (Q.polarBilin x)
    have h1 : Module.finrank K (LinearMap.range (Q.polarBilin x)) ≤ 1 := by
      simpa using Submodule.finrank_le (LinearMap.range (Q.polarBilin x))
    omega
  have : ∃ z, Q.polarBilin x z = 0 ∧ z ∉ Submodule.span K {x} := by
    by_contra hcon
    push Not at hcon
    have hle : LinearMap.ker (Q.polarBilin x) ≤ Submodule.span K {x} := fun z hz => hcon z hz
    have := Submodule.finrank_mono hle
    rw [finrank_span_singleton hx0] at this
    omega
  obtain ⟨z, hz, hzx⟩ := this
  obtain ⟨r, hr⟩ := FiniteField.isSquare_of_char_two (ringChar.eq K 2) (Q z / Q x)
  refine ⟨r • x + z, ?_, ?_⟩
  · intro h
    apply hzx
    have : z = -(r • x) := eq_neg_of_add_eq_zero_right h
    rw [this]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x))
  · rw [QuadraticMap.map_add Q, QuadraticMap.map_smul, QuadraticMap.polar_smul_left]
    have hz' : QuadraticMap.polar Q x z = 0 := by simpa using hz
    rw [hz']
    have : r * r * Q x = Q z := by rw [← hr]; field_simp
    simp only [smul_eq_mul]
    linear_combination this + (Q z) * h2

private theorem q_hyperbolic_pair (h2 : (2 : K) = 0) {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) {v : V} (hv0 : v ≠ 0) (hv : Q v = 0) :
    ∃ x y : V, Q x = 0 ∧ Q y = 0 ∧ Q.polarBilin x y = 1 := by
  have : ∃ w, Q.polarBilin v w ≠ 0 := by
    by_contra h
    push Not at h
    exact hv0 (hQ.1 v h)
  obtain ⟨w, hw⟩ := this
  obtain ⟨y1, h1⟩ : ∃ y1, Q.polarBilin v y1 = 1 :=
    ⟨(Q.polarBilin v w)⁻¹ • w, by rw [map_smul, smul_eq_mul]; exact inv_mul_cancel₀ hw⟩
  have hvv : Q.polarBilin v v = 0 := q_polarBilin_isAlt h2 Q v
  refine ⟨v, y1 + Q y1 • v, hv, ?_, ?_⟩
  · have h1' : QuadraticMap.polar Q y1 v = 1 := by
      rw [QuadraticMap.polar_comm]; simpa using h1
    rw [QuadraticMap.map_add Q, QuadraticMap.map_smul, QuadraticMap.polar_smul_right, h1', hv]
    simp only [smul_eq_mul]
    linear_combination (Q y1) * h2
  · rw [map_add, map_smul, h1, hvv]; simp

/-- Data of a nondegenerate form: either a hyperbolic pair, or an anisotropic form. -/
private theorem q_plane_data (h2 : (2 : K) = 0) [Finite K] {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) [Nontrivial V] :
    (∃ x y : V, Q x = 0 ∧ Q y = 0 ∧ Q.polarBilin x y = 1) ∨
    (∃ e f : V, Q.polarBilin e f = 1 ∧ Q e = 1 ∧ ∀ k : K, k ^ 2 + k ≠ Q f) := by
  haveI : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).2 h2
  by_cases hiso : ∃ v : V, v ≠ 0 ∧ Q v = 0
  · obtain ⟨v, hv0, hv⟩ := hiso
    exact Or.inl (q_hyperbolic_pair h2 hQ hv0 hv)
  right
  push Not at hiso
  obtain ⟨v, hv0⟩ := exists_ne (0 : V)
  have hQv := hiso v hv0
  obtain ⟨r, hr⟩ := FiniteField.isSquare_of_char_two (ringChar.eq K 2) (Q v)⁻¹
  obtain ⟨e, he0, hQe⟩ : ∃ e : V, e ≠ 0 ∧ Q e = 1 := by
    have hQe : Q (r • v) = 1 := by
      rw [QuadraticMap.map_smul, smul_eq_mul, ← hr]; exact inv_mul_cancel₀ hQv
    refine ⟨r • v, ?_, hQe⟩
    intro h; rw [h] at hQe; simp at hQe
  have : ∃ w, Q.polarBilin e w ≠ 0 := by
    by_contra h
    push Not at h
    exact he0 (hQ.1 e h)
  obtain ⟨w, hw⟩ := this
  obtain ⟨f, h1⟩ : ∃ f, Q.polarBilin e f = 1 :=
    ⟨(Q.polarBilin e w)⁻¹ • w, by rw [map_smul, smul_eq_mul]; exact inv_mul_cancel₀ hw⟩
  have hee : Q.polarBilin e e = 0 := q_polarBilin_isAlt h2 Q e
  refine ⟨e, f, h1, hQe, fun k hk => ?_⟩
  have hu : f + k • e ≠ 0 := by
    intro h
    have : Q.polarBilin e (f + k • e) = 1 := by rw [map_add, map_smul, h1, hee]; simp
    rw [h] at this; simp at this
  apply hiso _ hu
  have h1' : QuadraticMap.polar Q f e = 1 := by
    rw [QuadraticMap.polar_comm]; simpa using h1
  rw [QuadraticMap.map_add Q, QuadraticMap.map_smul, QuadraticMap.polar_smul_right, h1', hQe]
  simp only [smul_eq_mul]
  linear_combination hk + (Q f) * h2

private theorem q_plane_iso [FiniteDimensional K V] {W : Type v} [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (h2 : (2 : K) = 0) {Q₁ : QuadraticForm K V} {Q₂ : QuadraticForm K W}
    (hQ₁ : Q₁.polarBilin.Nondegenerate) (hQ₂ : Q₂.polarBilin.Nondegenerate)
    (d₁ : Module.finrank K V = 2) (d₂ : Module.finrank K W = 2)
    {x y : V} {x' y' : W} (hxy : Q₁.polarBilin x y = 1) (hxy' : Q₂.polarBilin x' y' = 1)
    (hx : Q₁ x = Q₂ x') (hy : Q₁ y = Q₂ y') :
    ∃ g : V ≃ₗ[K] W, ∀ v, Q₂ (g v) = Q₁ v := by
  have k1 := finrank_ker_pair (q_polarBilin_isAlt h2 Q₁) hxy
  have k2 := finrank_ker_pair (q_polarBilin_isAlt h2 Q₂) hxy'
  have z1 : Module.finrank K (LinearMap.ker (pairProj Q₁.polarBilin x y)) = 0 := by omega
  have z2 : Module.finrank K (LinearMap.ker (pairProj Q₂.polarBilin x' y')) = 0 := by omega
  haveI s1 : Subsingleton (LinearMap.ker (pairProj Q₁.polarBilin x y)) :=
    Module.finrank_zero_iff.mp z1
  haveI s2 : Subsingleton (LinearMap.ker (pairProj Q₂.polarBilin x' y')) :=
    Module.finrank_zero_iff.mp z2
  refine q_glue h2 hQ₁ hQ₂ hxy hxy' hx hy
    (LinearEquiv.ofBijective 0 ⟨fun a b _ => Subsingleton.elim a b,
      fun w => ⟨0, Subsingleton.elim _ _⟩⟩) (fun p => ?_)
  rw [Subsingleton.elim p 0]
  simp

private theorem q_plane_aa [Finite K] [FiniteDimensional K V] {W : Type v} [AddCommGroup W]
    [Module K W] [FiniteDimensional K W] (h2 : (2 : K) = 0)
    {Q₁ : QuadraticForm K V} {Q₂ : QuadraticForm K W}
    (hQ₁ : Q₁.polarBilin.Nondegenerate) (hQ₂ : Q₂.polarBilin.Nondegenerate)
    (d₁ : Module.finrank K V = 2) (d₂ : Module.finrank K W = 2)
    (a₁ : ∃ e f : V, Q₁.polarBilin e f = 1 ∧ Q₁ e = 1 ∧ ∀ k : K, k ^ 2 + k ≠ Q₁ f)
    (a₂ : ∃ e f : W, Q₂.polarBilin e f = 1 ∧ Q₂ e = 1 ∧ ∀ k : K, k ^ 2 + k ≠ Q₂ f) :
    ∃ g : V ≃ₗ[K] W, ∀ v, Q₂ (g v) = Q₁ v := by
  obtain ⟨e, f, hef, he, hf⟩ := a₁
  obtain ⟨e', f', hef', he', hf'⟩ := a₂
  obtain ⟨k, hk⟩ := artin_schreier_coset h2 _ _ hf hf'
  have hee' : Q₂.polarBilin e' e' = 0 := q_polarBilin_isAlt h2 Q₂ e'
  refine q_plane_iso h2 hQ₁ hQ₂ d₁ d₂ (y' := f' + k • e') hef ?_ (he.trans he'.symm) ?_
  · rw [map_add, map_smul, hef', hee']; simp
  · have h1' : QuadraticMap.polar Q₂ f' e' = 1 := by
      rw [QuadraticMap.polar_comm]; simpa using hef'
    rw [QuadraticMap.map_add Q₂, QuadraticMap.map_smul, QuadraticMap.polar_smul_right, h1', he']
    simp only [smul_eq_mul]
    linear_combination (-1 : K) * hk + (-(Q₂ f')) * h2

private theorem q_classes_aux [Finite K] (h2 : (2 : K) = 0) : ∀ (n : ℕ) (V₁ V₂ V₃ : Type v)
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂] [AddCommGroup V₃]
    [Module K V₃] [FiniteDimensional K V₁] [FiniteDimensional K V₂] [FiniteDimensional K V₃]
    (Q₁ : QuadraticForm K V₁) (Q₂ : QuadraticForm K V₂) (Q₃ : QuadraticForm K V₃),
    Q₁.polarBilin.Nondegenerate → Q₂.polarBilin.Nondegenerate → Q₃.polarBilin.Nondegenerate →
    Module.finrank K V₁ = n → Module.finrank K V₂ = n → Module.finrank K V₃ = n →
    (∃ g : V₁ ≃ₗ[K] V₂, ∀ v, Q₂ (g v) = Q₁ v) ∨ (∃ g : V₁ ≃ₗ[K] V₃, ∀ v, Q₃ (g v) = Q₁ v) ∨
      (∃ g : V₂ ≃ₗ[K] V₃, ∀ v, Q₃ (g v) = Q₂ v) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V₁ V₂ V₃ _ _ _ _ _ _ _ _ _ Q₁ Q₂ Q₃ h₁ h₂ h₃ e₁ e₂ e₃
  by_cases hn0 : n = 0
  · subst hn0
    have s1 : Subsingleton V₁ := Module.finrank_zero_iff.mp e₁
    have s2 : Subsingleton V₂ := Module.finrank_zero_iff.mp e₂
    refine Or.inl ⟨LinearEquiv.ofBijective 0 ⟨fun a b _ => Subsingleton.elim a b,
      fun w => ⟨0, Subsingleton.elim _ _⟩⟩, fun v => ?_⟩
    rw [Subsingleton.elim v 0]
    simp
  by_cases hn1 : n = 1
  · subst hn1
    exfalso
    haveI : Nontrivial V₁ := Module.nontrivial_of_finrank_pos (R := K) (M := V₁) (by omega)
    obtain ⟨x, hx0⟩ := exists_ne (0 : V₁)
    have hall := (finrank_eq_one_iff_of_nonzero' x hx0).mp e₁
    apply hx0
    apply h₁.1 x
    intro y
    obtain ⟨c, rfl⟩ := hall y
    rw [map_smul, q_polarBilin_isAlt h2 Q₁ x]; simp
  by_cases hn2 : n = 2
  · subst hn2
    haveI : Nontrivial V₁ := Module.nontrivial_of_finrank_pos (R := K) (M := V₁) (by omega)
    haveI : Nontrivial V₂ := Module.nontrivial_of_finrank_pos (R := K) (M := V₂) (by omega)
    haveI : Nontrivial V₃ := Module.nontrivial_of_finrank_pos (R := K) (M := V₃) (by omega)
    have hh : ∀ {V W : Type v} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
        [FiniteDimensional K V] [FiniteDimensional K W] {Q : QuadraticForm K V}
        {Q' : QuadraticForm K W}, Q.polarBilin.Nondegenerate → Q'.polarBilin.Nondegenerate →
        Module.finrank K V = 2 → Module.finrank K W = 2 →
        (∃ x y : V, Q x = 0 ∧ Q y = 0 ∧ Q.polarBilin x y = 1) →
        (∃ x y : W, Q' x = 0 ∧ Q' y = 0 ∧ Q'.polarBilin x y = 1) →
        ∃ g : V ≃ₗ[K] W, ∀ v, Q' (g v) = Q v := by
      intro V W _ _ _ _ _ _ Q Q' hQ hQ' d d' ⟨x, y, hx, hy, hxy⟩ ⟨x', y', hx', hy', hxy'⟩
      exact q_plane_iso h2 hQ hQ' d d' hxy hxy' (hx.trans hx'.symm) (hy.trans hy'.symm)
    rcases q_plane_data h2 h₁ with d₁ | d₁ <;> rcases q_plane_data h2 h₂ with d₂ | d₂ <;>
      rcases q_plane_data h2 h₃ with d₃ | d₃
    · exact Or.inl (hh h₁ h₂ e₁ e₂ d₁ d₂)
    · exact Or.inl (hh h₁ h₂ e₁ e₂ d₁ d₂)
    · exact Or.inr (Or.inl (hh h₁ h₃ e₁ e₃ d₁ d₃))
    · exact Or.inr (Or.inr (q_plane_aa h2 h₂ h₃ e₂ e₃ d₂ d₃))
    · exact Or.inr (Or.inr (hh h₂ h₃ e₂ e₃ d₂ d₃))
    · exact Or.inr (Or.inl (q_plane_aa h2 h₁ h₃ e₁ e₃ d₁ d₃))
    · exact Or.inl (q_plane_aa h2 h₁ h₂ e₁ e₂ d₁ d₂)
    · exact Or.inl (q_plane_aa h2 h₁ h₂ e₁ e₂ d₁ d₂)
  have hn3 : 3 ≤ n := by omega
  have split : ∀ {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      {Q : QuadraticForm K V}, Q.polarBilin.Nondegenerate → Module.finrank K V = n →
      ∃ x y : V, Q x = 0 ∧ Q y = 0 ∧ Q.polarBilin x y = 1 := by
    intro V _ _ _ Q hQ e
    obtain ⟨v, hv0, hv⟩ := q_exists_isotropic h2 hQ (by omega)
    exact q_hyperbolic_pair h2 hQ hv0 hv
  obtain ⟨x₁, y₁, hx₁, hy₁, hxy₁⟩ := split h₁ e₁
  obtain ⟨x₂, y₂, hx₂, hy₂, hxy₂⟩ := split h₂ e₂
  obtain ⟨x₃, y₃, hx₃, hy₃, hxy₃⟩ := split h₃ e₃
  have kd₁ := finrank_ker_pair (q_polarBilin_isAlt h2 Q₁) hxy₁
  have kd₂ := finrank_ker_pair (q_polarBilin_isAlt h2 Q₂) hxy₂
  have kd₃ := finrank_ker_pair (q_polarBilin_isAlt h2 Q₃) hxy₃
  rcases ih (n - 2) (by omega) _ _ _ (restrQ Q₁ x₁ y₁) (restrQ Q₂ x₂ y₂) (restrQ Q₃ x₃ y₃)
    (restrQ_nondeg h2 h₁ hxy₁) (restrQ_nondeg h2 h₂ hxy₂) (restrQ_nondeg h2 h₃ hxy₃)
    (by omega) (by omega) (by omega) with ⟨φ, hφ⟩ | ⟨φ, hφ⟩ | ⟨φ, hφ⟩
  · exact Or.inl (q_glue h2 h₁ h₂ hxy₁ hxy₂ (hx₁.trans hx₂.symm) (hy₁.trans hy₂.symm) φ hφ)
  · exact Or.inr (Or.inl
      (q_glue h2 h₁ h₃ hxy₁ hxy₃ (hx₁.trans hx₃.symm) (hy₁.trans hy₃.symm) φ hφ))
  · exact Or.inr (Or.inr
      (q_glue h2 h₂ h₃ hxy₂ hxy₃ (hx₂.trans hx₃.symm) (hy₂.trans hy₃.symm) φ hφ))

private theorem q_odd_equiv (h2 : (2 : K) ≠ 0) {Q Q' : QuadraticForm K V}
    (h : BilinEquiv Q.polarBilin Q'.polarBilin) : QuadEquiv Q Q' := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g, fun x => ?_⟩
  have := hg x x
  simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, nsmul_eq_mul] at this
  simpa [h2] using this

private theorem q_polarBilin_isSymm (Q : QuadraticForm K V) :
    LinearMap.BilinForm.IsSymm Q.polarBilin :=
  ⟨fun x y => by simp [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm Q x y]⟩

end QuadChar2

/-- Quadratic forms over a finite field whose polar form is nondegenerate fall into at most two
equivalence classes (any characteristic): among any three, two are equivalent. -/
theorem quadratic_two_classes [Finite K] [FiniteDimensional K V] {Q₁ Q₂ Q₃ : QuadraticForm K V}
    (h₁ : Q₁.polarBilin.Nondegenerate) (h₂ : Q₂.polarBilin.Nondegenerate)
    (h₃ : Q₃.polarBilin.Nondegenerate) :
    QuadEquiv Q₁ Q₂ ∨ QuadEquiv Q₁ Q₃ ∨ QuadEquiv Q₂ Q₃ := by
  by_cases h2 : (2 : K) = 0
  · have key : ∀ {Q Q' : QuadraticForm K V}, (∃ g : V ≃ₗ[K] V, ∀ v, Q' (g v) = Q v) →
        QuadEquiv Q Q' := by
      rintro Q Q' ⟨g, hg⟩
      exact ⟨g.symm, fun x => by simpa using hg (g.symm x)⟩
    rcases q_classes_aux h2 _ V V V Q₁ Q₂ Q₃ h₁ h₂ h₃ rfl rfl rfl with h | h | h
    · exact Or.inl (key h)
    · exact Or.inr (Or.inl (key h))
    · exact Or.inr (Or.inr (key h))
  · rcases symmetric_two_classes h2 h₁ h₂ h₃ (q_polarBilin_isSymm Q₁) (q_polarBilin_isSymm Q₂)
      (q_polarBilin_isSymm Q₃) with h | h | h
    · exact Or.inl (q_odd_equiv h2 h)
    · exact Or.inr (Or.inl (q_odd_equiv h2 h))
    · exact Or.inr (Or.inr (q_odd_equiv h2 h))

section WittAux

/-- The forms for which we prove Witt's theorem: alternating, or symmetric in odd characteristic. -/
private def WittGood (B : LinearMap.BilinForm K V) : Prop :=
  B.IsAlt ∨ (B.IsSymm ∧ (2 : K) ≠ 0)

private theorem WittGood.cases {B : LinearMap.BilinForm K V} (h : WittGood B) :
    (B.IsAlt ∧ ∀ a b, B b a = - B a b) ∨ ((2 : K) ≠ 0 ∧ ∀ a b, B b a = B a b) := by
  rcases h with hA | ⟨hS, h2⟩
  · exact Or.inl ⟨hA, fun a b => (hA.neg_eq a b).symm⟩
  · exact Or.inr ⟨h2, fun a b => ((LinearMap.BilinForm.isSymm_def.mp hS) a b).symm⟩

private theorem WittGood.isRefl {B : LinearMap.BilinForm K V} (h : WittGood B) : B.IsRefl := by
  rcases h.cases with ⟨hA, hs⟩ | ⟨h2, hs⟩
  · intro a b hab
    rw [hs, hab]; simp
  · intro a b hab
    rw [hs, hab]

/-- One extension step of Witt's theorem across a radical vector of the domain. -/
private theorem witt_extend_step [FiniteDimensional K V] {B : LinearMap.BilinForm K V}
    (hB : B.Nondegenerate) (hG : WittGood B) (U : Submodule K V) (F : V →ₗ[K] V)
    (hiso : ∀ y ∈ U, ∀ y' ∈ U, B (F y) (F y') = B y y')
    (hinj : ∀ y ∈ U, F y = 0 → y = 0)
    (u : V) (hu : u ∈ U) (hu0 : u ≠ 0) (hrad : ∀ y ∈ U, B u y = 0) :
    ∃ (U' : Submodule K V) (F' : V →ₗ[K] V), U < U' ∧ (∀ y ∈ U, F' y = F y) ∧
      (∀ y ∈ U', ∀ y' ∈ U', B (F' y) (F' y') = B y y') ∧ (∀ y ∈ U', F' y = 0 → y = 0) := by
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, B u x₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hu0 (hB.1 u h)
  set x : V := (B u x₀)⁻¹ • x₀ with hxdef
  have hx : B u x = 1 := by simp [hxdef, hx₀]
  have hker : LinearMap.ker (F.domRestrict U) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro y hy
    apply Subtype.ext
    exact hinj y y.2 (by simpa using hy)
  obtain ⟨h, hh⟩ := LinearMap.exists_leftInverse_of_injective (F.domRestrict U) hker
  let lam : V →ₗ[K] K := (B x) ∘ₗ U.subtype ∘ₗ h
  set x₁ : V := (B.toDual hB).symm lam with hx₁def
  have hx₁ : ∀ w, B x₁ w = B x (h w) := by
    intro w
    have := LinearMap.congr_fun ((B.toDual hB).apply_symm_apply lam) w
    rw [LinearMap.BilinForm.toDual_def] at this
    exact this
  have hx₁U : ∀ y ∈ U, B x₁ (F y) = B x y := by
    intro y hy
    rw [hx₁]
    have := congrArg (fun t : U →ₗ[K] U => (t ⟨y, hy⟩ : V)) hh
    simp at this
    rw [this]
  obtain ⟨ε, hsw, hεc⟩ : ∃ ε : K, (∀ a b, B b a = ε * B a b) ∧
      (ε = -1 ∧ B.IsAlt ∨ ε = 1 ∧ (2 : K) ≠ 0) := by
    rcases hG.cases with ⟨hA, hs⟩ | ⟨h2, hs⟩
    · exact ⟨-1, by simpa using hs, Or.inl ⟨rfl, hA⟩⟩
    · exact ⟨1, by simpa using hs, Or.inr ⟨rfl, h2⟩⟩
  have hx₁U' : ∀ y ∈ U, B (F y) x₁ = B y x := by
    intro y hy
    rw [hsw x₁ (F y), hx₁U y hy]
    exact (hsw x y).symm
  have hBFu : B (F u) (F u) = 0 := by rw [hiso u hu u hu]; exact hrad u hu
  have hxu : B x u = ε := by rw [hsw u x, hx]; simp
  have e1 : B x₁ (F u) = ε := by rw [hx₁U u hu, hxu]
  have e2 : B (F u) x₁ = 1 := by rw [hx₁U' u hu, hx]
  have expand : ∀ c : K, B (x₁ + c • F u) (x₁ + c • F u) = B x₁ x₁ + c * (ε + 1) := by
    intro c
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, e1, e2,
      hBFu]
    ring
  obtain ⟨c, hc⟩ : ∃ c : K, B (x₁ + c • F u) (x₁ + c • F u) = B x x := by
    rcases hεc with ⟨_, hA⟩ | ⟨rfl, h2⟩
    · exact ⟨0, by simp [hA.self_eq_zero]⟩
    · refine ⟨(B x x - B x₁ x₁) / 2, ?_⟩
      rw [expand]
      field_simp
      ring
  set x₂ : V := x₁ + c • F u with hx₂def
  have hx₂U : ∀ y ∈ U, B (F y) x₂ = B y x := by
    intro y hy
    have hyu : B y u = 0 := by rw [hsw u y, hrad y hy]; simp
    rw [hx₂def, map_add, map_smul, hx₁U' y hy, hiso y hy u hu, hyu]
    simp
  have hx₂U' : ∀ y ∈ U, B x₂ (F y) = B x y := by
    intro y hy
    rw [hsw (F y) x₂, hx₂U y hy]
    exact (hsw y x).symm
  have hx₂x₂ : B x₂ x₂ = B x x := hc
  have hFx : B (F u) x₂ = 1 := by rw [hx₂U u hu, hx]
  let F' : V →ₗ[K] V := F + (B u).smulRight (x₂ - F x)
  have hF'U : ∀ y ∈ U, F' y = F y := by
    intro y hy
    simp [F', hrad y hy]
  have hF'x : F' x = x₂ := by simp [F', hx]
  have hxU : x ∉ U := fun hxU => by have := hrad x hxU; rw [hx] at this; exact one_ne_zero this
  have hmem : ∀ z ∈ U ⊔ K ∙ x, ∃ y ∈ U, ∃ a : K, z = y + a • x ∧ F' z = F y + a • x₂ := by
    intro z hz
    obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
    exact ⟨y, hy, a, rfl, by rw [map_add, map_smul, hF'U y hy, hF'x]⟩
  refine ⟨U ⊔ K ∙ x, F', ?_, hF'U, ?_, ?_⟩
  · refine lt_of_le_of_ne le_sup_left fun h => hxU ?_
    rw [h]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)
  · intro z hz z' hz'
    obtain ⟨y, hy, a, rfl, h1⟩ := hmem z hz
    obtain ⟨y', hy', a', rfl, h2⟩ := hmem z' hz'
    rw [h1, h2]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hiso y hy y' hy', hx₂U y hy, hx₂U' y' hy', hx₂x₂]
  · intro z hz hz0
    obtain ⟨y, hy, a, rfl, h1⟩ := hmem z hz
    rw [h1] at hz0
    have h3 := congrArg (B (F u)) hz0
    simp only [map_add, map_smul, map_zero, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, hFx, mul_one, hiso u hu y hy, hrad y hy] at h3
    have ha : a = 0 := by simpa using h3
    subst ha
    simp only [zero_smul, add_zero] at hz0 ⊢
    exact hinj y hy hz0

/-- The statement of Witt's theorem for a given form (used as an induction hypothesis). -/
private def WittStmt (B : LinearMap.BilinForm K V) : Prop :=
  ∀ (U : Submodule K V) (F : V →ₗ[K] V), (∀ y ∈ U, ∀ y' ∈ U, B (F y) (F y') = B y y') →
    (∀ y ∈ U, F y = 0 → y = 0) →
    ∃ g : V ≃ₗ[K] V, (∀ x y, B (g x) (g y) = B x y) ∧ ∀ y ∈ U, g y = F y

/-- Reflection in an anisotropic vector, for a symmetric form in odd characteristic. -/
private theorem exists_reflection {B : LinearMap.BilinForm K V} (hS : ∀ a b, B b a = B a b)
    (h2 : (2 : K) ≠ 0) (a : V) (ha : B a a ≠ 0) :
    ∃ τ : V ≃ₗ[K] V, (∀ y z, B (τ y) (τ z) = B y z) ∧
      ∀ y, τ y = y - (2 * B a y / B a a) • a := by
  let f : V →ₗ[K] K := (2 / B a a) • B a
  have hf : f a = 2 := by simp [f]; field_simp
  refine ⟨Module.reflection hf, fun y z => ?_, fun y => ?_⟩
  · rw [Module.reflection_apply, Module.reflection_apply]
    simp only [f, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hS a y, hS a z]
    field_simp
    ring
  · rw [Module.reflection_apply]
    simp only [f, LinearMap.smul_apply, smul_eq_mul]
    congr 2
    ring

/-- Anisotropic vectors of equal norm are conjugate under the isometry group. -/
private theorem exists_isometry_of_norm {B : LinearMap.BilinForm K V} (hS : ∀ a b, B b a = B a b)
    (h2 : (2 : K) ≠ 0) (p q : V) (hpq : B p p = B q q) (hp : B p p ≠ 0) :
    ∃ τ : V ≃ₗ[K] V, (∀ y z, B (τ y) (τ z) = B y z) ∧ τ p = q := by
  have hq : B q q ≠ 0 := hpq ▸ hp
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  by_cases h1 : B (p - q) (p - q) ≠ 0
  · obtain ⟨τ, hτ, hτ'⟩ := exists_reflection hS h2 _ h1
    refine ⟨τ, hτ, ?_⟩
    rw [hτ']
    have e : 2 * B (p - q) p / B (p - q) (p - q) = 1 := by
      rw [div_eq_one_iff_eq h1]
      simp only [map_sub, LinearMap.sub_apply, hS q p, hpq]
      ring
    rw [e]; simp
  · push Not at h1
    have h3 : B (p + q) (p + q) ≠ 0 := by
      intro h
      apply hp
      have : 4 * B p p = 0 := by
        have e : B (p - q) (p - q) + B (p + q) (p + q) = 4 * B p p := by
          simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, hS q p, hpq]
          ring
        rw [← e, h1, h]; simp
      exact (mul_eq_zero.mp this).resolve_left h4
    obtain ⟨τ₁, hτ₁, hτ₁'⟩ := exists_reflection hS h2 _ h3
    obtain ⟨τ₂, hτ₂, hτ₂'⟩ := exists_reflection hS h2 _ hq
    refine ⟨τ₁.trans τ₂, fun y z => by simp [hτ₂, hτ₁], ?_⟩
    have e : 2 * B (p + q) p / B (p + q) (p + q) = 1 := by
      rw [div_eq_one_iff_eq h3]
      simp only [map_add, LinearMap.add_apply, hS q p, hpq]
      ring
    have e' : τ₁ p = -q := by rw [hτ₁', e]; simp
    have e'' : 2 * B q (-q) / B q q = -2 := by
      simp only [map_neg]; field_simp
    simp only [LinearEquiv.trans_apply, e', hτ₂', e'']
    simp [two_smul]

/-- Witt's theorem for symmetric forms (odd characteristic) when the domain is nondegenerate,
assuming the theorem for the orthogonal complement of an anisotropic vector. -/
private theorem witt_symm_nondeg [FiniteDimensional K V] {B : LinearMap.BilinForm K V}
    (hB : B.Nondegenerate) (hS : ∀ a b, B b a = B a b) (h2 : (2 : K) ≠ 0)
    (ih : ∀ W : Submodule K V, Module.finrank K W < Module.finrank K V →
      (B.restrict W).Nondegenerate → WittStmt (B.restrict W))
    (U : Submodule K V) (F : V →ₗ[K] V)
    (hiso : ∀ y ∈ U, ∀ y' ∈ U, B (F y) (F y') = B y y')
    (hinj : ∀ y ∈ U, F y = 0 → y = 0)
    (hrad : ∀ u ∈ U, (∀ y ∈ U, B u y = 0) → u = 0) :
    ∃ g : V ≃ₗ[K] V, (∀ x y, B (g x) (g y) = B x y) ∧ ∀ y ∈ U, g y = F y := by
  have hR : B.IsRefl := WittGood.isRefl (Or.inr ⟨(LinearMap.BilinForm.isSymm_def.mpr
    fun x y => hS y x), h2⟩)
  by_cases hU : U = ⊥
  · subst hU
    refine ⟨LinearEquiv.refl K V, fun _ _ => rfl, fun y hy => ?_⟩
    rw [Submodule.mem_bot] at hy
    subst hy; simp
  obtain ⟨u₀, hu₀, hu₀0⟩ := (Submodule.ne_bot_iff U).mp hU
  obtain ⟨u, huU, hu⟩ : ∃ u ∈ U, B u u ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hu₀0
    apply hrad u₀ hu₀
    intro y hy
    have h := hcon (u₀ + y) (U.add_mem hu₀ hy)
    have h0 := hcon u₀ hu₀
    have h1 := hcon y hy
    simp only [map_add, LinearMap.add_apply, hS u₀ y, h0, h1] at h
    have h' : (2 : K) * B u₀ y = 0 := by linear_combination h
    exact (mul_eq_zero.mp h').resolve_left h2
  have hu0 : u ≠ 0 := fun h => hu (by simp [h])
  have hFu : B (F u) (F u) = B u u := hiso u huU u huU
  obtain ⟨τ, hτ, hτu⟩ := exists_isometry_of_norm hS h2 (F u) u hFu (hFu ▸ hu)
  let F₁ : V →ₗ[K] V := τ.toLinearMap ∘ₗ F
  have hF1 : ∀ y, F₁ y = τ (F y) := fun y => rfl
  have iso₁ : ∀ y ∈ U, ∀ y' ∈ U, B (F₁ y) (F₁ y') = B y y' := by
    intro y hy y' hy'
    rw [hF1, hF1, hτ, hiso y hy y' hy']
  have inj₁ : ∀ y ∈ U, F₁ y = 0 → y = 0 := by
    intro y hy h
    exact hinj y hy (by simpa [hF1] using h)
  have hF1u : F₁ u = u := by rw [hF1, hτu]
  set c : K := B u u with hc
  set V' : Submodule K V := B.orthogonal (K ∙ u) with hV'
  have hmemV' : ∀ v, v ∈ V' ↔ B u v = 0 := by
    intro v
    constructor
    · intro h; exact h u (Submodule.mem_span_singleton_self u)
    · intro h n hn
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hn
      simp [h]
  have hndV' : (B.restrict V').Nondegenerate :=
    LinearMap.BilinForm.restrict_nondegenerate_orthogonal_spanSingleton B hB hR hu
  have hdimV' : Module.finrank K V' < Module.finrank K V := by
    rw [hV', LinearMap.BilinForm.finrank_orthogonal hB, finrank_span_singleton hu0]
    haveI : Nontrivial V := ⟨u, 0, hu0⟩
    have := Module.finrank_pos (R := K) (M := V)
    omega
  let q : V →ₗ[K] V := LinearMap.id - (c⁻¹ • B u).smulRight u
  have hqv : ∀ v, q v = v - (c⁻¹ * B u v) • u := by
    intro v; simp [q]
  have hq : ∀ v, B u (q v) = 0 := by
    intro v
    rw [hqv]
    simp only [map_sub, map_smul, smul_eq_mul]
    field_simp
    ring
  let Q : V →ₗ[K] V' := LinearMap.codRestrict V' q (fun v => (hmemV' _).mpr (hq v))
  have hQ : ∀ v, (Q v : V) = q v := fun v => rfl
  have hqfix : ∀ v, B u v = 0 → q v = v := by
    intro v hv; rw [hqv, hv]; simp
  have hF1y : ∀ y ∈ U, B u y = 0 → B u (F₁ y) = 0 := by
    intro y hy h
    have := iso₁ u huU y hy
    rwa [hF1u, h] at this
  let F'' : V' →ₗ[K] V' := Q ∘ₗ F₁ ∘ₗ V'.subtype
  have hF'' : ∀ y : V', (y : V) ∈ U → (F'' y : V) = F₁ y := by
    intro y hy
    rw [show (F'' y : V) = q (F₁ y) from rfl]
    exact hqfix _ (hF1y y hy ((hmemV' _).mp y.2))
  obtain ⟨g', hg'iso, hg'U⟩ := ih V' hdimV' hndV' (U.comap V'.subtype) F'' (by
      intro y hy y' hy'
      simp only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply,
        Submodule.coe_subtype]
      rw [hF'' y hy, hF'' y' hy']
      exact iso₁ _ hy _ hy') (by
      intro y hy h0
      apply Subtype.ext
      show (y : V) = 0
      apply inj₁ _ hy
      have h3 := hF'' y hy
      rw [h0] at h3
      simpa using h3.symm)
  let g0 : V →ₗ[K] V := (c⁻¹ • B u).smulRight u + V'.subtype ∘ₗ g'.toLinearMap ∘ₗ Q
  have hg0 : ∀ v, g0 v = (c⁻¹ * B u v) • u + ((g' (Q v) : V') : V) := fun v => rfl
  have decomp : ∀ v, (c⁻¹ * B u v) • u + q v = v := by
    intro v; rw [hqv]; abel
  have hiso' : ∀ v w, B (g0 v) (g0 w) = B v w := by
    intro v w
    have hgx : ∀ v, B u ((g' (Q v) : V') : V) = 0 := fun v => (hmemV' _).mp (g' (Q v)).2
    have hgx' : ∀ v, B ((g' (Q v) : V') : V) u = 0 := fun v => by rw [hS, hgx]
    have hqx : ∀ v, B (q v) u = 0 := fun v => by rw [hS, hq]
    have e1 : B ((g' (Q v) : V') : V) ((g' (Q w) : V') : V) = B (q v) (q w) :=
      hg'iso (Q v) (Q w)
    conv_rhs => rw [← decomp v, ← decomp w]
    rw [hg0, hg0]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hgx,
      hgx', hqx, hq, e1]
  have hinjg : Function.Injective g0 := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    apply hB.1 v
    intro w
    rw [← hiso', hv]; simp
  have hsurj : Function.Surjective g0 := (LinearMap.injective_iff_surjective).mp hinjg
  let e : V ≃ₗ[K] V := LinearEquiv.ofBijective g0 ⟨hinjg, hsurj⟩
  have he : ∀ v, e v = g0 v := fun v => rfl
  refine ⟨e.trans τ.symm, fun x y => ?_, fun y hy => ?_⟩
  · rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, ← hτ, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply, he, he]
    exact hiso' x y
  · rw [LinearEquiv.trans_apply, he]
    have hqy : q y ∈ U := by
      rw [hqv]; exact U.sub_mem hy (U.smul_mem _ huU)
    have h1 : ((g' (Q y) : V') : V) = F₁ (q y) := by
      have := hg'U (Q y) (by simpa [hQ] using hqy)
      rw [this, hF'' _ (by simpa [hQ] using hqy)]
      rfl
    rw [hg0, h1]
    have : (c⁻¹ * B u y) • u + F₁ (q y) = F₁ y := by
      conv_rhs => rw [← decomp y]
      rw [map_add, map_smul, hF1u]
    rw [this, hF1, LinearEquiv.symm_apply_apply]

/-- Witt's theorem for alternating forms when the domain is nondegenerate. -/
private theorem witt_alt_nondeg [FiniteDimensional K V] {B : LinearMap.BilinForm K V}
    (hB : B.Nondegenerate) (hA : B.IsAlt) (U : Submodule K V) (F : V →ₗ[K] V)
    (hiso : ∀ y ∈ U, ∀ y' ∈ U, B (F y) (F y') = B y y')
    (hinj : ∀ y ∈ U, F y = 0 → y = 0)
    (hrad : ∀ u ∈ U, (∀ y ∈ U, B u y = 0) → u = 0) :
    ∃ g : V ≃ₗ[K] V, (∀ x y, B (g x) (g y) = B x y) ∧ ∀ y ∈ U, g y = F y := by
  have hR : B.IsRefl := WittGood.isRefl (Or.inl hA)
  have hneg : ∀ a b, B b a = - B a b := fun a b => (hA.neg_eq a b).symm
  set W := U.map F with hW
  have hndU : (B.restrict U).Nondegenerate := by
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · exact Subtype.ext (hrad x x.2 fun y hy => by simpa using hx ⟨y, hy⟩)
    · refine Subtype.ext (hrad x x.2 fun y hy => ?_)
      have := hx ⟨y, hy⟩
      simp only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply] at this
      rw [hneg, this]; simp
  have hradW : ∀ w ∈ W, (∀ w' ∈ W, B w w' = 0) → w = 0 := by
    intro w hw h0
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hw
    have : y = 0 := hrad y hy fun y' hy' => by
      rw [← hiso y hy y' hy']; exact h0 _ (Submodule.mem_map_of_mem hy')
    simp [this]
  have hndW : (B.restrict W).Nondegenerate := by
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · exact Subtype.ext (hradW x x.2 fun y hy => by simpa using hx ⟨y, hy⟩)
    · refine Subtype.ext (hradW x x.2 fun y hy => ?_)
      have := hx ⟨y, hy⟩
      simp only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply] at this
      rw [hneg, this]; simp
  have hc : IsCompl U (B.orthogonal U) :=
    LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate hR hndU
  have hcW : IsCompl W (B.orthogonal W) :=
    LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate hR hndW
  have hfW : Module.finrank K W = Module.finrank K U := by
    have hker : LinearMap.ker (F.domRestrict U) = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro y hy
      apply Subtype.ext
      exact hinj y y.2 (by simpa using hy)
    have h1 := LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hker)
    have h2 : LinearMap.range (F.domRestrict U) = W := by
      rw [hW, LinearMap.domRestrict, LinearMap.range_comp, Submodule.range_subtype]
    rwa [h2] at h1
  have hdim : Module.finrank K (B.orthogonal U) = Module.finrank K (B.orthogonal W) := by
    rw [LinearMap.BilinForm.finrank_orthogonal hB, LinearMap.BilinForm.finrank_orthogonal hB, hfW]
  have hndPU : (B.restrict (B.orthogonal U)).Nondegenerate := by
    apply LinearMap.BilinForm.nondegenerate_restrict_of_disjoint_orthogonal B hR
    rw [LinearMap.BilinForm.orthogonal_orthogonal hB hR]
    exact hc.disjoint.symm
  have hndPW : (B.restrict (B.orthogonal W)).Nondegenerate := by
    apply LinearMap.BilinForm.nondegenerate_restrict_of_disjoint_orthogonal B hR
    rw [LinearMap.BilinForm.orthogonal_orthogonal hB hR]
    exact hcW.disjoint.symm
  obtain ⟨φ, hφ⟩ := alt_isometry_aux _ (B.orthogonal U) (B.orthogonal W) (B.restrict _)
    (B.restrict _) hndPU hndPW (fun q => hA.self_eq_zero _) (fun q => hA.self_eq_zero _) rfl hdim.symm
  let g0 : V →ₗ[K] V := F ∘ₗ U.projection _ hc +
    (B.orthogonal W).subtype ∘ₗ φ.toLinearMap ∘ₗ (B.orthogonal U).projectionOnto U hc.symm
  have hg0 : ∀ v, g0 v = F (U.projection _ hc v) +
      (φ ((B.orthogonal U).projectionOnto U hc.symm v) : V) := fun v => rfl
  have hiso' : ∀ v w, B (g0 v) (g0 w) = B v w := by
    intro v w
    have hv := Submodule.projection_add_projection_eq_self hc v
    have hw := Submodule.projection_add_projection_eq_self hc w
    have mU : ∀ v, U.projection _ hc v ∈ U := fun v => Submodule.projection_apply_mem _ _
    have o1 : ∀ a ∈ U, ∀ p ∈ B.orthogonal U, B a p = 0 := fun a ha p hp => hp a ha
    have o2 : ∀ a ∈ U, ∀ p ∈ B.orthogonal U, B p a = 0 := fun a ha p hp => by
      rw [hneg, hp a ha]; simp
    have o3 : ∀ a ∈ U, ∀ p ∈ B.orthogonal W, B (F a) p = 0 := fun a ha p hp =>
      hp _ (Submodule.mem_map_of_mem ha)
    have o4 : ∀ a ∈ U, ∀ p ∈ B.orthogonal W, B p (F a) = 0 := fun a ha p hp => by
      rw [hneg, o3 a ha p hp]; simp
    have key : ∀ (a a' : V) (ha : a ∈ U) (ha' : a' ∈ U) (pq pq' : B.orthogonal U),
        B (F a + (φ pq : V)) (F a' + (φ pq' : V)) = B (a + pq) (a' + pq') := by
      intro a a' ha ha' pq pq'
      have hφ' := hφ pq pq'
      simp only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply] at hφ'
      simp only [map_add, LinearMap.add_apply]
      rw [o4 a' ha' _ (φ pq).2, o3 a ha _ (φ pq').2, o1 a ha pq' pq'.2, o2 a' ha' pq pq.2,
        hiso a ha a' ha', hφ']
    rw [hg0, hg0]
    calc _ = B (U.projection _ hc v + (((B.orthogonal U).projectionOnto U hc.symm v : B.orthogonal U) : V))
          (U.projection _ hc w + (((B.orthogonal U).projectionOnto U hc.symm w : B.orthogonal U) : V)) :=
          key _ _ (mU v) (mU w) _ _
      _ = B v w := by
          rw [Submodule.coe_projectionOnto_apply, Submodule.coe_projectionOnto_apply, hv, hw]
  have hinj : Function.Injective g0 := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    apply hB.1 v
    intro w
    rw [← hiso', hv]; simp
  have hsurj : Function.Surjective g0 :=
    (LinearMap.injective_iff_surjective).mp hinj
  let e : V ≃ₗ[K] V := LinearEquiv.ofBijective g0 ⟨hinj, hsurj⟩
  have he : ∀ v, e v = g0 v := fun v => rfl
  refine ⟨e, fun x y => by rw [he, he]; exact hiso' x y, fun y hy => ?_⟩
  rw [he, hg0]
  have h1 : U.projection _ hc y = y := Submodule.projection_apply_of_mem_left hc hy
  have h2 : (B.orthogonal U).projectionOnto U hc.symm y = 0 :=
    (Submodule.projectionOnto_apply_eq_zero_iff hc.symm).mpr hy
  rw [h1, h2]; simp

/-- Witt's theorem (alternating, or symmetric in odd characteristic), by induction on the
dimension of the ambient space and, inside, on the codimension of the subspace. -/
private theorem witt_aux : ∀ (n : ℕ) (V : Type v) [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (B : LinearMap.BilinForm K V), B.Nondegenerate → WittGood B →
    Module.finrank K V = n → WittStmt B := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro V _ _ _ B hB hG hn
  have key : ∀ d : ℕ, ∀ (U : Submodule K V) (F : V →ₗ[K] V),
      Module.finrank K V - Module.finrank K U = d →
      (∀ y ∈ U, ∀ y' ∈ U, B (F y) (F y') = B y y') → (∀ y ∈ U, F y = 0 → y = 0) →
      ∃ g : V ≃ₗ[K] V, (∀ x y, B (g x) (g y) = B x y) ∧ ∀ y ∈ U, g y = F y := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ihd =>
    intro U F hd hiso hinj
    by_cases hrad : ∀ u ∈ U, (∀ y ∈ U, B u y = 0) → u = 0
    · rcases hG.cases with ⟨hA, _⟩ | ⟨h2, hs⟩
      · exact witt_alt_nondeg hB hA U F hiso hinj hrad
      · refine witt_symm_nondeg hB hs h2 ?_ U F hiso hinj hrad
        intro W hW hnd
        refine ihn _ (hn ▸ hW) W (B.restrict W) hnd (Or.inr ⟨?_, h2⟩) rfl
        refine LinearMap.BilinForm.isSymm_def.mpr fun x y => ?_
        simpa using hs (y : V) (x : V)
    · push Not at hrad
      obtain ⟨u, hu, h0, hu0⟩ := hrad
      obtain ⟨U', F', hlt, hF', hiso', hinj'⟩ := witt_extend_step hB hG U F hiso hinj u hu hu0 h0
      have hlt' : Module.finrank K V - Module.finrank K U' < d := by
        have := Submodule.finrank_lt_finrank_of_lt hlt
        have := Submodule.finrank_le U'
        omega
      obtain ⟨g, hg, hgU'⟩ := ihd _ hlt' U' F' rfl hiso' hinj'
      exact ⟨g, hg, fun y hy => by rw [hgU' y (hlt.le hy), hF' y hy]⟩
  intro U F hiso hinj
  exact key _ U F rfl hiso hinj

end WittAux

/-- Witt's extension theorem for nondegenerate alternating forms and for nondegenerate symmetric
forms in characteristic `≠ 2`: an isometric embedding of a subspace extends to an isometry of
`V`. -/
theorem witt_extension_bilin [FiniteDimensional K V] {B : LinearMap.BilinForm K V} (hB : B.Nondegenerate)
    (h : B.IsAlt ∨ (B.IsSymm ∧ (2 : K) ≠ 0)) (U : Submodule K V) (f : U →ₗ[K] V)
    (hf : Function.Injective f) (hiso : ∀ x y : U, B (f x) (f y) = B x y) :
    ∃ g : V ≃ₗ[K] V, (∀ x y, B (g x) (g y) = B x y) ∧ ∀ u : U, g u = f u := by
  obtain ⟨F, hF⟩ := LinearMap.exists_extend f
  have hFu : ∀ u : U, F u = f u := fun u => by
    simpa using LinearMap.congr_fun hF u
  obtain ⟨g, hg, hgU⟩ := witt_aux _ V B hB h rfl U F
    (fun y hy y' hy' => by simpa [hFu ⟨y, hy⟩, hFu ⟨y', hy'⟩] using hiso ⟨y, hy⟩ ⟨y', hy'⟩)
    (fun y hy h0 => by
      have := hf (a₁ := ⟨y, hy⟩) (a₂ := 0) (by simpa [hFu ⟨y, hy⟩] using h0)
      simpa using congrArg Subtype.val this)
  exact ⟨g, hg, fun u => by rw [hgU u u.2, hFu]⟩

section QuadWitt

private theorem qw_add_self (h2 : (2 : K) = 0) (x : V) : x + x = 0 := by
  rw [← two_smul K x, h2, zero_smul]

private theorem qw_polar_self (h2 : (2 : K) = 0) (Q : QuadraticForm K V) (x : V) :
    QuadraticMap.polar Q x x = 0 := by
  rw [QuadraticMap.polar_self, nsmul_eq_mul]
  simp [h2]

private theorem qw_expand (Q : QuadraticForm K V) (x a b : V) (s t : K) :
    Q (x + s • a + t • b) = Q x + s ^ 2 * Q a + t ^ 2 * Q b + s * QuadraticMap.polar Q x a
      + t * QuadraticMap.polar Q x b + s * t * QuadraticMap.polar Q a b := by
  rw [QuadraticMap.map_add Q (x + s • a) (t • b), QuadraticMap.map_add Q x (s • a),
    QuadraticMap.map_smul, QuadraticMap.map_smul]
  simp only [QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left,
    QuadraticMap.polar_smul_right, smul_eq_mul]
  ring

private theorem qw_polar_map (Q : QuadraticForm K V) (g : V →ₗ[K] V) (hg : ∀ x, Q (g x) = Q x)
    (x y : V) : QuadraticMap.polar Q (g x) (g y) = QuadraticMap.polar Q x y := by
  have h1 : Q (g x + g y) = Q (x + y) := by rw [← map_add]; exact hg _
  simp only [QuadraticMap.polar]
  rw [h1, hg, hg]

private theorem qw_equiv [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) (g : V →ₗ[K] V) (hg : ∀ x, Q (g x) = Q x) :
    ∃ e : V ≃ₗ[K] V, (∀ x, Q (e x) = Q x) ∧ ∀ x, e x = g x := by
  have hinj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    apply hQ.1 v
    intro w
    simp only [QuadraticMap.polarBilin_apply_apply]
    rw [← qw_polar_map Q g hg, hv]
    simp [QuadraticMap.polar]
  have hsurj := (LinearMap.injective_iff_surjective).mp hinj
  exact ⟨LinearEquiv.ofBijective g ⟨hinj, hsurj⟩, fun x => hg x, fun x => rfl⟩

/-- The functional `x ↦ polar Q x a`. -/
private def qwPl (Q : QuadraticForm K V) (a : V) : V →ₗ[K] K := Q.polarBilin.flip a

private theorem qwPl_apply (Q : QuadraticForm K V) (a x : V) :
    qwPl Q a x = QuadraticMap.polar Q x a := by
  simp [qwPl, QuadraticMap.polarBilin_apply_apply]

private def qwMap (ℓ₁ ℓ₂ : V →ₗ[K] K) (a b : V) : V →ₗ[K] V :=
  LinearMap.id + ℓ₁.smulRight a + ℓ₂.smulRight b

private theorem qwMap_apply (ℓ₁ ℓ₂ : V →ₗ[K] K) (a b x : V) :
    qwMap ℓ₁ ℓ₂ a b x = x + ℓ₁ x • a + ℓ₂ x • b := by
  simp [qwMap]

/-- If `z ∉ U₁` there is `b ⊥ U₁` with `polar z b = 1`. -/
private theorem qw_exists_dual [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) (h2 : (2 : K) = 0) (U₁ : Submodule K V) {z : V}
    (hz : z ∉ U₁) :
    ∃ b ∈ (LinearMap.BilinForm.orthogonal Q.polarBilin U₁), QuadraticMap.polar Q z b = 1 := by
  have hR : Q.polarBilin.IsRefl := (q_polarBilin_isAlt h2 Q).isRefl
  rw [← LinearMap.BilinForm.orthogonal_orthogonal hQ hR U₁] at hz
  simp only [LinearMap.BilinForm.mem_orthogonal_iff, not_forall] at hz
  obtain ⟨n, hn, hne⟩ := hz
  refine ⟨(Q.polarBilin n z)⁻¹ • n, Submodule.smul_mem _ _ hn, ?_⟩
  rw [QuadraticMap.polar_smul_right, QuadraticMap.polar_comm]
  simpa [QuadraticMap.polarBilin_apply_apply] using inv_mul_cancel₀ hne

private theorem qw_step [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) (h2 : (2 : K) = 0)
    (U₁ : Submodule K V) (w w' : V) (hw : w ∉ U₁) (hw' : w' ∉ U₁) (hQw : Q w' = Q w)
    (hB : ∀ y ∈ U₁, QuadraticMap.polar Q w' y = QuadraticMap.polar Q w y) :
    ∃ g : V →ₗ[K] V, (∀ x, Q (g x) = Q x) ∧ (∀ y ∈ U₁, g y = y) ∧ g w = w' := by
  classical
  have hww := qw_add_self h2 (V := V)
  have hpself := qw_polar_self h2 Q
  obtain ⟨d, hd⟩ : ∃ d, d = w + w' := ⟨_, rfl⟩
  have hw'd : w' = w + d := by rw [hd, ← add_assoc, hww, zero_add]
  have hdU : ∀ y ∈ U₁, QuadraticMap.polar Q y d = 0 := by
    intro y hy
    have e1 := hB y hy
    have e2 := QuadraticMap.polar_comm Q y w'
    have e3 := QuadraticMap.polar_comm Q y w
    rw [hd, QuadraticMap.polar_add_right]
    linear_combination e2 + e1 + e3 + QuadraticMap.polar Q w y * h2
  have hQd : Q d = QuadraticMap.polar Q w d := by
    have := QuadraticMap.map_add Q w d
    rw [← hw'd, hQw] at this
    linear_combination (-1 : K) * this - QuadraticMap.polar Q w d * h2
  by_cases hQd0 : Q d = 0
  · have hPwd : QuadraticMap.polar Q w d = 0 := by rw [← hQd]; exact hQd0
    have hdW : d ∈ (LinearMap.BilinForm.orthogonal Q.polarBilin U₁) := by
      intro y hy
      simpa [QuadraticMap.polarBilin_apply_apply] using hdU y hy
    by_cases hex : ∃ b ∈ (LinearMap.BilinForm.orthogonal Q.polarBilin U₁),
        QuadraticMap.polar Q w b = 1 ∧ QuadraticMap.polar Q d b = 0
    · -- Eichler transformation
      obtain ⟨b, hbW, hwb, hdb⟩ := hex
      have hbU : ∀ y ∈ U₁, QuadraticMap.polar Q y b = 0 := fun y hy => by
        simpa [QuadraticMap.polarBilin_apply_apply] using hbW y hy
      have hbd : QuadraticMap.polar Q b d = 0 := by
        rw [QuadraticMap.polar_comm]; exact hdb
      refine ⟨qwMap (qwPl Q d) (qwPl Q b + Q b • qwPl Q d) b d, ?_, ?_, ?_⟩
      · intro x
        rw [qwMap_apply, qw_expand]
        simp only [LinearMap.add_apply, LinearMap.smul_apply, qwPl_apply, smul_eq_mul, hQd0,
          hbd]
        have := hpself
        linear_combination (QuadraticMap.polar Q x d ^ 2 * Q b + QuadraticMap.polar Q x d *
          QuadraticMap.polar Q x b) * h2
      · intro y hy
        rw [qwMap_apply]
        simp [qwPl_apply, hdU y hy, hbU y hy]
      · rw [qwMap_apply]
        simp [qwPl_apply, hPwd, hwb, hw'd]
    · push Not at hex
      obtain ⟨a₀, ha₀W, hwa₀⟩ := qw_exists_dual hQ h2 U₁ hw
      have ha₀U : ∀ y ∈ U₁, QuadraticMap.polar Q y a₀ = 0 := fun y hy => by
        simpa [QuadraticMap.polarBilin_apply_apply] using ha₀W y hy
      set e := QuadraticMap.polar Q d a₀ with he
      have he0 : e ≠ 0 := fun h => hex a₀ ha₀W hwa₀ h
      -- proportionality
      have hprop : ∀ x ∈ (LinearMap.BilinForm.orthogonal Q.polarBilin U₁),
          QuadraticMap.polar Q d x = e * QuadraticMap.polar Q w x := by
        intro x hx
        by_contra hne
        set y := x + QuadraticMap.polar Q w x • a₀ with hy
        have hyW : y ∈ (LinearMap.BilinForm.orthogonal Q.polarBilin U₁) := Submodule.add_mem _ hx
          (Submodule.smul_mem _ _ ha₀W)
        have hwy : QuadraticMap.polar Q w y = 0 := by
          rw [hy, QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right, hwa₀]
          linear_combination QuadraticMap.polar Q w x * h2
        have hdy : QuadraticMap.polar Q d y ≠ 0 := by
          intro h0
          apply hne
          rw [hy, QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right] at h0
          linear_combination h0 - QuadraticMap.polar Q w x * e * h2
        refine hex (a₀ + (e / QuadraticMap.polar Q d y) • y)
          (Submodule.add_mem _ ha₀W (Submodule.smul_mem _ _ hyW)) ?_ ?_
        · rw [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right, hwa₀, hwy]; simp
        · rw [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right]
          simp only [smul_eq_mul]
          field_simp
          linear_combination e * h2
      -- `d + e • w ∈ U₁`
      have huU : d + e • w ∈ U₁ := by
        have hR : Q.polarBilin.IsRefl := (q_polarBilin_isAlt h2 Q).isRefl
        rw [← LinearMap.BilinForm.orthogonal_orthogonal hQ hR U₁]
        intro x hx
        have := hprop x hx
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_add_right,
          QuadraticMap.polar_smul_right, QuadraticMap.polar_comm Q x d,
          QuadraticMap.polar_comm Q x w, this]
        simp only [smul_eq_mul]
        linear_combination QuadraticMap.polar Q w x * e * h2
      have he1 : e + 1 ≠ 0 := by
        intro h
        have he' : e = 1 := by linear_combination h - h2
        apply hw'
        rw [he', one_smul] at huU
        rw [hw'd, add_comm]; exact huU
      have hepos : e ≠ 0 := he0
      obtain ⟨a, ha⟩ : ∃ a : V, a = e⁻¹ • a₀ := ⟨_, rfl⟩
      have hda : QuadraticMap.polar Q d a = 1 := by
        rw [ha, QuadraticMap.polar_smul_right, smul_eq_mul]; exact inv_mul_cancel₀ he0
      have hwa : QuadraticMap.polar Q w a = e⁻¹ := by
        rw [ha, QuadraticMap.polar_smul_right, hwa₀]; simp
      obtain ⟨a2, ha2⟩ : ∃ a2 : V, a2 = a + Q a • d := ⟨_, rfl⟩
      have ha2W : a2 ∈ (LinearMap.BilinForm.orthogonal Q.polarBilin U₁) := by
        rw [ha2, ha]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ ha₀W) (Submodule.smul_mem _ _ hdW)
      have ha2U : ∀ y ∈ U₁, QuadraticMap.polar Q y a2 = 0 := fun y hy => by
        simpa [QuadraticMap.polarBilin_apply_apply] using ha2W y hy
      have hda2 : QuadraticMap.polar Q d a2 = 1 := by
        rw [ha2, QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right, hda, hpself]; simp
      have hwa2 : QuadraticMap.polar Q w a2 = e⁻¹ := by
        rw [ha2, QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right, hwa, hPwd]; simp
      have hQa2 : Q a2 = 0 := by
        rw [ha2, QuadraticMap.map_add Q a (Q a • d), QuadraticMap.map_smul, QuadraticMap.polar_smul_right,
          QuadraticMap.polar_comm, hda, hQd0]
        simp only [smul_eq_mul]
        linear_combination Q a * h2
      obtain ⟨ν, hν⟩ : ∃ ν : K, ν = (e + 1)⁻¹ - 1 := ⟨_, rfl⟩
      have hνe : e + ν + e * ν = 0 := by
        rw [hν]; field_simp; ring
      refine ⟨qwMap (e • qwPl Q a2) (ν • qwPl Q d) d a2, ?_, ?_, ?_⟩
      · intro x
        rw [qwMap_apply, qw_expand]
        simp only [LinearMap.smul_apply, qwPl_apply, smul_eq_mul, hQd0, hQa2, hda2]
        linear_combination (QuadraticMap.polar Q x a2 * QuadraticMap.polar Q x d) * hνe
      · intro y hy
        rw [qwMap_apply]
        simp [qwPl_apply, hdU y hy, ha2U y hy]
      · rw [qwMap_apply]
        simp [qwPl_apply, hPwd, hwa2, hw'd, hepos]
  · -- reflection
    refine ⟨qwMap ((Q d)⁻¹ • qwPl Q d) 0 d 0, ?_, ?_, ?_⟩
    · intro x
      rw [qwMap_apply, qw_expand]
      simp only [LinearMap.smul_apply, LinearMap.zero_apply, qwPl_apply, smul_eq_mul]
      field_simp
      linear_combination (QuadraticMap.polar Q x d ^ 2) * h2
    · intro y hy
      rw [qwMap_apply]
      simp [qwPl_apply, hdU y hy]
    · rw [qwMap_apply]
      simp only [LinearMap.smul_apply, LinearMap.zero_apply, qwPl_apply, smul_eq_mul, zero_smul,
        add_zero]
      rw [← hQd, inv_mul_cancel₀ hQd0, one_smul, ← hw'd]

private theorem qw_main [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) (h2 : (2 : K) = 0) (S : Finset V) :
    ∀ F : V →ₗ[K] V, (∀ x ∈ Submodule.span K (S : Set V), Q (F x) = Q x) →
      (∀ x ∈ Submodule.span K (S : Set V), F x = 0 → x = 0) →
      ∃ g : V ≃ₗ[K] V, (∀ x, Q (g x) = Q x) ∧ ∀ x ∈ Submodule.span K (S : Set V), g x = F x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro F _ _
    refine ⟨LinearEquiv.refl K V, fun x => rfl, fun x hx => ?_⟩
    have : x = 0 := by simpa using hx
    simp [this]
  | insert w S hwS ih =>
    intro F hF hinj
    have hle : Submodule.span K (S : Set V) ≤ Submodule.span K ((insert w S : Finset V) : Set V) :=
      Submodule.span_mono (by simp)
    obtain ⟨g1, hg1, hg1F⟩ := ih F (fun x hx => hF x (hle hx)) (fun x hx => hinj x (hle hx))
    set U₁ := Submodule.span K (S : Set V) with hU₁
    have hwmem : w ∈ Submodule.span K ((insert w S : Finset V) : Set V) :=
      Submodule.subset_span (by simp)
    by_cases hwU : w ∈ U₁
    · refine ⟨g1, hg1, fun x hx => hg1F x ?_⟩
      refine (Submodule.span_le.mpr ?_) hx
      intro y hy
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hy
      rcases hy with rfl | hy
      · exact hwU
      · exact Submodule.subset_span hy
    · obtain ⟨w', hw'⟩ : ∃ w', w' = g1.symm (F w) := ⟨_, rfl⟩
      have hg1w' : g1 w' = F w := by rw [hw']; simp
      have hQw' : Q w' = Q w := by
        rw [← hg1 w', hg1w', hF w hwmem]
      have hw'U : w' ∉ U₁ := by
        intro h
        have h1 := hg1F w' h
        apply hwU
        have : F (w - w') = 0 := by rw [map_sub, ← h1, hg1w']; simp
        have h0 := hinj (w - w') (Submodule.sub_mem _ hwmem (hle h)) this
        have : w = w' := sub_eq_zero.mp h0
        rw [this]; exact h
      have hpolF : ∀ x ∈ Submodule.span K ((insert w S : Finset V) : Set V),
          ∀ y ∈ Submodule.span K ((insert w S : Finset V) : Set V),
          QuadraticMap.polar Q (F x) (F y) = QuadraticMap.polar Q x y := by
        intro x hx y hy
        have h1 : Q (F x + F y) = Q (x + y) := by
          rw [← map_add]; exact hF _ (Submodule.add_mem _ hx hy)
        simp only [QuadraticMap.polar]
        rw [h1, hF x hx, hF y hy]
      have hB : ∀ y ∈ U₁, QuadraticMap.polar Q w' y = QuadraticMap.polar Q w y := by
        intro y hy
        rw [← qw_polar_map Q g1.toLinearMap hg1 w' y]
        simp only [LinearEquiv.coe_coe, hg1w', hg1F y hy]
        exact hpolF w hwmem y (hle hy)
      obtain ⟨g, hg, hgU, hgw⟩ := qw_step hQ h2 U₁ w w' hwU hw'U hQw' hB
      obtain ⟨e, he, hex⟩ := qw_equiv hQ (g1.toLinearMap ∘ₗ g) (fun x => by
        simp [hg1, hg])
      refine ⟨e, he, fun x hx => ?_⟩
      obtain ⟨c, u, hu, rfl⟩ := Submodule.mem_span_insert.mp (by simpa using hx)
      rw [hex]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, map_add, map_smul, hgw, hgU u hu,
        hg1w', hg1F u hu]

end QuadWitt

/-- Witt's extension theorem for quadratic forms in characteristic two with nondegenerate
polar form. -/
theorem witt_extension_quad_char_two [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) (h2 : (2 : K) = 0) (U : Submodule K V) (f : U →ₗ[K] V)
    (hf : Function.Injective f) (hiso : ∀ x : U, Q (f x) = Q x) :
    ∃ g : V ≃ₗ[K] V, (∀ x, Q (g x) = Q x) ∧ ∀ u : U, g u = f u := by
  classical
  obtain ⟨F, hF⟩ := LinearMap.exists_extend f
  have hFu : ∀ u : U, F u = f u := fun u => by
    simpa using LinearMap.congr_fun hF u
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := K) (M := U)
  obtain ⟨S', hS'⟩ : ∃ S' : Finset V, Submodule.span K (S' : Set V) = U := by
    refine ⟨S.image Subtype.val, ?_⟩
    have := Submodule.map_span U.subtype (S : Set U)
    rw [hS, Submodule.map_top, Submodule.range_subtype] at this
    rw [Finset.coe_image]
    exact this.symm
  obtain ⟨g, hg, hgU⟩ := qw_main hQ h2 S' F
    (fun x hx => by
      rw [hS'] at hx
      simpa [hFu ⟨x, hx⟩] using hiso ⟨x, hx⟩)
    (fun x hx h0 => by
      rw [hS'] at hx
      have := hf (a₁ := ⟨x, hx⟩) (a₂ := 0) (by simpa [hFu ⟨x, hx⟩] using h0)
      simpa using congrArg Subtype.val this)
  exact ⟨g, hg, fun u => by rw [hgU u (by rw [hS']; exact u.2), hFu]⟩

/-- Witt's extension theorem for quadratic forms with nondegenerate polar form. -/
theorem witt_extension_quad [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) (U : Submodule K V) (f : U →ₗ[K] V)
    (hf : Function.Injective f) (hiso : ∀ x : U, Q (f x) = Q x) :
    ∃ g : V ≃ₗ[K] V, (∀ x, Q (g x) = Q x) ∧ ∀ u : U, g u = f u := by
  by_cases h2 : (2 : K) = 0
  · exact witt_extension_quad_char_two hQ h2 U f hf hiso
  · have h2' : (2 : K) ≠ 0 := h2
    have hS : LinearMap.BilinForm.IsSymm Q.polarBilin := q_polarBilin_isSymm Q
    have hpol : ∀ x y : U, Q.polarBilin (f x) (f y) = Q.polarBilin x y := by
      intro x y
      simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]
      have h1 : Q (f x + f y) = Q ((x : V) + y) := by
        rw [← map_add, hiso]; rfl
      rw [h1, hiso x, hiso y]
    obtain ⟨g, hg, hgU⟩ := witt_extension_bilin hQ (Or.inr ⟨hS, h2'⟩) U f hf hpol
    refine ⟨g, fun x => ?_, hgU⟩
    have h1 := hg x x
    simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, two_smul] at h1
    have : (2 : K) * Q (g x) = 2 * Q x := by
      simpa [two_mul] using h1
    exact mul_left_cancel₀ h2' this

section WittHerm

/-- In a field with a nontrivial involution, every fixed element is a trace `c + σ c`. -/
private theorem exists_trace_eq (σ : K ≃+* K) (hσ : ∀ x, σ (σ x) = x)
    (hne : σ ≠ RingEquiv.refl K) (t : K) (ht : σ t = t) : ∃ c : K, c + σ c = t := by
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : K, c₀ + σ c₀ ≠ 0 := by
    by_cases h2 : (2 : K) = 0
    · by_contra hcon
      push Not at hcon
      apply hne
      refine RingEquiv.ext fun a => ?_
      have := hcon a
      show σ a = a
      linear_combination this - a * h2
    · exact ⟨1, by rw [map_one, one_add_one_eq_two]; exact h2⟩
  have hs : σ (c₀ + σ c₀) = c₀ + σ c₀ := by rw [map_add, hσ, add_comm]
  have ht' : σ (t / (c₀ + σ c₀)) = t / (c₀ + σ c₀) := by rw [map_div₀, ht, hs]
  refine ⟨(t / (c₀ + σ c₀)) * c₀, ?_⟩
  rw [map_mul, ht']
  calc t / (c₀ + σ c₀) * c₀ + t / (c₀ + σ c₀) * σ c₀
      = t / (c₀ + σ c₀) * (c₀ + σ c₀) := by ring
    _ = t := by field_simp

/-- A hermitian form with all vectors of a subspace isotropic vanishes on the subspace. -/
private theorem herm_zero_of_isotropic (σ : K ≃+* K) (hne : σ ≠ RingEquiv.refl K)
    {B : V →ₗ[K] V →ₛₗ[(σ : K →+* K)] K} (hh : ∀ x y, B y x = σ (B x y))
    (U : Submodule K V) (h : ∀ v ∈ U, B v v = 0) : ∀ x ∈ U, ∀ y ∈ U, B x y = 0 := by
  intro x hx y hy
  have ha : ∃ a : K, σ a ≠ a := by
    by_contra hc
    push Not at hc
    exact hne (RingEquiv.ext hc)
  obtain ⟨a, ha⟩ := ha
  have h1 := h (x + y) (U.add_mem hx hy)
  have h2 := h (x + a • y) (U.add_mem hx (U.smul_mem a hy))
  have hxx := h x hx
  have hyy := h y hy
  simp only [map_add, map_smul, map_smulₛₗ, LinearMap.add_apply, LinearMap.smul_apply, hxx, hyy,
    smul_eq_mul, mul_zero, RingHom.coe_coe] at h1 h2
  rw [hh x y] at h1
  rw [hh x y] at h2
  have e1 : σ (B x y) = - B x y := by linear_combination h1
  rw [e1] at h2
  have : (σ a - a) * B x y = 0 := by linear_combination h2
  rcases mul_eq_zero.mp this with h3 | h3
  · exact absurd (sub_eq_zero.mp h3) ha
  · exact h3

/-- Every linear functional on a finite-dimensional space with a nondegenerate sesquilinear form
is `w ↦ B w x₁`. -/
private theorem herm_dual_rep [Finite K] [FiniteDimensional K V] (σ : K ≃+* K)
    {B : V →ₗ[K] V →ₛₗ[(σ : K →+* K)] K} (hB : B.Nondegenerate) (ℓ : V →ₗ[K] K) :
    ∃ x₁, ∀ w, B w x₁ = ℓ w := by
  let Φ : V → Module.Dual K V := fun v => hl σ B v
  have hinj : Function.Injective Φ := by
    intro a b hab
    have : ∀ w, B w (a - b) = 0 := fun w => by
      have := LinearMap.congr_fun hab w
      simp only [Φ, hl_apply] at this
      simp [this]
    exact sub_eq_zero.mp (hB.2 _ this)
  haveI : Finite V := Module.finite_of_finite K
  have hsurj : Function.Surjective Φ :=
    (Finite.injective_iff_surjective_of_equiv
      (Module.Free.chooseBasis K V).toDualEquiv.toEquiv).mp hinj
  obtain ⟨x₁, hx₁⟩ := hsurj ℓ
  exact ⟨x₁, fun w => by simpa [Φ, hl_apply] using LinearMap.congr_fun hx₁ w⟩

/-- One extension step of Witt's theorem (hermitian case) across a radical vector. -/
private theorem herm_extend_step [Finite K] [FiniteDimensional K V] (σ : K ≃+* K)
    (hσ : ∀ x, σ (σ x) = x) (hne : σ ≠ RingEquiv.refl K)
    {B : V →ₗ[K] V →ₛₗ[(σ : K →+* K)] K} (hB : B.Nondegenerate)
    (hh : ∀ x y, B y x = σ (B x y)) (U : Submodule K V) (F : V →ₗ[K] V)
    (hiso : ∀ y ∈ U, ∀ y' ∈ U, B (F y) (F y') = B y y')
    (hinj : ∀ y ∈ U, F y = 0 → y = 0)
    (u : V) (hu : u ∈ U) (hu0 : u ≠ 0) (hrad : ∀ y ∈ U, B u y = 0) :
    ∃ (U' : Submodule K V) (F' : V →ₗ[K] V), U < U' ∧ (∀ y ∈ U, F' y = F y) ∧
      (∀ y ∈ U', ∀ y' ∈ U', B (F' y) (F' y') = B y y') ∧ (∀ y ∈ U', F' y = 0 → y = 0) := by
  have hrad' : ∀ y ∈ U, B y u = 0 := fun y hy => by rw [hh u y, hrad y hy]; simp
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, B x₀ u ≠ 0 := by
    by_contra h
    push Not at h
    exact hu0 (hB.2 u h)
  set x : V := (B x₀ u)⁻¹ • x₀ with hxdef
  have hx : B x u = 1 := by simp [hxdef, hx₀]
  have hx' : B u x = 1 := by rw [hh x u, hx]; simp
  have hker : LinearMap.ker (F.domRestrict U) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro y hy
    apply Subtype.ext
    exact hinj y y.2 (by simpa using hy)
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective (F.domRestrict U) hker
  obtain ⟨x₁, hx₁⟩ := herm_dual_rep σ hB ((hl σ B x) ∘ₗ U.subtype ∘ₗ L)
  have hx₁U : ∀ y ∈ U, B (F y) x₁ = B y x := by
    intro y hy
    rw [hx₁]
    have := congrArg (fun t : U →ₗ[K] U => (t ⟨y, hy⟩ : V)) hL
    simp at this
    simp [hl_apply, this]
  have hBFu : B (F u) (F u) = 0 := by rw [hiso u hu u hu]; exact hrad u hu
  have e1 : B (F u) x₁ = 1 := by rw [hx₁U u hu]; exact hx'
  have e2 : B x₁ (F u) = 1 := by rw [hh (F u) x₁, e1]; simp
  have expand : ∀ c : K, B (x₁ + c • F u) (x₁ + c • F u) = B x₁ x₁ + σ c + c := by
    intro c
    simp only [map_add, map_smul, map_smulₛₗ, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, RingHom.coe_coe, e1, e2, hBFu]
    ring
  have ht : σ (B x x - B x₁ x₁) = B x x - B x₁ x₁ := by
    rw [map_sub, ← hh x x, ← hh x₁ x₁]
  obtain ⟨c, hc⟩ := exists_trace_eq σ hσ hne _ ht
  set x₂ : V := x₁ + c • F u with hx₂def
  have hx₂x₂ : B x₂ x₂ = B x x := by
    rw [hx₂def, expand]; linear_combination hc
  have hx₂U : ∀ y ∈ U, B (F y) x₂ = B y x := by
    intro y hy
    rw [hx₂def]
    simp only [map_add, map_smulₛₗ, smul_eq_mul, RingHom.coe_coe]
    rw [hx₁U y hy, hiso y hy u hu, hrad' y hy]
    simp
  have hx₂U' : ∀ y ∈ U, B x₂ (F y) = B x y := by
    intro y hy
    rw [hh (F y) x₂, hx₂U y hy, ← hh y x]
  have hFx : B (F u) x₂ = 1 := by rw [hx₂U u hu]; exact hx'
  let F' : V →ₗ[K] V := F + (hl σ B u).smulRight (x₂ - F x)
  have hF'U : ∀ y ∈ U, F' y = F y := by
    intro y hy
    simp [F', hl_apply, hrad' y hy]
  have hF'x : F' x = x₂ := by simp [F', hl_apply, hx]
  have hxU : x ∉ U := fun hxU => by have := hrad x hxU; rw [hx'] at this; exact one_ne_zero this
  have hmem : ∀ z ∈ U ⊔ K ∙ x, ∃ y ∈ U, ∃ a : K, z = y + a • x ∧ F' z = F y + a • x₂ := by
    intro z hz
    obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
    exact ⟨y, hy, a, rfl, by rw [map_add, map_smul, hF'U y hy, hF'x]⟩
  refine ⟨U ⊔ K ∙ x, F', ?_, hF'U, ?_, ?_⟩
  · refine lt_of_le_of_ne le_sup_left fun h => hxU ?_
    rw [h]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)
  · intro z hz z' hz'
    obtain ⟨y, hy, a, rfl, h1⟩ := hmem z hz
    obtain ⟨y', hy', a', rfl, h2⟩ := hmem z' hz'
    rw [h1, h2]
    simp only [map_add, map_smul, map_smulₛₗ, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, RingHom.coe_coe]
    rw [hiso y hy y' hy', hx₂U y hy, hx₂U' y' hy', hx₂x₂]
  · intro z hz hz0
    obtain ⟨y, hy, a, rfl, h1⟩ := hmem z hz
    rw [h1] at hz0
    have h3 := congrArg (B (F u)) hz0
    simp only [map_add, map_smulₛₗ, map_zero, smul_eq_mul, RingHom.coe_coe,
      hFx, mul_one, hiso u hu y hy, hrad y hy, zero_add] at h3
    have ha : a = 0 := EmbeddingLike.map_eq_zero_iff.mp h3
    subst ha
    simp only [zero_smul, add_zero] at hz0 ⊢
    exact hinj y hy hz0

/-- Norm-one vectors of a nondegenerate hermitian space are conjugate under the unitary group. -/
private theorem herm_unitary_one [Finite K] [FiniteDimensional K V] (σ : K ≃+* K)
    (hσ : ∀ x, σ (σ x) = x) (hne : σ ≠ RingEquiv.refl K)
    {B : V →ₗ[K] V →ₛₗ[(σ : K →+* K)] K} (hB : B.Nondegenerate)
    (hh : ∀ x y, B y x = σ (B x y)) (p q : V) (hp : B p p = 1) (hq : B q q = 1) :
    ∃ τ : V ≃ₗ[K] V, (∀ y z, B (τ y) (τ z) = B y z) ∧ τ p = q := by
  have k1 := hl_finrank σ hp
  have k2 := hl_finrank σ hq
  obtain ⟨φ, hφ⟩ := herm_isometry_aux σ hσ hne _ (LinearMap.ker (hl σ B p))
    (LinearMap.ker (hl σ B q)) (hres σ B p) (hres σ B q) (hres_nondeg σ hB hh hp)
    (hres_nondeg σ hB hh hq)
    (fun u v => by rw [hres_apply, hh]; rfl) (fun u v => by rw [hres_apply, hh]; rfl)
    rfl (by omega)
  let g0 : V →ₗ[K] V := (hl σ B p).smulRight q +
    (LinearMap.ker (hl σ B q)).subtype ∘ₗ φ.toLinearMap ∘ₗ hpi σ hp
  have hdec : ∀ v : V, v = (hl σ B p v) • p + (hpi σ hp v : V) := by
    intro v; rw [hpi_coe]; simp [hl_apply]
  have hker : ∀ v : V, B (hpi σ hp v : V) p = 0 := fun v => (hpi σ hp v).2
  have hiso : ∀ v w, B (g0 v) (g0 w) = B v w := by
    intro v w
    have e1 : B v w = hl σ B p v * σ (hl σ B p w) + B (hpi σ hp v : V) (hpi σ hp w : V) := by
      conv_lhs => rw [hdec v, hdec w]
      exact herm_expand σ hh hp (hker v) (hker w) _ _
    have e2 : B (g0 v) (g0 w) = hl σ B p v * σ (hl σ B p w) +
        B (φ (hpi σ hp v) : V) (φ (hpi σ hp w) : V) := by
      have := herm_expand σ hh hq (φ (hpi σ hp v)).2 (φ (hpi σ hp w)).2 (hl σ B p v)
        (hl σ B p w)
      rw [← this]
      simp [g0]
    rw [e1, e2]
    have h3 : B (φ (hpi σ hp v) : V) (φ (hpi σ hp w) : V) =
        B (hpi σ hp v : V) (hpi σ hp w : V) := hφ _ _
    rw [h3]
  have hinj : Function.Injective g0 := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    apply hB.1 v
    intro w
    rw [← hiso, hv]; simp
  have hsurj : Function.Surjective g0 := (LinearMap.injective_iff_surjective).mp hinj
  refine ⟨LinearEquiv.ofBijective g0 ⟨hinj, hsurj⟩, hiso, ?_⟩
  have h0 : hpi σ hp p = 0 := Subtype.ext (by rw [hpi_coe, hp]; simp)
  show g0 p = q
  simp [g0, hl_apply, hp, h0]

/-- The statement of Witt's theorem for a hermitian form (induction hypothesis). -/
private def WittStmtH (σ : K ≃+* K) (B : V →ₗ[K] V →ₛₗ[(σ : K →+* K)] K) : Prop :=
  ∀ (U : Submodule K V) (F : V →ₗ[K] V), (∀ y ∈ U, ∀ y' ∈ U, B (F y) (F y') = B y y') →
    (∀ y ∈ U, F y = 0 → y = 0) →
    ∃ g : V ≃ₗ[K] V, (∀ x y, B (g x) (g y) = B x y) ∧ ∀ y ∈ U, g y = F y

/-- Witt's theorem (hermitian case) when the domain has trivial radical. -/
private theorem herm_nondeg [Finite K] [FiniteDimensional K V] (σ : K ≃+* K)
    (hσ : ∀ x, σ (σ x) = x) (hne : σ ≠ RingEquiv.refl K)
    {B : V →ₗ[K] V →ₛₗ[(σ : K →+* K)] K} (hB : B.Nondegenerate)
    (hh : ∀ x y, B y x = σ (B x y))
    (ih : ∀ p : V, B p p = 1 → WittStmtH σ (hres σ B p))
    (U : Submodule K V) (F : V →ₗ[K] V)
    (hiso : ∀ y ∈ U, ∀ y' ∈ U, B (F y) (F y') = B y y')
    (hinj : ∀ y ∈ U, F y = 0 → y = 0)
    (hrad : ∀ u ∈ U, (∀ y ∈ U, B u y = 0) → u = 0) :
    ∃ g : V ≃ₗ[K] V, (∀ x y, B (g x) (g y) = B x y) ∧ ∀ y ∈ U, g y = F y := by
  by_cases hU : U = ⊥
  · subst hU
    refine ⟨LinearEquiv.refl K V, fun _ _ => rfl, fun y hy => ?_⟩
    rw [Submodule.mem_bot] at hy
    subst hy; simp
  obtain ⟨u₀, hu₀, hu₀0⟩ := (Submodule.ne_bot_iff U).mp hU
  obtain ⟨u, huU, hu⟩ : ∃ u ∈ U, B u u ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hu₀0 (hrad u₀ hu₀ (herm_zero_of_isotropic σ hne hh U hcon u₀ hu₀))
  have hfix : σ (B u u)⁻¹ = (B u u)⁻¹ := by rw [map_inv₀, ← hh u u]
  obtain ⟨a, ha⟩ := exists_norm_eq σ hσ hne _ hfix
  set p : V := a • u with hpdef
  have hpU : p ∈ U := U.smul_mem a huU
  have hp1 : B p p = 1 := by
    simp only [hpdef, map_smul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, RingHom.coe_coe]
    calc σ a * (a * B u u) = (a * σ a) * B u u := by ring
      _ = 1 := by rw [ha]; exact inv_mul_cancel₀ hu
  have hFp : B (F p) (F p) = 1 := by rw [hiso p hpU p hpU]; exact hp1
  obtain ⟨τ, hτ, hτp⟩ := herm_unitary_one σ hσ hne hB hh (F p) p hFp hp1
  let F₁ : V →ₗ[K] V := τ.toLinearMap ∘ₗ F
  have hF1 : ∀ y, F₁ y = τ (F y) := fun y => rfl
  have iso₁ : ∀ y ∈ U, ∀ y' ∈ U, B (F₁ y) (F₁ y') = B y y' := by
    intro y hy y' hy'
    rw [hF1, hF1, hτ, hiso y hy y' hy']
  have inj₁ : ∀ y ∈ U, F₁ y = 0 → y = 0 := by
    intro y hy h
    exact hinj y hy (by simpa [hF1] using h)
  have hF1p : F₁ p = p := by rw [hF1, hτp]
  have hmemV' : ∀ v, v ∈ LinearMap.ker (hl σ B p) ↔ B v p = 0 := by
    intro v; rw [LinearMap.mem_ker, hl_apply]
  have hk := hl_finrank σ hp1
  let F'' : LinearMap.ker (hl σ B p) →ₗ[K] LinearMap.ker (hl σ B p) :=
    hpi σ hp1 ∘ₗ F₁ ∘ₗ (LinearMap.ker (hl σ B p)).subtype
  have hF'' : ∀ y : LinearMap.ker (hl σ B p), (y : V) ∈ U → (F'' y : V) = F₁ y := by
    intro y hy
    have h0 : B (F₁ y) p = 0 := by
      have := iso₁ y hy p hpU
      rw [hF1p] at this
      rw [this]; exact (hmemV' y).mp y.2
    show (hpi σ hp1 (F₁ y) : V) = F₁ y
    rw [hpi_coe, h0]; simp
  obtain ⟨g', hg'iso, hg'U⟩ := ih p hp1 (U.comap (LinearMap.ker (hl σ B p)).subtype) F''
    (by
      intro y hy y' hy'
      rw [hres_apply, hres_apply, hF'' y hy, hF'' y' hy']
      exact iso₁ _ hy _ hy')
    (by
      intro y hy h0
      apply Subtype.ext
      show (y : V) = 0
      apply inj₁ _ hy
      have h3 := hF'' y hy
      rw [h0] at h3
      simpa using h3.symm)
  let g0 : V →ₗ[K] V := (hl σ B p).smulRight p +
    (LinearMap.ker (hl σ B p)).subtype ∘ₗ g'.toLinearMap ∘ₗ hpi σ hp1
  have hg0 : ∀ v, g0 v = (B v p) • p + ((g' (hpi σ hp1 v) : _) : V) := fun v => rfl
  have hdec : ∀ v : V, v = (B v p) • p + (hpi σ hp1 v : V) := by
    intro v; rw [hpi_coe]; simp
  have hker : ∀ v : V, B (hpi σ hp1 v : V) p = 0 := fun v => (hpi σ hp1 v).2
  have hiso' : ∀ v w, B (g0 v) (g0 w) = B v w := by
    intro v w
    have e1 : B v w = B v p * σ (B w p) + B (hpi σ hp1 v : V) (hpi σ hp1 w : V) := by
      conv_lhs => rw [hdec v, hdec w]
      exact herm_expand σ hh hp1 (hker v) (hker w) _ _
    have e2 : B (g0 v) (g0 w) = B v p * σ (B w p) +
        B (g' (hpi σ hp1 v) : V) (g' (hpi σ hp1 w) : V) := by
      rw [hg0, hg0]
      exact herm_expand σ hh hp1 (g' (hpi σ hp1 v)).2 (g' (hpi σ hp1 w)).2 _ _
    rw [e1, e2]
    have h3 : B (g' (hpi σ hp1 v) : V) (g' (hpi σ hp1 w) : V) =
        B (hpi σ hp1 v : V) (hpi σ hp1 w : V) := hg'iso _ _
    rw [h3]
  have hinjg : Function.Injective g0 := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    apply hB.1 v
    intro w
    rw [← hiso', hv]; simp
  have hsurj : Function.Surjective g0 := (LinearMap.injective_iff_surjective).mp hinjg
  let e : V ≃ₗ[K] V := LinearEquiv.ofBijective g0 ⟨hinjg, hsurj⟩
  have he : ∀ v, e v = g0 v := fun v => rfl
  refine ⟨e.trans τ.symm, fun x y => ?_, fun y hy => ?_⟩
  · rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, ← hτ, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply, he, he]
    exact hiso' x y
  · rw [LinearEquiv.trans_apply, he]
    have hmem : (hpi σ hp1 y : V) ∈ U := by
      rw [hpi_coe]; exact U.sub_mem hy (U.smul_mem _ hpU)
    have h1 : ((g' (hpi σ hp1 y) : _) : V) = F₁ y - B y p • p := by
      have := hg'U (hpi σ hp1 y) hmem
      rw [this, hF'' _ hmem, hpi_coe, map_sub, map_smul, hF1p]
    have : g0 y = F₁ y := by
      rw [hg0, h1]; abel
    rw [this, hF1, LinearEquiv.symm_apply_apply]

/-- Witt's theorem (hermitian case), by induction on the dimension and on the codimension. -/
private theorem witt_herm_aux [Finite K] (σ : K ≃+* K) (hσ : ∀ x, σ (σ x) = x)
    (hne : σ ≠ RingEquiv.refl K) : ∀ (n : ℕ) (V : Type v) [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (B : V →ₗ[K] V →ₛₗ[(σ : K →+* K)] K), B.Nondegenerate →
    (∀ x y, B y x = σ (B x y)) → Module.finrank K V = n → WittStmtH σ B := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro V _ _ _ B hB hh hn
  have key : ∀ d : ℕ, ∀ (U : Submodule K V) (F : V →ₗ[K] V),
      Module.finrank K V - Module.finrank K U = d →
      (∀ y ∈ U, ∀ y' ∈ U, B (F y) (F y') = B y y') → (∀ y ∈ U, F y = 0 → y = 0) →
      ∃ g : V ≃ₗ[K] V, (∀ x y, B (g x) (g y) = B x y) ∧ ∀ y ∈ U, g y = F y := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ihd =>
    intro U F hd hiso hinj
    by_cases hrad : ∀ u ∈ U, (∀ y ∈ U, B u y = 0) → u = 0
    · refine herm_nondeg σ hσ hne hB hh ?_ U F hiso hinj hrad
      intro p hp
      exact ihn _ (by have := hl_finrank σ hp; omega) _ (hres σ B p) (hres_nondeg σ hB hh hp)
        (fun u v => by rw [hres_apply, hh]; rfl) rfl
    · push Not at hrad
      obtain ⟨u, hu, h0, hu0⟩ := hrad
      obtain ⟨U', F', hlt, hF', hiso', hinj'⟩ :=
        herm_extend_step σ hσ hne hB hh U F hiso hinj u hu hu0 h0
      have hlt' : Module.finrank K V - Module.finrank K U' < d := by
        have := Submodule.finrank_lt_finrank_of_lt hlt
        have := Submodule.finrank_le U'
        omega
      obtain ⟨g, hg, hgU'⟩ := ihd _ hlt' U' F' rfl hiso' hinj'
      exact ⟨g, hg, fun y hy => by rw [hgU' y (hlt.le hy), hF' y hy]⟩
  intro U F hiso hinj
  exact key _ U F rfl hiso hinj

end WittHerm

/-- Witt's extension theorem for nondegenerate hermitian forms. -/
theorem witt_extension_herm [Finite K] [FiniteDimensional K V] (σ : K ≃+* K)
    (hσ : ∀ x, σ (σ x) = x) (hne : σ ≠ RingEquiv.refl K)
    {B : V →ₗ[K] V →ₛₗ[(σ : K →+* K)] K} (hB : B.Nondegenerate)
    (hh : ∀ x y, B y x = σ (B x y)) (U : Submodule K V) (f : U →ₗ[K] V)
    (hf : Function.Injective f) (hiso : ∀ x y : U, B (f x) (f y) = B x y) :
    ∃ g : V ≃ₗ[K] V, (∀ x y, B (g x) (g y) = B x y) ∧ ∀ u : U, g u = f u := by
  obtain ⟨F, hF⟩ := LinearMap.exists_extend f
  have hFu : ∀ u : U, F u = f u := fun u => by
    simpa using LinearMap.congr_fun hF u
  obtain ⟨g, hg, hgU⟩ := witt_herm_aux σ hσ hne _ V B hB hh rfl U F
    (fun y hy y' hy' => by simpa [hFu ⟨y, hy⟩, hFu ⟨y', hy'⟩] using hiso ⟨y, hy⟩ ⟨y', hy'⟩)
    (fun y hy h0 => by
      have := hf (a₁ := ⟨y, hy⟩) (a₂ := 0) (by simpa [hFu ⟨y, hy⟩] using h0)
      simpa using congrArg Subtype.val this)
  exact ⟨g, hg, fun u => by rw [hgU u u.2, hFu]⟩

/-- Subspaces `U, U'` are in the same orbit of the isometry group of `B`. -/
def SameOrbit (B : LinearMap.BilinForm K V) (U U' : Submodule K V) : Prop :=
  ∃ g : V ≃ₗ[K] V, (∀ x y, B (g x) (g y) = B x y) ∧ U.map (g : V →ₗ[K] V) = U'

/-- The orbit relation of the isometry group of `B` on subspaces. -/
def orbitSetoid (B : LinearMap.BilinForm K V) : Setoid (Submodule K V) where
  r := SameOrbit B
  iseqv := by
    refine ⟨fun U => ⟨LinearEquiv.refl K V, fun _ _ => rfl, by simp⟩, ?_, ?_⟩
    · rintro U U' ⟨g, hg, rfl⟩
      refine ⟨g.symm, fun x y => ?_, ?_⟩
      · simpa using (hg (g.symm x) (g.symm y)).symm
      · ext x; simp [Submodule.mem_map]
    · rintro U U' U'' ⟨g, hg, rfl⟩ ⟨g', hg', rfl⟩
      refine ⟨g.trans g', fun x y => ?_, ?_⟩
      · simp [hg', hg]
      · ext x; simp [Submodule.mem_map]

section OrbitHelpers

/-- Gluing: isometries of the nondegenerate parts and an arbitrary iso of radicals give an
isometry. -/
private theorem glue_isometry {W W' : Type*} [AddCommGroup W] [Module K W] [AddCommGroup W']
    [Module K W'] [FiniteDimensional K W] [FiniteDimensional K W']
    {C : LinearMap.BilinForm K W} {C' : LinearMap.BilinForm K W'} (hC : C.IsRefl) (hC' : C'.IsRefl)
    {W₀ : Submodule K W} {W₀' : Submodule K W'}
    (h : IsCompl (LinearMap.ker C) W₀) (h' : IsCompl (LinearMap.ker C') W₀')
    (hr : Module.finrank K (LinearMap.ker C) = Module.finrank K (LinearMap.ker C'))
    (ψ : W₀ ≃ₗ[K] W₀') (hψ : ∀ x y : W₀, C' (ψ x) (ψ y) = C x y) :
    ∃ g : W ≃ₗ[K] W', ∀ x y, C' (g x) (g y) = C x y := by
  let ρ : LinearMap.ker C ≃ₗ[K] LinearMap.ker C' := LinearEquiv.ofFinrankEq _ _ hr
  have k1 : ∀ r : LinearMap.ker C, ∀ y, C r y = 0 ∧ C y r = 0 := fun r y => by
    have : C r y = 0 := by
      have := r.2; rw [LinearMap.mem_ker] at this; simp [this]
    exact ⟨this, hC _ _ this⟩
  have k2 : ∀ r : LinearMap.ker C', ∀ y, C' r y = 0 ∧ C' y r = 0 := fun r y => by
    have : C' r y = 0 := by
      have := r.2; rw [LinearMap.mem_ker] at this; simp [this]
    exact ⟨this, hC' _ _ this⟩
  let e := Submodule.prodEquivOfIsCompl _ _ h
  let e' := Submodule.prodEquivOfIsCompl _ _ h'
  let g : W ≃ₗ[K] W' := e.symm.trans ((ρ.prodCongr ψ).trans e')
  have hgs : ∀ (r : LinearMap.ker C) (w : W₀), g ((r : W) + w) = (ρ r : W') + ψ w := by
    intro r w
    have : ((r : W) + w) = e (r, w) := rfl
    rw [this]
    simp [g, e']
  refine ⟨g, fun x y => ?_⟩
  obtain ⟨⟨r, w⟩, rfl⟩ := e.surjective x
  obtain ⟨⟨s, v⟩, rfl⟩ := e.surjective y
  have ex : ∀ (r : LinearMap.ker C) (w : W₀), e (r, w) = (r : W) + w := fun _ _ => rfl
  rw [ex, ex, hgs, hgs]
  simp only [map_add, LinearMap.add_apply, (k1 r _).1, (k1 r _).2, (k1 s _).1, (k1 s _).2,
    (k2 (ρ r) _).1, (k2 (ρ r) _).2, (k2 (ρ s) _).1, (k2 (ρ s) _).2, zero_add, add_zero]
  exact hψ w v

/-- The restriction of a reflexive form to a complement of its radical is nondegenerate. -/
private theorem restrict_compl_nondeg {W : Type*} [AddCommGroup W] [Module K W]
    {C : LinearMap.BilinForm K W} (hC : C.IsRefl) {W₀ : Submodule K W}
    (h : IsCompl (LinearMap.ker C) W₀) : (C.restrict W₀).Nondegenerate := by
  have key : ∀ x : W₀, (∀ y : W₀, C x y = 0) → x = 0 := by
    intro x hx
    have hmem : (x : W) ∈ LinearMap.ker C := by
      rw [LinearMap.mem_ker]
      ext y
      have hy : y ∈ (LinearMap.ker C) ⊔ W₀ := by rw [h.sup_eq_top]; trivial
      obtain ⟨r, hr, w, hw, rfl⟩ := Submodule.mem_sup.mp hy
      have hr' : C r = 0 := hr
      have : C x r = 0 := hC _ _ (by simp [hr'])
      simp [this, show C x w = 0 from hx ⟨w, hw⟩]
    have : (x : W) ∈ LinearMap.ker C ⊓ W₀ := ⟨hmem, x.2⟩
    rw [h.inf_eq_bot] at this
    exact Subtype.ext (by simpa using this)
  refine ⟨key, fun y hy => key y fun x => ?_⟩
  exact hC _ _ (hy x)

private theorem isRefl_restrict {W : Type*} [AddCommGroup W] [Module K W]
    {C : LinearMap.BilinForm K W} (hC : C.IsRefl) (U : Submodule K W) : (C.restrict U).IsRefl :=
  fun x y h => hC _ _ h

/-- Subspaces of the same dimension and radical dimension with isometric nondegenerate parts. -/
private theorem same_orbit_of_iso {B : LinearMap.BilinForm K V} (hB : B.Nondegenerate)
    (h : B.IsAlt ∨ (B.IsSymm ∧ (2 : K) ≠ 0)) [FiniteDimensional K V] (U U' : Submodule K V)
    (g : U ≃ₗ[K] U') (hg : ∀ x y, B (g x) (g y) = B x y) : SameOrbit B U U' := by
  obtain ⟨G, hG, hGu⟩ := witt_extension_bilin hB h U (U'.subtype ∘ₗ g.toLinearMap)
    (U'.subtype_injective.comp g.injective) (fun x y => hg x y)
  refine ⟨G, hG, ?_⟩
  ext y
  simp only [Submodule.mem_map, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [hGu ⟨u, hu⟩]
    exact (g ⟨u, hu⟩).2
  · intro hy
    obtain ⟨u, hu⟩ := g.surjective ⟨y, hy⟩
    refine ⟨u, u.2, ?_⟩
    have := hGu u
    simp at this
    rw [this, hu]

private theorem isRefl_of_alt_or_symm {B : LinearMap.BilinForm K V}
    (h : B.IsAlt ∨ (B.IsSymm ∧ (2 : K) ≠ 0)) : B.IsRefl := by
  rcases h with h | ⟨h, _⟩
  · exact h.isRefl
  · exact h.isRefl

/-- The type of a subspace: dimension and radical dimension. -/
private noncomputable def subType (B : LinearMap.BilinForm K V) (U : Submodule K V) : ℕ × ℕ :=
  (Module.finrank K U, Module.finrank K (LinearMap.ker (B.restrict U)))

private theorem subType_mem [FiniteDimensional K V] (B : LinearMap.BilinForm K V)
    (U : Submodule K V) : subType B U ∈ (Finset.range (Module.finrank K V + 1)) ×ˢ
      (Finset.range (Module.finrank K V + 1)) := by
  have h1 : Module.finrank K U ≤ Module.finrank K V := Submodule.finrank_le U
  have h2 : Module.finrank K (LinearMap.ker (B.restrict U)) ≤ Module.finrank K U :=
    Submodule.finrank_le _
  simp only [subType, Finset.mem_product, Finset.mem_range]
  omega

private theorem finrank_compl_eq {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {R W₀ : Submodule K W} (h : IsCompl R W₀) :
    Module.finrank K W₀ = Module.finrank K W - Module.finrank K R := by
  have := Submodule.finrank_add_eq_of_isCompl h
  omega

/-- Alternating case: same type implies same orbit. -/
private theorem alt_sameOrbit_of_type [FiniteDimensional K V] {B : LinearMap.BilinForm K V}
    (hB : B.Nondegenerate) (hA : B.IsAlt) (U U' : Submodule K V) (h : subType B U = subType B U') :
    SameOrbit B U U' := by
  simp only [subType, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have rU : (B.restrict U).IsRefl := isRefl_restrict hA.isRefl U
  have rU' : (B.restrict U').IsRefl := isRefl_restrict hA.isRefl U'
  obtain ⟨W₀, hW⟩ := Submodule.exists_isCompl (LinearMap.ker (B.restrict U))
  obtain ⟨W₀', hW'⟩ := Submodule.exists_isCompl (LinearMap.ker (B.restrict U'))
  have nd := restrict_compl_nondeg rU hW
  have nd' := restrict_compl_nondeg rU' hW'
  have al : ((B.restrict U).restrict W₀).IsAlt := fun x => hA _
  have al' : ((B.restrict U').restrict W₀').IsAlt := fun x => hA _
  have hd : Module.finrank K W₀ = Module.finrank K W₀' := by
    rw [finrank_compl_eq hW, finrank_compl_eq hW', h1, h2]
  obtain ⟨ψ, hψ⟩ := alt_isometry_aux _ W₀ W₀' _ _ nd nd' al al' rfl hd.symm
  obtain ⟨g, hg⟩ := glue_isometry rU rU' hW hW' h2 ψ hψ
  exact same_orbit_of_iso hB (Or.inl hA) U U' g hg

/-- Counting: if a finite-valued invariant determines the class, the number of classes is bounded. -/
private theorem card_quotient_le_alt {α T : Type*} [Nonempty α] [Finite T] (s : Setoid α)
    (t : α → T) (h : ∀ a b, t a = t b → s.r a b) : Nat.card (Quotient s) ≤ Nat.card T := by
  classical
  let r : T → α := fun τ => if hτ : ∃ a, t a = τ then hτ.choose else Classical.arbitrary α
  have hr : ∀ a, t (r (t a)) = t a := by
    intro a
    have hτ : ∃ a', t a' = t a := ⟨a, rfl⟩
    simp only [r, dif_pos hτ]
    exact hτ.choose_spec
  have : Function.Surjective (fun τ => (Quotient.mk s (r τ))) := by
    intro q
    obtain ⟨a, rfl⟩ := Quotient.exists_rep q
    exact ⟨t a, Quotient.sound (h _ _ (hr a))⟩
  exact Nat.card_le_card_of_surjective _ this

private theorem card_quotient_le_two {α T : Type*} [Nonempty α] [Finite T] (s : Setoid α)
    (t : α → T) (h : ∀ a b c, t a = t b → t b = t c → s.r a b ∨ s.r a c ∨ s.r b c) :
    Nat.card (Quotient s) ≤ 2 * Nat.card T := by
  classical
  let r0 : T → α := fun τ => if hτ : ∃ a, t a = τ then hτ.choose else Classical.arbitrary α
  have hr0 : ∀ a, t (r0 (t a)) = t a := by
    intro a
    have hτ : ∃ a', t a' = t a := ⟨a, rfl⟩
    simp only [r0, dif_pos hτ]
    exact hτ.choose_spec
  let r1 : T → α := fun τ =>
    if hτ : ∃ a, t a = τ ∧ ¬ s.r a (r0 τ) then hτ.choose else r0 τ
  let f : T × Bool → Quotient s := fun p => Quotient.mk s (if p.2 then r1 p.1 else r0 p.1)
  have hf : Function.Surjective f := by
    intro q
    obtain ⟨a, rfl⟩ := Quotient.exists_rep q
    by_cases h0 : s.r a (r0 (t a))
    · exact ⟨(t a, false), Quotient.sound (s.symm h0)⟩
    · have hτ : ∃ a', t a' = t a ∧ ¬ s.r a' (r0 (t a)) := ⟨a, rfl, h0⟩
      have h1 : t (r1 (t a)) = t a ∧ ¬ s.r (r1 (t a)) (r0 (t a)) := by
        simp only [r1, dif_pos hτ]
        exact hτ.choose_spec
      by_cases h2 : s.r a (r1 (t a))
      · exact ⟨(t a, true), Quotient.sound (s.symm h2)⟩
      · exfalso
        rcases h a (r0 (t a)) (r1 (t a)) (hr0 a).symm ((hr0 a).trans h1.1.symm) with h3 | h3 | h3
        · exact h0 h3
        · exact h2 h3
        · exact h1.2 (s.symm h3)
  have := Nat.card_le_card_of_surjective f hf
  have hc : Nat.card (T × Bool) = 2 * Nat.card T := by
    rw [Nat.card_prod]; simp [mul_comm]
  omega

private theorem transport_props {W W₁ : Type*} [AddCommGroup W] [Module K W] [AddCommGroup W₁]
    [Module K W₁] (e : W ≃ₗ[K] W₁) {C : LinearMap.BilinForm K W} (hn : C.Nondegenerate)
    (hs : C.IsSymm) :
    (C.compl₁₂ (e.symm : W₁ →ₗ[K] W) (e.symm : W₁ →ₗ[K] W)).Nondegenerate ∧
      LinearMap.BilinForm.IsSymm (C.compl₁₂ (e.symm : W₁ →ₗ[K] W) (e.symm : W₁ →ₗ[K] W)) := by
  refine ⟨⟨fun x hx => ?_, fun x hx => ?_⟩, ⟨fun x y => ?_⟩⟩
  · have : e.symm x = 0 := hn.1 _ fun y => by simpa using hx (e y)
    simpa using this
  · have : e.symm x = 0 := hn.2 _ fun y => by simpa using hx (e y)
    simpa using this
  · simp [hs.eq]

private theorem iso_of_bilinEquiv {Wi Wj W₁ : Type*} [AddCommGroup Wi] [Module K Wi]
    [AddCommGroup Wj] [Module K Wj] [AddCommGroup W₁] [Module K W₁]
    (ei : Wi ≃ₗ[K] W₁) (ej : Wj ≃ₗ[K] W₁) (Ci : LinearMap.BilinForm K Wi)
    (Cj : LinearMap.BilinForm K Wj) (g : W₁ ≃ₗ[K] W₁)
    (hg : ∀ x y, Cj.compl₁₂ (ej.symm : W₁ →ₗ[K] Wj) (ej.symm : W₁ →ₗ[K] Wj) x y =
      Ci.compl₁₂ (ei.symm : W₁ →ₗ[K] Wi) (ei.symm : W₁ →ₗ[K] Wi) (g x) (g y)) :
    ∃ ψ : Wj ≃ₗ[K] Wi, ∀ x y, Ci (ψ x) (ψ y) = Cj x y := by
  refine ⟨ej.trans (g.trans ei.symm), fun x y => ?_⟩
  have := hg (ej x) (ej y)
  simp at this
  simpa using this.symm

private theorem symm_three [Finite K] (h2 : (2 : K) ≠ 0) {W₁ W₂ W₃ : Type*} [AddCommGroup W₁]
    [Module K W₁] [AddCommGroup W₂] [Module K W₂] [AddCommGroup W₃] [Module K W₃]
    [FiniteDimensional K W₁] [FiniteDimensional K W₂] [FiniteDimensional K W₃]
    {C₁ : LinearMap.BilinForm K W₁} {C₂ : LinearMap.BilinForm K W₂}
    {C₃ : LinearMap.BilinForm K W₃} (n₁ : C₁.Nondegenerate) (n₂ : C₂.Nondegenerate)
    (n₃ : C₃.Nondegenerate) (s₁ : C₁.IsSymm) (s₂ : C₂.IsSymm) (s₃ : C₃.IsSymm)
    (d₂ : Module.finrank K W₂ = Module.finrank K W₁)
    (d₃ : Module.finrank K W₃ = Module.finrank K W₁) :
    (∃ ψ : W₂ ≃ₗ[K] W₁, ∀ x y, C₁ (ψ x) (ψ y) = C₂ x y) ∨
    (∃ ψ : W₃ ≃ₗ[K] W₁, ∀ x y, C₁ (ψ x) (ψ y) = C₃ x y) ∨
    (∃ ψ : W₃ ≃ₗ[K] W₂, ∀ x y, C₂ (ψ x) (ψ y) = C₃ x y) := by
  let e₁ : W₁ ≃ₗ[K] W₁ := LinearEquiv.refl K W₁
  let e₂ : W₂ ≃ₗ[K] W₁ := LinearEquiv.ofFinrankEq _ _ d₂
  let e₃ : W₃ ≃ₗ[K] W₁ := LinearEquiv.ofFinrankEq _ _ d₃
  obtain ⟨m₁, t₁⟩ := transport_props e₁ n₁ s₁
  obtain ⟨m₂, t₂⟩ := transport_props e₂ n₂ s₂
  obtain ⟨m₃, t₃⟩ := transport_props e₃ n₃ s₃
  rcases symmetric_two_classes h2 m₁ m₂ m₃ t₁ t₂ t₃ with ⟨g, hg⟩ | ⟨g, hg⟩ | ⟨g, hg⟩
  · exact Or.inl (iso_of_bilinEquiv e₁ e₂ C₁ C₂ g hg)
  · exact Or.inr (Or.inl (iso_of_bilinEquiv e₁ e₃ C₁ C₃ g hg))
  · exact Or.inr (Or.inr (iso_of_bilinEquiv e₂ e₃ C₂ C₃ g hg))

/-- Symmetric case: among three subspaces of the same type, two are in the same orbit. -/
private theorem symm_orbit_three [Finite K] [FiniteDimensional K V] (h2 : (2 : K) ≠ 0)
    {B : LinearMap.BilinForm K V} (hB : B.Nondegenerate) (hS : B.IsSymm)
    (U₁ U₂ U₃ : Submodule K V) (h12 : subType B U₁ = subType B U₂)
    (h23 : subType B U₂ = subType B U₃) :
    SameOrbit B U₁ U₂ ∨ SameOrbit B U₁ U₃ ∨ SameOrbit B U₂ U₃ := by
  have hR : B.IsRefl := hS.isRefl
  have h : B.IsAlt ∨ (B.IsSymm ∧ (2 : K) ≠ 0) := Or.inr ⟨hS, h2⟩
  simp only [subType, Prod.mk.injEq] at h12 h23
  obtain ⟨a1, a2⟩ := h12
  obtain ⟨b1, b2⟩ := h23
  obtain ⟨W₁, hW₁⟩ := Submodule.exists_isCompl (LinearMap.ker (B.restrict U₁))
  obtain ⟨W₂, hW₂⟩ := Submodule.exists_isCompl (LinearMap.ker (B.restrict U₂))
  obtain ⟨W₃, hW₃⟩ := Submodule.exists_isCompl (LinearMap.ker (B.restrict U₃))
  have n₁ := restrict_compl_nondeg (isRefl_restrict hR U₁) hW₁
  have n₂ := restrict_compl_nondeg (isRefl_restrict hR U₂) hW₂
  have n₃ := restrict_compl_nondeg (isRefl_restrict hR U₃) hW₃
  have s₁ : ((B.restrict U₁).restrict W₁).IsSymm := ⟨fun x y => hS.eq _ _⟩
  have s₂ : ((B.restrict U₂).restrict W₂).IsSymm := ⟨fun x y => hS.eq _ _⟩
  have s₃ : ((B.restrict U₃).restrict W₃).IsSymm := ⟨fun x y => hS.eq _ _⟩
  have d₂ : Module.finrank K W₂ = Module.finrank K W₁ := by
    rw [finrank_compl_eq hW₂, finrank_compl_eq hW₁, a1, a2]
  have d₃ : Module.finrank K W₃ = Module.finrank K W₁ := by
    rw [finrank_compl_eq hW₃, finrank_compl_eq hW₁, ← b1, ← b2, a1, a2]
  have pair : ∀ (U U' : Submodule K V) (W W' : Submodule K _)
      (hW : IsCompl (LinearMap.ker (B.restrict U)) W) (hW' : IsCompl (LinearMap.ker (B.restrict U')) W')
      (hr : Module.finrank K (LinearMap.ker (B.restrict U)) =
        Module.finrank K (LinearMap.ker (B.restrict U')))
      (ψ : W ≃ₗ[K] W'), (∀ x y, (B.restrict U').restrict W' (ψ x) (ψ y) =
        (B.restrict U).restrict W x y) → SameOrbit B U U' := by
    intro U U' W W' hW hW' hr ψ hψ
    obtain ⟨g, hg⟩ := glue_isometry (isRefl_restrict hR U) (isRefl_restrict hR U') hW hW' hr ψ hψ
    exact same_orbit_of_iso hB h U U' g hg
  have r12 := a2
  have r13 := a2.trans b2
  rcases symm_three h2 n₁ n₂ n₃ s₁ s₂ s₃ d₂ d₃ with ⟨ψ, hψ⟩ | ⟨ψ, hψ⟩ | ⟨ψ, hψ⟩
  · exact Or.inl ((orbitSetoid B).symm (pair U₂ U₁ W₂ W₁ hW₂ hW₁ a2.symm ψ hψ))
  · exact Or.inr (Or.inl ((orbitSetoid B).symm (pair U₃ U₁ W₃ W₁ hW₃ hW₁ r13.symm ψ hψ)))
  · exact Or.inr (Or.inr ((orbitSetoid B).symm (pair U₃ U₂ W₃ W₂ hW₃ hW₂ b2.symm ψ hψ)))

end OrbitHelpers

/-- The isometry group of a nondegenerate alternating form on `K^n` has at most `(n+1)²` orbits
on subspaces (type = (dimension, radical dimension)). -/
theorem subspaceOrbits_le_alt [Finite K] [FiniteDimensional K V] {B : LinearMap.BilinForm K V}
    (hB : B.Nondegenerate) (hA : B.IsAlt) :
    Nat.card (Quotient (orbitSetoid B)) ≤ (Module.finrank K V + 1) ^ 2 := by
  let T := ↥((Finset.range (Module.finrank K V + 1)) ×ˢ (Finset.range (Module.finrank K V + 1)))
  have hT : Nat.card T = (Module.finrank K V + 1) ^ 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_product]; simp [sq]
  have := card_quotient_le_alt (orbitSetoid B) (T := T) (fun U => ⟨subType B U, subType_mem B U⟩)
    (fun U U' h => alt_sameOrbit_of_type hB hA U U' (congrArg Subtype.val h))
  rwa [hT] at this

/-- The isometry group of a nondegenerate symmetric form (odd characteristic) has at most
`2 (n+1)²` orbits on subspaces (type = (dimension, radical dimension, class of the nondegenerate
quotient)). -/
theorem subspaceOrbits_le_symm [Finite K] [FiniteDimensional K V] (h2 : (2 : K) ≠ 0)
    {B : LinearMap.BilinForm K V} (hB : B.Nondegenerate) (hS : B.IsSymm) :
    Nat.card (Quotient (orbitSetoid B)) ≤ 2 * (Module.finrank K V + 1) ^ 2 := by
  let T := ↥((Finset.range (Module.finrank K V + 1)) ×ˢ (Finset.range (Module.finrank K V + 1)))
  have hT : Nat.card T = (Module.finrank K V + 1) ^ 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_product]; simp [sq]
  have := card_quotient_le_two (orbitSetoid B) (T := T) (fun U => ⟨subType B U, subType_mem B U⟩)
    (fun U₁ U₂ U₃ h12 h23 => symm_orbit_three h2 hB hS U₁ U₂ U₃ (congrArg Subtype.val h12)
      (congrArg Subtype.val h23))
  rwa [hT] at this

section QuadOrbits

/-- Subspaces `U, U'` are in the same orbit of the isometry group of the quadratic form `Q`. -/
def QSameOrbit (Q : QuadraticForm K V) (U U' : Submodule K V) : Prop :=
  ∃ g : V ≃ₗ[K] V, (∀ x, Q (g x) = Q x) ∧ U.map (g : V →ₗ[K] V) = U'

/-- The orbit relation of the isometry group of `Q` on subspaces. -/
def qOrbitSetoid (Q : QuadraticForm K V) : Setoid (Submodule K V) where
  r := QSameOrbit Q
  iseqv := by
    refine ⟨fun U => ⟨LinearEquiv.refl K V, fun _ => rfl, by simp⟩, ?_, ?_⟩
    · rintro U U' ⟨g, hg, rfl⟩
      refine ⟨g.symm, fun x => ?_, ?_⟩
      · simpa using (hg (g.symm x)).symm
      · ext x; simp [Submodule.mem_map]
    · rintro U U' U'' ⟨g, hg, rfl⟩ ⟨g', hg', rfl⟩
      refine ⟨g.trans g', fun x => ?_, ?_⟩
      · simp [hg', hg]
      · ext x; simp [Submodule.mem_map]

/-- Isometric subspaces of a quadratic space with nondegenerate polar form are in the same orbit
(Witt). -/
theorem qSameOrbit_of_iso [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) (U U' : Submodule K V) (g : U ≃ₗ[K] U')
    (hg : ∀ x : U, Q (g x) = Q x) : QSameOrbit Q U U' := by
  obtain ⟨G, hG, hGu⟩ := witt_extension_quad hQ U (U'.subtype ∘ₗ g.toLinearMap)
    (U'.subtype_injective.comp g.injective) (fun x => hg x)
  refine ⟨G, hG, ?_⟩
  ext y
  simp only [Submodule.mem_map, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [hGu ⟨u, hu⟩]
    exact (g ⟨u, hu⟩).2
  · intro hy
    obtain ⟨u, hu⟩ := g.surjective ⟨y, hy⟩
    refine ⟨u, u.2, ?_⟩
    have := hGu u
    simp at this
    rw [this, hu]

/-- Gluing an isometry of complements of the radicals and an isometry of the radicals. -/
theorem glue_quad {A A' : Type*} [AddCommGroup A] [Module K A] [AddCommGroup A'] [Module K A']
    (Q : QuadraticForm K A) (Q' : QuadraticForm K A') {R W : Submodule K A}
    {R' W' : Submodule K A'} (h : IsCompl R W) (h' : IsCompl R' W')
    (hR : ∀ r ∈ R, ∀ y, Q.polarBilin r y = 0) (hR' : ∀ r ∈ R', ∀ y, Q'.polarBilin r y = 0)
    (ρ : R ≃ₗ[K] R') (hρ : ∀ r, Q' (ρ r) = Q r) (ψ : W ≃ₗ[K] W') (hψ : ∀ w, Q' (ψ w) = Q w) :
    ∃ g : A ≃ₗ[K] A', ∀ x, Q' (g x) = Q x := by
  let e := Submodule.prodEquivOfIsCompl _ _ h
  let e' := Submodule.prodEquivOfIsCompl _ _ h'
  let g : A ≃ₗ[K] A' := e.symm.trans ((ρ.prodCongr ψ).trans e')
  refine ⟨g, fun x => ?_⟩
  obtain ⟨⟨r, w⟩, rfl⟩ := e.surjective x
  have hg : g (e (r, w)) = (ρ r : A') + ψ w := by simp [g, e']
  have ex : e (r, w) = (r : A) + w := rfl
  rw [hg, ex, QuadraticMap.map_add Q', QuadraticMap.map_add Q]
  have h1 : QuadraticMap.polar Q' (ρ r : A') (ψ w : A') = 0 := by
    have := hR' _ (ρ r).2 (ψ w : A')
    simpa [QuadraticMap.polarBilin_apply_apply] using this
  have h2 : QuadraticMap.polar Q (r : A) (w : A) = 0 := by
    have := hR _ r.2 (w : A)
    simpa [QuadraticMap.polarBilin_apply_apply] using this
  rw [h1, h2]
  have a1 := hρ r
  have a2 := hψ w
  rw [a1, a2]

theorem exists_one_of_ne_zero {M : Type*} [AddCommGroup M] [Module K M] (l : M →ₗ[K] K)
    (hl : l ≠ 0) : ∃ m, l m = 1 := by
  obtain ⟨x, hx⟩ : ∃ x, l x ≠ 0 := by
    by_contra hcon; push Not at hcon; exact hl (LinearMap.ext hcon)
  exact ⟨(l x)⁻¹ • x, by simp [hx]⟩

theorem finrank_ker_succ {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (l : M →ₗ[K] K) (m : M) (hm : l m = 1) :
    Module.finrank K (LinearMap.ker l) + 1 = Module.finrank K M := by
  have hs : Function.Surjective l := fun c => ⟨c • m, by simp [hm]⟩
  have := LinearMap.finrank_range_add_finrank_ker l
  rw [LinearMap.range_eq_top.2 hs, finrank_top, Module.finrank_self] at this
  omega

/-- A quadratic form with zero polar form in characteristic two is the square of a linear
functional (finite field). -/
theorem exists_functional_sq [Finite K] (h2 : (2 : K) = 0) {M : Type*} [AddCommGroup M]
    [Module K M] (Q : QuadraticForm K M) (hp : ∀ x y, Q.polarBilin x y = 0) :
    ∃ l : M →ₗ[K] K, ∀ x, l x ^ 2 = Q x := by
  have sq_add : ∀ a b : K, (a + b) ^ 2 = a ^ 2 + b ^ 2 := fun a b => by
    have : (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * a * b := by ring
    rw [this, h2]; ring
  have inj : ∀ a b : K, a ^ 2 = b ^ 2 → a = b := fun a b h => by
    have : (a - b) ^ 2 = 0 := by linear_combination h + (b ^ 2 - a * b) * h2
    have := pow_eq_zero_iff (two_ne_zero) |>.1 this
    exact sub_eq_zero.1 this
  have hfr : Function.Bijective (fun x : K => x ^ 2) :=
    (Finite.injective_iff_bijective).1 (fun a b h => inj a b h)
  have hs : ∀ x, ∃ t : K, t ^ 2 = Q x := fun x => hfr.2 (Q x)
  choose s hs using hs
  have hadd : ∀ x y, Q (x + y) = Q x + Q y := fun x y => by
    have := hp x y
    simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar] at this
    linear_combination this
  refine ⟨{ toFun := s, map_add' := fun x y => inj _ _ ?_, map_smul' := fun c x => inj _ _ ?_ },
    hs⟩
  · rw [sq_add, hs, hs, hs, hadd]
  · simp only [RingHom.id_apply, smul_eq_mul, mul_pow, hs, QuadraticMap.map_smul]; ring

/-- Two nonzero linear functionals on spaces of equal dimension are intertwined by an
isomorphism. -/
theorem exists_equiv_functional {A B : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B]
    [Module K B] [FiniteDimensional K A] [FiniteDimensional K B] (la : A →ₗ[K] K)
    (lb : B →ₗ[K] K) (ha : la ≠ 0) (hb : lb ≠ 0)
    (hd : Module.finrank K A = Module.finrank K B) :
    ∃ ρ : A ≃ₗ[K] B, ∀ x, lb (ρ x) = la x := by
  obtain ⟨a0, ha0⟩ := exists_one_of_ne_zero la ha
  obtain ⟨b0, hb0⟩ := exists_one_of_ne_zero lb hb
  have e0 : LinearMap.ker la ≃ₗ[K] LinearMap.ker lb :=
    LinearEquiv.ofFinrankEq _ _ (by have := finrank_ker_succ la a0 ha0; have := finrank_ker_succ lb b0 hb0; omega)
  let Pa : A →ₗ[K] LinearMap.ker la :=
    (LinearMap.id - la.smulRight a0).codRestrict (LinearMap.ker la) (fun x => by
      simp [LinearMap.mem_ker, ha0])
  let Pb : B →ₗ[K] LinearMap.ker lb :=
    (LinearMap.id - lb.smulRight b0).codRestrict (LinearMap.ker lb) (fun x => by
      simp [LinearMap.mem_ker, hb0])
  let ρ0 : A →ₗ[K] B := (LinearMap.ker lb).subtype ∘ₗ e0.toLinearMap ∘ₗ Pa + la.smulRight b0
  let σ0 : B →ₗ[K] A := (LinearMap.ker la).subtype ∘ₗ e0.symm.toLinearMap ∘ₗ Pb + lb.smulRight a0
  have hPaV : ∀ x, ((Pa x : LinearMap.ker la) : A) = x - la x • a0 := fun x => rfl
  have hPbV : ∀ y, ((Pb y : LinearMap.ker lb) : B) = y - lb y • b0 := fun x => rfl
  have hPb : ∀ k : LinearMap.ker lb, ∀ c : K, Pb ((k : B) + c • b0) = k := by
    intro k c
    apply Subtype.ext
    have := k.2; rw [LinearMap.mem_ker] at this
    simp [hPbV, this, hb0]
  have hPa : ∀ k : LinearMap.ker la, ∀ c : K, Pa ((k : A) + c • a0) = k := by
    intro k c
    apply Subtype.ext
    have := k.2; rw [LinearMap.mem_ker] at this
    simp [hPaV, this, ha0]
  have lρ : ∀ x, lb (ρ0 x) = la x := by
    intro x
    have := (e0 (Pa x)).2; rw [LinearMap.mem_ker] at this
    simp [ρ0, this, hb0]
  have lσ : ∀ y, la (σ0 y) = lb y := by
    intro y
    have := (e0.symm (Pb y)).2; rw [LinearMap.mem_ker] at this
    simp [σ0, this, ha0]
  have h1 : ∀ x, σ0 (ρ0 x) = x := by
    intro x
    have hx : ρ0 x = ((e0 (Pa x) : LinearMap.ker lb) : B) + la x • b0 := by simp [ρ0]
    have : σ0 (ρ0 x) = ((e0.symm (Pb (ρ0 x)) : LinearMap.ker la) : A) + lb (ρ0 x) • a0 := by
      simp [σ0]
    have e1 : Pb (ρ0 x) = e0 (Pa x) := by rw [hx]; exact hPb _ _
    rw [this, e1, LinearEquiv.symm_apply_apply, lρ]
    simp [hPaV]
  have h2 : ∀ y, ρ0 (σ0 y) = y := by
    intro y
    have hx : σ0 y = ((e0.symm (Pb y) : LinearMap.ker la) : A) + lb y • a0 := by simp [σ0]
    have : ρ0 (σ0 y) = ((e0 (Pa (σ0 y)) : LinearMap.ker lb) : B) + la (σ0 y) • b0 := by
      simp [ρ0]
    have e1 : Pa (σ0 y) = e0.symm (Pb y) := by rw [hx]; exact hPa _ _
    rw [this, e1, LinearEquiv.apply_symm_apply, lσ]
    simp [hPbV]
  exact ⟨LinearEquiv.ofLinear ρ0 σ0 (LinearMap.ext h2) (LinearMap.ext h1), fun x => lρ x⟩

/-- Two quadratic forms with zero polar form on spaces of equal dimension, both identically zero
or both not, are isometric (over a finite field; in odd characteristic they are always zero). -/
theorem radical_iso [Finite K] {A B : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B]
    [Module K B] [FiniteDimensional K A] [FiniteDimensional K B] (Qa : QuadraticForm K A)
    (Qb : QuadraticForm K B) (pa : ∀ x y, Qa.polarBilin x y = 0) (pb : ∀ x y, Qb.polarBilin x y = 0)
    (hd : Module.finrank K A = Module.finrank K B)
    (hz : (∀ x, Qa x = 0) ↔ ∀ y, Qb y = 0) : ∃ ρ : A ≃ₗ[K] B, ∀ x, Qb (ρ x) = Qa x := by
  classical
  by_cases hza : ∀ x, Qa x = 0
  · obtain ρ := LinearEquiv.ofFinrankEq A B hd
    exact ⟨ρ, fun x => by rw [hza, hz.1 hza]⟩
  · have hzb : ¬ ∀ y, Qb y = 0 := fun h => hza (hz.2 h)
    have h2 : (2 : K) = 0 := by
      by_contra h2
      apply hza
      intro x
      have := pa x x
      simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, two_smul] at this
      have h' : (2 : K) * Qa x = 0 := by simpa [two_mul] using this
      exact (mul_eq_zero.1 h').resolve_left h2
    obtain ⟨la, hla⟩ := exists_functional_sq h2 Qa pa
    obtain ⟨lb, hlb⟩ := exists_functional_sq h2 Qb pb
    have nza : la ≠ 0 := by
      intro h; apply hza; intro x; rw [← hla, h]; simp
    have nzb : lb ≠ 0 := by
      intro h; apply hzb; intro x; rw [← hlb, h]; simp
    obtain ⟨ρ, hρ⟩ := exists_equiv_functional la lb nza nzb hd
    exact ⟨ρ, fun x => by rw [← hlb, ← hla, hρ]⟩

end QuadOrbits

section QuadOrbits2

theorem qpolar_comp {W W₁ : Type*} [AddCommGroup W] [Module K W] [AddCommGroup W₁] [Module K W₁]
    (F : QuadraticForm K W) (e : W ≃ₗ[K] W₁) :
    (F.comp (e.symm : W₁ →ₗ[K] W)).polarBilin =
      F.polarBilin.compl₁₂ (e.symm : W₁ →ₗ[K] W) (e.symm : W₁ →ₗ[K] W) := by
  ext x y
  simp [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]

theorem quad_transport_nondeg {X W₁ : Type*} [AddCommGroup X] [Module K X] [AddCommGroup W₁]
    [Module K W₁] (F : QuadraticForm K X) (e : X ≃ₗ[K] W₁) (hn : F.polarBilin.Nondegenerate) :
    (F.comp (e.symm : W₁ →ₗ[K] X)).polarBilin.Nondegenerate := by
  rw [qpolar_comp F e]
  exact (transport_props e hn (q_polarBilin_isSymm F)).1

theorem quad_iso_of_equiv {X Y W₁ : Type*} [AddCommGroup X] [Module K X] [AddCommGroup Y]
    [Module K Y] [AddCommGroup W₁] [Module K W₁]
    (F : QuadraticForm K X) (G : QuadraticForm K Y) (eX : X ≃ₗ[K] W₁) (eY : Y ≃ₗ[K] W₁)
    (h : QuadEquiv (F.comp (eX.symm : W₁ →ₗ[K] X)) (G.comp (eY.symm : W₁ →ₗ[K] Y))) :
    ∃ ψ : Y ≃ₗ[K] X, ∀ y, F (ψ y) = G y := by
  obtain ⟨g, hg⟩ := h
  refine ⟨eY.trans (g.trans eX.symm), fun y => ?_⟩
  have := hg (eY y)
  simpa using this.symm

/-- Among three nondegenerate quadratic spaces of the same dimension, two are isometric. -/
theorem quad_three [Finite K] {W₁ W₂ W₃ : Type*} [AddCommGroup W₁] [Module K W₁]
    [AddCommGroup W₂] [Module K W₂] [AddCommGroup W₃] [Module K W₃]
    [FiniteDimensional K W₁] [FiniteDimensional K W₂] [FiniteDimensional K W₃]
    {F₁ : QuadraticForm K W₁} {F₂ : QuadraticForm K W₂} {F₃ : QuadraticForm K W₃}
    (n₁ : F₁.polarBilin.Nondegenerate) (n₂ : F₂.polarBilin.Nondegenerate)
    (n₃ : F₃.polarBilin.Nondegenerate)
    (d₂ : Module.finrank K W₂ = Module.finrank K W₁)
    (d₃ : Module.finrank K W₃ = Module.finrank K W₁) :
    (∃ ψ : W₂ ≃ₗ[K] W₁, ∀ x, F₁ (ψ x) = F₂ x) ∨ (∃ ψ : W₃ ≃ₗ[K] W₁, ∀ x, F₁ (ψ x) = F₃ x) ∨
    (∃ ψ : W₃ ≃ₗ[K] W₂, ∀ x, F₂ (ψ x) = F₃ x) := by
  let e₁ : W₁ ≃ₗ[K] W₁ := LinearEquiv.refl K W₁
  let e₂ : W₂ ≃ₗ[K] W₁ := LinearEquiv.ofFinrankEq _ _ d₂
  let e₃ : W₃ ≃ₗ[K] W₁ := LinearEquiv.ofFinrankEq _ _ d₃
  rcases quadratic_two_classes (quad_transport_nondeg F₁ e₁ n₁) (quad_transport_nondeg F₂ e₂ n₂)
    (quad_transport_nondeg F₃ e₃ n₃) with h | h | h
  · exact Or.inl (quad_iso_of_equiv F₁ F₂ e₁ e₂ h)
  · exact Or.inr (Or.inl (quad_iso_of_equiv F₁ F₃ e₁ e₃ h))
  · exact Or.inr (Or.inr (quad_iso_of_equiv F₂ F₃ e₂ e₃ h))

/-- The restriction of `Q` to a subspace. -/
abbrev subQ (Q : QuadraticForm K V) (U : Submodule K V) : QuadraticForm K U := Q.comp U.subtype

open Classical in
/-- The orbit type of a subspace: dimension, dimension of the radical of the polar form, and
whether `Q` vanishes on the radical. -/
noncomputable def qType (Q : QuadraticForm K V) (U : Submodule K V) : ℕ × ℕ × Bool :=
  (Module.finrank K U, Module.finrank K (LinearMap.ker (subQ Q U).polarBilin),
    decide (∀ r ∈ LinearMap.ker (subQ Q U).polarBilin, subQ Q U r = 0))

theorem subQ_polar (Q : QuadraticForm K V) (U : Submodule K V) (x y : U) :
    (subQ Q U).polarBilin x y = Q.polarBilin x y := by
  simp [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]

/-- Same type and isometric complements of the radical give the same orbit. -/
theorem q_pair_orbit [Finite K] [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) (U U' : Submodule K V) (h : qType Q U = qType Q U')
    (W : Submodule K U) (W' : Submodule K U')
    (hW : IsCompl (LinearMap.ker (subQ Q U).polarBilin) W)
    (hW' : IsCompl (LinearMap.ker (subQ Q U').polarBilin) W')
    (ψ : W ≃ₗ[K] W') (hψ : ∀ w : W, subQ Q U' (ψ w : U') = subQ Q U (w : U)) :
    QSameOrbit Q U U' := by
  classical
  simp only [qType, Prod.mk.injEq, decide_eq_decide] at h
  obtain ⟨h1, h2, h3⟩ := h
  let R := LinearMap.ker (subQ Q U).polarBilin
  let R' := LinearMap.ker (subQ Q U').polarBilin
  have pa : ∀ x y : R, ((subQ Q U).comp R.subtype).polarBilin x y = 0 := fun x y => by
    have e : ((subQ Q U).comp R.subtype).polarBilin x y =
        (subQ Q U).polarBilin (x : U) (y : U) := by
      simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comp]; rfl
    have h0 : (subQ Q U).polarBilin (x : U) = 0 := x.2
    rw [e, h0]; exact LinearMap.zero_apply _
  have pb : ∀ x y : R', ((subQ Q U').comp R'.subtype).polarBilin x y = 0 := fun x y => by
    have e : ((subQ Q U').comp R'.subtype).polarBilin x y =
        (subQ Q U').polarBilin (x : U') (y : U') := by
      simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comp]; rfl
    have h0 : (subQ Q U').polarBilin (x : U') = 0 := x.2
    rw [e, h0]; exact LinearMap.zero_apply _
  have hd : Module.finrank K R = Module.finrank K R' := h2
  obtain ⟨ρ, hρ⟩ := radical_iso ((subQ Q U).comp R.subtype) ((subQ Q U').comp R'.subtype) pa pb hd
    (by
      constructor
      · intro hz y; exact (h3.1 (fun r hr => hz ⟨r, hr⟩)) y.1 y.2
      · intro hz x; exact (h3.2 (fun r hr => hz ⟨r, hr⟩)) x.1 x.2)
  have hRa : ∀ r ∈ R, ∀ y, (subQ Q U).polarBilin r y = 0 := fun r hr y => by
    have : (subQ Q U).polarBilin r = 0 := hr
    simp [this]
  have hRb : ∀ r ∈ R', ∀ y, (subQ Q U').polarBilin r y = 0 := fun r hr y => by
    have : (subQ Q U').polarBilin r = 0 := hr
    simp [this]
  obtain ⟨g, hg⟩ := glue_quad (subQ Q U) (subQ Q U') hW hW' hRa hRb ρ (fun r => hρ r) ψ hψ
  exact qSameOrbit_of_iso hQ U U' g hg

/-- Among three subspaces of the same type, two are in the same orbit. -/
theorem q_orbit_three [Finite K] [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) (U₁ U₂ U₃ : Submodule K V)
    (h12 : qType Q U₁ = qType Q U₂) (h23 : qType Q U₂ = qType Q U₃) :
    QSameOrbit Q U₁ U₂ ∨ QSameOrbit Q U₁ U₃ ∨ QSameOrbit Q U₂ U₃ := by
  classical
  have h12o := h12
  have h23o := h23
  obtain ⟨W₁, hW₁⟩ := Submodule.exists_isCompl (LinearMap.ker (subQ Q U₁).polarBilin)
  obtain ⟨W₂, hW₂⟩ := Submodule.exists_isCompl (LinearMap.ker (subQ Q U₂).polarBilin)
  obtain ⟨W₃, hW₃⟩ := Submodule.exists_isCompl (LinearMap.ker (subQ Q U₃).polarBilin)
  have nd : ∀ (U : Submodule K V) (W : Submodule K U),
      IsCompl (LinearMap.ker (subQ Q U).polarBilin) W →
      ((subQ Q U).comp W.subtype).polarBilin.Nondegenerate := by
    intro U W hW
    have := restrict_compl_nondeg (q_polarBilin_isSymm (subQ Q U)).isRefl hW
    convert this using 1
    ext x y
    simp [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]
  simp only [qType, Prod.mk.injEq] at h12 h23
  obtain ⟨a1, a2, -⟩ := h12
  obtain ⟨b1, b2, -⟩ := h23
  have d₂ : Module.finrank K W₂ = Module.finrank K W₁ := by
    rw [finrank_compl_eq hW₂, finrank_compl_eq hW₁, a1, a2]
  have d₃ : Module.finrank K W₃ = Module.finrank K W₁ := by
    rw [finrank_compl_eq hW₃, finrank_compl_eq hW₁, ← b1, ← b2, a1, a2]
  rcases quad_three (nd U₁ W₁ hW₁) (nd U₂ W₂ hW₂) (nd U₃ W₃ hW₃) d₂ d₃ with ⟨ψ, hψ⟩ | ⟨ψ, hψ⟩ | ⟨ψ, hψ⟩
  · exact Or.inl ((qOrbitSetoid Q).symm (q_pair_orbit hQ U₂ U₁ h12o.symm W₂ W₁ hW₂ hW₁ ψ hψ))
  · exact Or.inr (Or.inl ((qOrbitSetoid Q).symm
      (q_pair_orbit hQ U₃ U₁ (h12o.trans h23o).symm W₃ W₁ hW₃ hW₁ ψ hψ)))
  · exact Or.inr (Or.inr ((qOrbitSetoid Q).symm
      (q_pair_orbit hQ U₃ U₂ h23o.symm W₃ W₂ hW₃ hW₂ ψ hψ)))

private theorem qType_mem [FiniteDimensional K V] (Q : QuadraticForm K V) (U : Submodule K V) :
    qType Q U ∈ (Finset.range (Module.finrank K V + 1)) ×ˢ
      ((Finset.range (Module.finrank K V + 1)) ×ˢ (Finset.univ : Finset Bool)) := by
  have h1 : Module.finrank K U ≤ Module.finrank K V := Submodule.finrank_le U
  have h2 : Module.finrank K (LinearMap.ker (subQ Q U).polarBilin) ≤ Module.finrank K U :=
    Submodule.finrank_le _
  simp only [qType, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]
  omega

/-- The isometry group of a quadratic form with nondegenerate polar form over a finite field has
at most `4 (n+1)²` orbits on the subspaces of an `n`-dimensional space (type = (dimension,
radical dimension, whether `Q` vanishes on the radical), plus the two classes of the
nondegenerate quotient). -/
theorem quad_subspace_reps [Finite K] [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) :
    ∃ T : Finset (Submodule K V), T.card ≤ 4 * (Module.finrank K V + 1) ^ 2 ∧
      ∀ U : Submodule K V, ∃ t ∈ T, QSameOrbit Q t U := by
  classical
  haveI : Finite V := Module.finite_of_finite K
  haveI : Finite (Submodule K V) :=
    Finite.of_injective (fun U : Submodule K V => (U : Set V))
      (fun _ _ h => SetLike.coe_injective h)
  let S := (Finset.range (Module.finrank K V + 1)) ×ˢ
      ((Finset.range (Module.finrank K V + 1)) ×ˢ (Finset.univ : Finset Bool))
  have hT : Nat.card S = 2 * (Module.finrank K V + 1) ^ 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    simp only [S, Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_bool]
    ring
  have hcard := card_quotient_le_two (qOrbitSetoid Q) (T := S)
    (fun U => ⟨qType Q U, qType_mem Q U⟩)
    (fun U₁ U₂ U₃ h12 h23 => q_orbit_three hQ U₁ U₂ U₃ (congrArg Subtype.val h12)
      (congrArg Subtype.val h23))
  rw [hT] at hcard
  haveI := Fintype.ofFinite (Quotient (qOrbitSetoid Q))
  refine ⟨Finset.univ.image (fun c : Quotient (qOrbitSetoid Q) => c.out), ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    omega
  · intro U
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (Quotient.mk (qOrbitSetoid Q) U)),
      Quotient.mk_out (s := qOrbitSetoid Q) U⟩

end QuadOrbits2

end FormsWitt

end RandomGeneration
