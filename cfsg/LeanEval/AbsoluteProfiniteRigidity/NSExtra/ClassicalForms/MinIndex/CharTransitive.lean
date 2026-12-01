module

public import Mathlib
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.MinIndex.OrbitBound

/-!
# Transitivity of shears on nonzero characters of `K^m`

For a finite field `K` of characteristic `p` and `m ≥ 2`, the "shears"
`T_{k,c} : w ↦ w - (∑ j, c j * w j) • e_k` (`c k = 0`) act transitively on the nonzero
characters `(K^m, +) → ℤ/p` by precomposition (`exists_eqvGen_shear`).
This is the group-theoretic core of the Landazuri–Seitz argument in `LieMinIndexOOdd`.
-/

@[expose] public section

namespace RandomGeneration
namespace CharTransitive

open Function

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {m : ℕ}

/-- Multiplication by `c` on `Multiplicative K`. -/
def mulK (c : K) : Multiplicative K →* Multiplicative K :=
  AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft c)

@[simp] theorem mulK_apply (c x : K) : mulK c (Multiplicative.ofAdd x) = Multiplicative.ofAdd (c * x) :=
  rfl

/-- If `d ≠ 1` is a character of `K`, every character of `K` is `d ∘ (c · )`. -/
theorem exists_comp_mulK [Fintype K] [CharP K p]
    (d e : Multiplicative K →* Multiplicative (ZMod p)) (hd : d ≠ 1) :
    ∃ c : K, e = d.comp (mulK c) := by
  classical
  have hcard : Nat.card (Multiplicative K →* Multiplicative (ZMod p)) = Nat.card K := by
    have := card_hom_zmod_vanishing (A := Multiplicative K) p (fun a b => mul_comm a b)
      (fun a => by
        induction a using Multiplicative.rec with
        | ofAdd x =>
          rw [← ofAdd_nsmul, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]; rfl) ⊥
    simpa using this
  let Φ : K → (Multiplicative K →* Multiplicative (ZMod p)) := fun c => d.comp (mulK c)
  have hinj : Injective Φ := by
    intro c c' h
    by_contra hne
    apply hd
    ext x
    have h1 := DFunLike.congr_fun h (Multiplicative.ofAdd ((c - c')⁻¹ * x))
    simp only [Φ, MonoidHom.comp_apply, mulK_apply] at h1
    have h2 : d (Multiplicative.ofAdd (c * ((c - c')⁻¹ * x)) *
        (Multiplicative.ofAdd (c' * ((c - c')⁻¹ * x)))⁻¹) = 1 := by
      rw [map_mul, map_inv, h1]; exact mul_inv_cancel _
    have h3 : (Multiplicative.ofAdd (c * ((c - c')⁻¹ * x)) *
        (Multiplicative.ofAdd (c' * ((c - c')⁻¹ * x)))⁻¹ : Multiplicative K) =
        Multiplicative.ofAdd x := by
      have : c * ((c - c')⁻¹ * x) - c' * ((c - c')⁻¹ * x) = x := by
        have hne' : c - c' ≠ 0 := sub_ne_zero.mpr hne
        field_simp
      rw [← ofAdd_neg, ← ofAdd_add]
      exact congrArg _ (by rw [← sub_eq_add_neg]; exact this)
    rw [h3] at h2
    simpa using h2
  haveI : Finite (Multiplicative K →* Multiplicative (ZMod p)) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact Nat.card_pos.ne')
  have hbij : Bijective Φ := hinj.bijective_of_nat_card_le (by rw [hcard])
  obtain ⟨c, hc⟩ := hbij.2 e
  exact ⟨c, hc.symm⟩

/-- The shear `w ↦ w - (∑ j, c j * w j) • e_k` of `K^m`. -/
def shear (k : Fin m) (c : Fin m → K) : (Fin m → K) →+ (Fin m → K) where
  toFun w := w - (∑ j, c j * w j) • Pi.single k 1
  map_zero' := by simp
  map_add' w w' := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, add_smul]
    abel

/-- The shear as an endomorphism of the multiplicative group of `K^m`. -/
def shearHom (k : Fin m) (c : Fin m → K) :
    Multiplicative (Fin m → K) →* Multiplicative (Fin m → K) :=
  AddMonoidHom.toMultiplicative (shear k c)

/-- Inclusion of the `j`-th coordinate. -/
def singleK (j : Fin m) : Multiplicative K →* Multiplicative (Fin m → K) :=
  AddMonoidHom.toMultiplicative (AddMonoidHom.single (fun _ : Fin m => K) j)

/-- The `j`-th component of a character of `K^m`. -/
def cmp (F : Multiplicative (Fin m → K) →* Multiplicative (ZMod p)) (j : Fin m) :
    Multiplicative K →* Multiplicative (ZMod p) :=
  F.comp (singleK j)

theorem apply_eq_prod (F : Multiplicative (Fin m → K) →* Multiplicative (ZMod p))
    (w : Fin m → K) :
    F (Multiplicative.ofAdd w) = ∏ j, cmp F j (Multiplicative.ofAdd (w j)) := by
  have : (Multiplicative.ofAdd w : Multiplicative (Fin m → K)) =
      ∏ j, singleK j (Multiplicative.ofAdd (w j)) := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_prod]
    ext i
    simp [singleK, Finset.sum_apply, Pi.single_apply]
  rw [this, map_prod]; rfl

/-- Inverse of a character. -/
def dinv (d : Multiplicative K →* Multiplicative (ZMod p)) :
    Multiplicative K →* Multiplicative (ZMod p) := invMonoidHom.comp d

theorem mul_dinv (d : Multiplicative K →* Multiplicative (ZMod p)) : d * dinv d = 1 := by
  refine MonoidHom.ext fun x => ?_
  show d x * (d x)⁻¹ = 1
  exact mul_inv_cancel _

theorem ext_cmp {F F' : Multiplicative (Fin m → K) →* Multiplicative (ZMod p)}
    (h : ∀ j, cmp F j = cmp F' j) : F = F' := by
  refine MonoidHom.ext fun x => ?_
  induction x using Multiplicative.rec with
  | ofAdd w =>
    rw [apply_eq_prod, apply_eq_prod]
    exact Finset.prod_congr rfl fun j _ => by rw [h j]

theorem cmp_one (j : Fin m) : cmp (1 : Multiplicative (Fin m → K) →* Multiplicative (ZMod p)) j = 1 :=
  rfl

theorem exists_cmp_ne_one {F : Multiplicative (Fin m → K) →* Multiplicative (ZMod p)}
    (h : F ≠ 1) : ∃ k, cmp F k ≠ 1 := by
  by_contra hc
  push Not at hc
  exact h (ext_cmp fun j => by rw [hc j, cmp_one])

theorem shearHom_single (k : Fin m) (c : Fin m → K) (hc : c k = 0) (j : Fin m) (x : K) :
    shearHom k c (singleK j (Multiplicative.ofAdd x)) =
      singleK j (Multiplicative.ofAdd x) * singleK k (Multiplicative.ofAdd (-(c j * x))) := by
  apply Multiplicative.toAdd.injective
  ext i
  simp only [shearHom, singleK, shear, AddMonoidHom.toMultiplicative, toAdd_mul]
  simp [Pi.single_apply, Finset.sum_ite_eq]
  by_cases hi : i = k
  · subst hi
    by_cases hj : j = i
    · subst hj; simp [hc]
    · simp [hj, hc, Ne.symm hj]
  · by_cases hj : j = i
    · subst hj; simp [hi]
    · simp [hi, hj]

theorem cmp_shear (F : Multiplicative (Fin m → K) →* Multiplicative (ZMod p)) (k : Fin m)
    (c : Fin m → K) (hc : c k = 0) (j : Fin m) :
    cmp (F.comp (shearHom k c)) j = cmp F j * (cmp F k).comp (mulK (-c j)) := by
  refine MonoidHom.ext fun x => ?_
  induction x using Multiplicative.rec with
  | ofAdd x =>
    simp only [cmp, MonoidHom.comp_apply, MonoidHom.mul_apply, mulK_apply]
    rw [shearHom_single k c hc, map_mul]
    simp [neg_mul]

/-- A one-step relation: precompose with a shear. -/
def Step (F F' : Multiplicative (Fin m → K) →* Multiplicative (ZMod p)) : Prop :=
  ∃ (k : Fin m) (c : Fin m → K), c k = 0 ∧ F' = F.comp (shearHom k c)

/-- `F` is supported on the single coordinate `k`, where it equals `d`. -/
def Sing (k : Fin m) (d : Multiplicative K →* Multiplicative (ZMod p))
    (F : Multiplicative (Fin m → K) →* Multiplicative (ZMod p)) : Prop :=
  cmp F k = d ∧ ∀ j, j ≠ k → cmp F j = 1

theorem Sing.unique {k : Fin m} {d} {F F' : Multiplicative (Fin m → K) →* Multiplicative (ZMod p)}
    (h : Sing k d F) (h' : Sing k d F') : F = F' := by
  refine ext_cmp fun j => ?_
  by_cases hj : j = k
  · subst hj; rw [h.1, h'.1]
  · rw [h.2 j hj, h'.2 j hj]

theorem mulK_zero : (mulK (0 : K) : Multiplicative K →* Multiplicative K) = 1 := by
  refine MonoidHom.ext fun x => ?_; simp [mulK]

theorem comp_mulK_zero (d : Multiplicative K →* Multiplicative (ZMod p)) :
    d.comp (mulK 0) = 1 := by
  rw [mulK_zero]; exact MonoidHom.ext fun x => by simp

/-- Move 1: kill all other components. -/
theorem exists_sing_of_cmp_ne_one [Fintype K] [CharP K p]
    {F : Multiplicative (Fin m → K) →* Multiplicative (ZMod p)} {k : Fin m}
    (hk : cmp F k ≠ 1) :
    ∃ F', Step F F' ∧ Sing k (cmp F k) F' := by
  have : ∀ j, ∃ c' : K, dinv (cmp F j) = (cmp F k).comp (mulK c') :=
    fun j => exists_comp_mulK _ _ hk
  choose c' hc' using this
  refine ⟨F.comp (shearHom k (fun j => if j = k then 0 else -(c' j))), ⟨k, _, by simp, rfl⟩, ?_, ?_⟩
  · rw [cmp_shear _ _ _ (by simp)]
    simp [comp_mulK_zero]
  · intro j hj
    rw [cmp_shear _ _ _ (by simp)]
    simp only [hj, if_false, neg_neg]
    rw [← hc' j]; exact mul_dinv _

theorem cmp_shear_single (F : Multiplicative (Fin m → K) →* Multiplicative (ZMod p)) (k l : Fin m)
    (hlk : l ≠ k) (a : K) (j : Fin m) :
    cmp (F.comp (shearHom k (Pi.single l a))) j =
      if j = l then cmp F l * (cmp F k).comp (mulK (-a)) else cmp F j := by
  rw [cmp_shear _ _ _ (by simp [Pi.single_apply, hlk.symm])]
  by_cases hj : j = l
  · subst hj; simp
  · simp [Pi.single_apply, hj, comp_mulK_zero]

/-- Move 2: shift the support from `k` to `l`, with arbitrary nonzero value. -/
theorem exists_sing_move [Fintype K] [CharP K p] {k l : Fin m} (hlk : l ≠ k)
    {d d' : Multiplicative K →* Multiplicative (ZMod p)} (hd : d ≠ 1) (hd' : d' ≠ 1)
    {F : Multiplicative (Fin m → K) →* Multiplicative (ZMod p)} (hF : Sing k d F) :
    ∃ F', Sing l d' F' ∧ Relation.EqvGen Step F F' := by
  obtain ⟨c1, hc1⟩ := exists_comp_mulK d d' hd
  obtain ⟨c2, hc2⟩ := exists_comp_mulK d' (dinv d) hd'
  set F1 := F.comp (shearHom k (Pi.single l (-c1))) with hF1
  have hS1 : Step F F1 := ⟨k, _, by simp [Pi.single_apply, hlk.symm], rfl⟩
  have h1l : cmp F1 l = d' := by
    rw [hF1, cmp_shear_single _ _ _ hlk]; simp [hF.2 l hlk, hF.1, hc1]
  have h1k : cmp F1 k = d := by
    rw [hF1, cmp_shear_single _ _ _ hlk]; simp [hlk.symm, hF.1]
  have h1o : ∀ j, j ≠ k → j ≠ l → cmp F1 j = 1 := by
    intro j hjk hjl
    rw [hF1, cmp_shear_single _ _ _ hlk]; simp [hjl, hF.2 j hjk]
  set F2 := F1.comp (shearHom l (Pi.single k (-c2))) with hF2
  have hS2 : Step F1 F2 := ⟨l, _, by simp [Pi.single_apply, hlk], rfl⟩
  refine ⟨F2, ⟨?_, ?_⟩, (Relation.EqvGen.rel _ _ hS1).trans _ _ _ (Relation.EqvGen.rel _ _ hS2)⟩
  · rw [hF2, cmp_shear_single _ _ _ hlk.symm, if_neg hlk]; exact h1l
  · intro j hj
    rw [hF2, cmp_shear_single _ _ _ hlk.symm]
    by_cases hjk : j = k
    · rw [if_pos hjk, neg_neg, h1l, ← hc2, h1k, mul_dinv]
    · rw [if_neg hjk]; exact h1o j hjk hj

/-- **Transitivity**: any two nonzero characters of `K^m` (`m ≥ 2`) are connected by shears. -/
theorem exists_eqvGen_shear [Fintype K] [CharP K p] (hm : 2 ≤ m)
    {F F' : Multiplicative (Fin m → K) →* Multiplicative (ZMod p)} (hF : F ≠ 1) (hF' : F' ≠ 1) :
    Relation.EqvGen Step F F' := by
  obtain ⟨k, hk⟩ := exists_cmp_ne_one hF
  obtain ⟨k', hk'⟩ := exists_cmp_ne_one hF'
  obtain ⟨A, hAS, hA⟩ := exists_sing_of_cmp_ne_one hk
  obtain ⟨B, hBS, hB⟩ := exists_sing_of_cmp_ne_one hk'
  have key : Relation.EqvGen Step A B := by
    by_cases hkk : k' = k
    · subst hkk
      by_cases hd : cmp F k' = cmp F' k'
      · rw [hA.unique (hd ▸ hB : Sing k' (cmp F k') B)]
        exact Relation.EqvGen.refl _
      · obtain ⟨l, hl⟩ : ∃ l : Fin m, l ≠ k' := by
          by_contra hcon
          push Not at hcon
          have h0 : (⟨0, by omega⟩ : Fin m) = k' := hcon _
          have h1 : (⟨1, by omega⟩ : Fin m) = k' := hcon _
          have := h0.trans h1.symm
          simp at this
        obtain ⟨C, hC, hCE⟩ := exists_sing_move hl hk hk hA
        obtain ⟨D, hD, hDE⟩ := exists_sing_move hl.symm (d := cmp F k') (d' := cmp F' k')
          hk hk' hC
        exact hCE.trans _ _ _ (hDE.trans _ _ _ (by rw [hD.unique hB]; exact Relation.EqvGen.refl _))
    · obtain ⟨C, hC, hCE⟩ := exists_sing_move hkk hk hk' hA
      exact hCE.trans _ _ _ (by rw [hC.unique hB]; exact Relation.EqvGen.refl _)
  exact (Relation.EqvGen.rel _ _ hAS).trans _ _ _ (key.trans _ _ _ ((Relation.EqvGen.rel _ _ hBS).symm _ _))

section Orbits

variable {G : Type*} [Group G]

/-- The subgroup generated by the `γ k c` (`c k = 0`). -/
def genSub (γ : Fin m → (Fin m → K) → G) : Subgroup G :=
  Subgroup.closure {g | ∃ k c, c k = 0 ∧ g = γ k c}

theorem shearHom_shearHom_neg (k : Fin m) (c : Fin m → K) (hc : c k = 0) (w) :
    shearHom k c (shearHom k (-c) w) = w := by
  apply Multiplicative.toAdd.injective
  ext i
  simp [shearHom, shear, Pi.single_apply, Finset.sum_sub_distrib, sub_mul, mul_sub,
    Finset.sum_ite_eq, hc]
  by_cases hi : i = k <;> simp [hi, mul_add, Finset.sum_add_distrib, mul_ite, hc]

variable {ε : Multiplicative (Fin m → K) →* G} {γ : Fin m → (Fin m → K) → G}

theorem genSub_le_normalizer
    (hγ : ∀ k c, c k = 0 → ∀ w, γ k c * ε w * (γ k c)⁻¹ = ε (shearHom k c w)) :
    genSub γ ≤ Subgroup.normalizer (ε.range : Set G) := by
  rw [genSub, Subgroup.closure_le]
  rintro _ ⟨k, c, hc, rfl⟩
  rw [SetLike.mem_coe, Subgroup.mem_normalizer_iff]
  intro h
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨shearHom k c w, (hγ k c hc w).symm⟩
  · rintro ⟨w, hw⟩
    refine ⟨shearHom k (-c) w, ?_⟩
    have h1 := hγ k c hc (shearHom k (-c) w)
    rw [shearHom_shearHom_neg k c hc w, hw] at h1
    exact mul_left_cancel (mul_right_cancel h1)

theorem pow_eq_one_of_charP [CharP K p] (w : Multiplicative (Fin m → K)) : w ^ p = 1 := by
  induction w using Multiplicative.rec with
  | ofAdd x =>
    rw [← ofAdd_nsmul]
    have : p • x = 0 := by
      ext i; simp [nsmul_eq_mul, CharP.cast_eq_zero]
    rw [this]; rfl

/-- **Orbit count**: if `Z = ε(K^m)` is normalised by elements `γ k c` acting by shears, then
every nonzero character of `Z` has at least `|K|^m - 1` conjugates under `genSub γ`. -/
theorem card_le_ncard [Fintype K] [CharP K p] (hm : 2 ≤ m) (hinj : Injective ε)
    (hγ : ∀ k c, c k = 0 → ∀ w, γ k c * ε w * (γ k c)⁻¹ = ε (shearHom k c w))
    (χ : ε.range →* Multiplicative (ZMod p)) (hχ : χ ≠ 1) :
    Fintype.card K ^ m - 1 ≤ Set.ncard {ψ : ε.range →* Multiplicative (ZMod p) |
      ∃ g ∈ genSub γ, ∀ (z : ε.range) (h : g * (z : G) * g⁻¹ ∈ ε.range), ψ z = χ ⟨_, h⟩} := by
  classical
  have hN := genSub_le_normalizer hγ
  have hNorm : ∀ g ∈ genSub γ, ∀ z : G, z ∈ ε.range → g * z * g⁻¹ ∈ ε.range :=
    fun g hg z hz => (Subgroup.mem_normalizer_iff.mp (hN hg) z).mp hz
  let e : Multiplicative (Fin m → K) ≃* ε.range := MonoidHom.ofInjective hinj
  have he : ∀ w, ((e w : ε.range) : G) = ε w := fun w => rfl
  let cE : (ε.range →* Multiplicative (ZMod p)) ≃
      (Multiplicative (Fin m → K) →* Multiplicative (ZMod p)) :=
    { toFun := fun χ => χ.comp e.toMonoidHom
      invFun := fun F => F.comp e.symm.toMonoidHom
      left_inv := fun χ => MonoidHom.ext fun z => by simp
      right_inv := fun F => MonoidHom.ext fun z => by simp }
  let Rel : (ε.range →* Multiplicative (ZMod p)) → (ε.range →* Multiplicative (ZMod p)) → Prop :=
    fun χ ψ => ∃ g ∈ genSub γ, ∀ (z : ε.range) (h : g * (z : G) * g⁻¹ ∈ ε.range),
      ψ z = χ ⟨_, h⟩
  have hEq : Equivalence Rel := by
    refine ⟨fun χ => ⟨1, Subgroup.one_mem _, fun z h => ?_⟩, ?_, ?_⟩
    · exact congrArg χ (Subtype.ext (by simp))
    · rintro χ ψ ⟨g, hg, hr⟩
      refine ⟨g⁻¹, inv_mem hg, fun z h => ?_⟩
      have hh := hNorm g hg _ h
      rw [hr ⟨_, h⟩ hh]
      exact congrArg χ (Subtype.ext (by simp only [inv_inv]; group))
    · rintro χ ψ ρ ⟨g, hg, hr⟩ ⟨g', hg', hr'⟩
      refine ⟨g * g', mul_mem hg hg', fun z h => ?_⟩
      have h1 : g' * (z : G) * g'⁻¹ ∈ ε.range := hNorm g' hg' _ z.2
      have h2 : g * (g' * (z : G) * g'⁻¹) * g⁻¹ ∈ ε.range := hNorm g hg _ h1
      rw [hr' z h1, hr ⟨_, h1⟩ h2]
      exact congrArg χ (Subtype.ext (by simp [mul_assoc]))
  have hStep : ∀ (χ ψ : ε.range →* Multiplicative (ZMod p)),
      Step (cE χ) (cE ψ) → Rel χ ψ := by
    rintro χ ψ ⟨k, c, hc, hψ⟩
    refine ⟨γ k c, Subgroup.subset_closure ⟨k, c, hc, rfl⟩, fun z h => ?_⟩
    obtain ⟨w, rfl⟩ := e.surjective z
    have h1 := DFunLike.congr_fun hψ w
    simp only [cE, Equiv.coe_fn_mk, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at h1
    rw [h1]
    exact congrArg χ (Subtype.ext (by simp only [he, Subtype.coe_mk]; exact (hγ k c hc w).symm))
  let Rel' : (Multiplicative (Fin m → K) →* Multiplicative (ZMod p)) →
      (Multiplicative (Fin m → K) →* Multiplicative (ZMod p)) → Prop :=
    fun F F' => Rel (cE.symm F) (cE.symm F')
  have hEq' : Equivalence Rel' :=
    ⟨fun F => hEq.refl _, fun h => hEq.symm h, fun h h' => hEq.trans h h'⟩
  have hStep' : ∀ F F', Step F F' → Rel' F F' := by
    intro F F' h
    apply hStep
    simpa using h
  have hne : ∀ ψ : ε.range →* Multiplicative (ZMod p), ψ ≠ 1 → cE ψ ≠ 1 := by
    intro ψ hψ h1
    apply hψ
    have : ψ = cE.symm (cE ψ) := (cE.symm_apply_apply ψ).symm
    rw [this, h1]
    exact MonoidHom.ext fun z => rfl
  have hrel : ∀ ψ : ε.range →* Multiplicative (ZMod p), ψ ≠ 1 → Rel χ ψ := by
    intro ψ hψ
    have h1 := exists_eqvGen_shear hm (hne χ hχ) (hne ψ hψ)
    have h2 : Relation.EqvGen Rel' (cE χ) (cE ψ) := h1.mono hStep'
    have h3 := (hEq'.eqvGen_iff).mp h2
    simpa [Rel'] using h3
  -- counting
  haveI : Finite (Multiplicative (Fin m → K)) := inferInstanceAs (Finite (Fin m → K))
  haveI : Finite ε.range := Finite.of_equiv _ e.toEquiv
  haveI : Finite (ε.range →* Multiplicative (ZMod p)) :=
    Finite.of_injective (fun f => (f : ε.range → Multiplicative (ZMod p))) DFunLike.coe_injective
  have hcZ : Nat.card (ε.range →* Multiplicative (ZMod p)) = Nat.card ε.range := by
    have := card_hom_zmod_vanishing (A := ε.range) p
      (fun a b => by
        obtain ⟨a, rfl⟩ := e.surjective a
        obtain ⟨b, rfl⟩ := e.surjective b
        rw [← map_mul, ← map_mul, mul_comm])
      (fun a => by
        obtain ⟨a, rfl⟩ := e.surjective a
        rw [← map_pow, pow_eq_one_of_charP, map_one]) ⊥
    simpa using this
  have hcK : Nat.card ε.range = Fintype.card K ^ m := by
    rw [← Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]
    simp
  have hset : {ψ : ε.range →* Multiplicative (ZMod p) | ψ ≠ 1} =
      Set.univ \ {1} := by ext ψ; simp
  have hsub : {ψ : ε.range →* Multiplicative (ZMod p) | ψ ≠ 1} ⊆
      {ψ : ε.range →* Multiplicative (ZMod p) |
        ∃ g ∈ genSub γ, ∀ (z : ε.range) (h : g * (z : G) * g⁻¹ ∈ ε.range), ψ z = χ ⟨_, h⟩} :=
    fun ψ hψ => hrel ψ hψ
  calc Fintype.card K ^ m - 1 = Set.ncard {ψ : ε.range →* Multiplicative (ZMod p) | ψ ≠ 1} := by
        rw [hset, Set.ncard_diff_singleton_of_mem (Set.mem_univ _), Set.ncard_univ, hcZ, hcK]
    _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)

end Orbits

end CharTransitive
end RandomGeneration
