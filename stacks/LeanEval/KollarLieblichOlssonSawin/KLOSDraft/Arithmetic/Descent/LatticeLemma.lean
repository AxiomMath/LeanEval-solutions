module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.Data.Rat.Star
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.RegularLocalRing.Defs

set_option maxSynthPendingDepth 3

/-!
# Lattice lemma: a torsion-free group with a nondegenerate form of bounded denominators and
finite `M/ℓM` is finitely generated.
-/

@[expose] public noncomputable section

namespace KLOS.Descent

open Finset

variable {M : Type*} [AddCommGroup M]

/-- `ℓ M`, the image of multiplication by `ℓ`. -/
abbrev mulRange (M : Type*) [AddCommGroup M] (ℓ : ℕ) : Submodule ℤ M :=
  LinearMap.range ((ℓ : ℤ) • (LinearMap.id : M →ₗ[ℤ] M))

/-- A family `e` is good if its Gram matrix (w.r.t. `b`) is nondegenerate over `ℚ`. -/
def Good (b : M →+ M →+ ℚ) {n : ℕ} (e : Fin n → M) : Prop :=
  ∀ c : Fin n → ℚ, (∀ j, ∑ i, c i * b (e i) (e j) = 0) → c = 0

/-- saturation of a submodule: elements some nonzero multiple of which lies in `P`. -/
def sat (P : Submodule ℤ M) : Submodule ℤ M where
  carrier := {x | ∃ m : ℤ, m ≠ 0 ∧ m • x ∈ P}
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  add_mem' := by
    rintro x y ⟨m, hm, hx⟩ ⟨k, hk, hy⟩
    refine ⟨m * k, mul_ne_zero hm hk, ?_⟩
    have : (m * k) • (x + y) = k • (m • x) + m • (k • y) := by
      simp only [smul_add, mul_smul]
      rw [smul_comm m k x]
    rw [this]
    exact P.add_mem (P.smul_mem _ hx) (P.smul_mem _ hy)
  smul_mem' := by
    rintro r x ⟨m, hm, hx⟩
    refine ⟨m, hm, ?_⟩
    simp only [smul_comm m r x]
    exact P.smul_mem _ hx

lemma mem_sat {P : Submodule ℤ M} {x : M} : x ∈ sat P ↔ ∃ m : ℤ, m ≠ 0 ∧ m • x ∈ P := Iff.rfl

lemma mem_sat_of_smul_mem {P : Submodule ℤ M} {y : M} {l : ℤ} (hl : l ≠ 0)
    (h : l • y ∈ sat P) : y ∈ sat P := by
  obtain ⟨m, hm, h⟩ := h
  exact ⟨m * l, mul_ne_zero hm hl, by rwa [mul_smul]⟩

lemma exists_clear {n : ℕ} (c : Fin n → ℚ) :
    ∃ m : ℤ, m ≠ 0 ∧ ∀ i, ∃ a : ℤ, (m : ℚ) * c i = a := by
  refine ⟨((∏ i, (c i).den : ℕ) : ℤ), ?_, fun i => ?_⟩
  · exact_mod_cast (Finset.prod_pos (fun i _ => (c i).den_pos)).ne'
  · obtain ⟨k, hk⟩ : (c i).den ∣ ∏ i, (c i).den := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    refine ⟨k * (c i).num, ?_⟩
    rw [hk]
    have := Rat.mul_den_eq_num (c i)
    push_cast
    rw [← this]; ring

variable (b : M →+ M →+ ℚ)

lemma proj_exists (hsymm : ∀ x y, b x y = b y x) {n : ℕ} {e : Fin n → M} (hg : Good b e)
    (y : M) :
    ∃ m : ℤ, m ≠ 0 ∧ ∃ a : Fin n → ℤ, ∀ j, b (m • y - ∑ i, a i • e i) (e j) = 0 := by
  let G : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j => b (e i) (e j)
  have hinj : Function.Injective G.vecMul := by
    intro c₁ c₂ h
    have h0 : Matrix.vecMul (c₁ - c₂) G = 0 := by rw [Matrix.sub_vecMul]; exact sub_eq_zero.2 h
    have := hg (c₁ - c₂) (fun j => by
      have := congrFun h0 j
      simpa [Matrix.vecMul, dotProduct, G] using this)
    exact sub_eq_zero.1 this
  have hsurj : Function.Surjective G.vecMul := by
    rw [Matrix.vecMul_surjective_iff_isUnit, ← Matrix.vecMul_injective_iff_isUnit]
    exact hinj
  obtain ⟨c, hc⟩ := hsurj (fun j => b y (e j))
  obtain ⟨m, hm, hcl⟩ := exists_clear c
  choose a ha using hcl
  refine ⟨m, hm, a, fun j => ?_⟩
  have hcj := congrFun hc j
  simp only [Matrix.vecMul, dotProduct, G, Matrix.of_apply] at hcj
  simp only [map_sub, AddMonoidHom.sub_apply, map_sum, AddMonoidHom.finset_sum_apply, map_zsmul,
    AddMonoidHom.smul_apply, smul_eq_mul, zsmul_eq_mul]
  rw [sub_eq_zero, ← hcj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ha i]; ring

lemma eq_zero_of_isotropic (hsymm : ∀ x y, b x y = b y x)
    (hnd : ∀ x, (∀ y, b x y = 0) → x = 0) {n : ℕ} {e : Fin n → M} (hg : Good b e)
    (hU : ∀ v, (∀ j, b v (e j) = 0) → b v v = 0) (z : M) (hz : ∀ j, b z (e j) = 0) :
    z = 0 := by
  apply hnd
  intro y
  obtain ⟨m, hm, a, hw⟩ := proj_exists b hsymm hg y
  set w := m • y - ∑ i, a i • e i with hwdef
  have hzw : b z w = 0 := by
    have h1 := hU (z + w) (fun j => by rw [map_add, AddMonoidHom.add_apply, hz, hw, add_zero])
    have h2 := hU z hz
    have h3 := hU w hw
    simp only [map_add, AddMonoidHom.add_apply] at h1
    rw [h2, h3, hsymm w z] at h1
    have : 2 * b z w = 0 := by linarith
    linarith
  have : (m : ℚ) * b z y = 0 := by
    have := hzw
    simp only [hwdef, map_sub, map_sum, map_zsmul, AddMonoidHom.sub_apply,
      AddMonoidHom.finset_sum_apply, AddMonoidHom.smul_apply, hz, smul_eq_mul, zsmul_eq_mul] at this
    simpa using this
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (by exact_mod_cast h) hm
  · exact h

lemma good_snoc (hsymm : ∀ x y, b x y = b y x) {n : ℕ} {e : Fin n → M} (hg : Good b e) (v : M)
    (hv : ∀ j, b v (e j) = 0) (hvv : b v v ≠ 0) : Good b (Fin.snoc e v : Fin (n + 1) → M) := by
  intro c hc
  have hlast := hc (Fin.last n)
  simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last] at hlast
  have hcl : c (Fin.last n) = 0 := by
    have : ∑ i : Fin n, c (Fin.castSucc i) * b (e i) v = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hsymm, hv, mul_zero]
    rw [this, zero_add] at hlast
    exact (mul_eq_zero.1 hlast).resolve_right hvv
  have hrest : (fun i : Fin n => c (Fin.castSucc i)) = 0 := by
    apply hg
    intro j
    have := hc (Fin.castSucc j)
    simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, hcl, zero_mul,
      add_zero] at this
    exact this
  funext i
  induction i using Fin.lastCases with
  | last => exact hcl
  | cast i => exact congrFun hrest i

lemma good_li {n : ℕ} {e : Fin n → M} (hg : Good b e) : LinearIndependent ℤ e := by
  rw [Fintype.linearIndependent_iff]
  intro g hg0 i
  have := hg (fun i => (g i : ℚ)) (fun j => by
    have := congrArg (fun x => b x (e j)) hg0
    simp only [map_sum, map_zsmul, AddMonoidHom.finset_sum_apply, AddMonoidHom.smul_apply,
      smul_eq_mul, zsmul_eq_mul, map_zero, AddMonoidHom.zero_apply] at this
    exact this)
  have := congrFun this i
  simpa using this


lemma exists_phi_lattice [NoZeroSMulDivisors ℤ M] (N : ℕ) (hN : 0 < N)
    (hint : ∀ x y, ∃ z : ℤ, (N : ℚ) * b x y = z) {n : ℕ} {e : Fin n → M} (hg : Good b e) :
    ∃ φ : M →ₗ[ℤ] (Fin n → ℤ), Function.Injective (φ.comp (sat (Submodule.span ℤ (Set.range e))).subtype) := by
  choose z hz using fun x j => hint x (e j)
  have hadd : ∀ x y j, z (x + y) j = z x j + z y j := by
    intro x y j
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_add, ← hz, ← hz, ← hz, map_add, AddMonoidHom.add_apply, mul_add]
  have hsm : ∀ (r : ℤ) x j, z (r • x) j = r * z x j := by
    intro r x j
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_mul, ← hz, ← hz, map_zsmul, AddMonoidHom.smul_apply, zsmul_eq_mul]; ring
  refine ⟨⟨⟨fun x j => z x j, fun x y => funext (hadd x y)⟩,
    fun r x => funext (hsm r x)⟩, ?_⟩
  rw [injective_iff_map_eq_zero]
  rintro ⟨x, m, hm, hx⟩ h0
  have h0' : ∀ j, z x j = 0 := fun j => congrFun h0 j
  have hbx : ∀ j, b x (e j) = 0 := by
    intro j
    have := hz x j
    rw [h0' j] at this
    simp only [Int.cast_zero] at this
    exact (mul_eq_zero.1 this).resolve_left (by exact_mod_cast hN.ne')
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hx
  have : a = 0 := by
    have hq := hg (fun i => (a i : ℚ)) (fun j => by
      have := congrArg (fun w => b w (e j)) ha
      simp only [map_sum, map_zsmul, AddMonoidHom.finset_sum_apply, AddMonoidHom.smul_apply,
        smul_eq_mul, zsmul_eq_mul, hbx, mul_zero] at this
      exact this)
    funext i
    have := congrFun hq i
    simpa using this
  subst this
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] at ha
  have : x = 0 := (smul_eq_zero.1 ha.symm).resolve_left hm
  exact Subtype.ext this


lemma card_bound [NoZeroSMulDivisors ℤ M] (N : ℕ) (hN : 0 < N)
    (hint : ∀ x y, ∃ z : ℤ, (N : ℚ) * b x y = z) {n : ℕ} {e : Fin n → M} (hg : Good b e)
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hfin : Finite (M ⧸ mulRange M ℓ)) :
    n < Nat.card (M ⧸ mulRange M ℓ) := by
  obtain ⟨φ, hφ⟩ := exists_phi_lattice b N hN hint hg
  set T := sat (Submodule.span ℤ (Set.range e)) with hT
  haveI : Module.Finite ℤ T := Module.Finite.of_injective _ hφ
  haveI : Module.Free ℤ T := inferInstance
  let B := Module.finBasis ℤ T
  set r := Module.finrank ℤ T with hr
  have hmem : ∀ i, e i ∈ T := fun i =>
    ⟨1, one_ne_zero, by simpa using Submodule.subset_span (Set.mem_range_self (f := e) i)⟩
  have hnr : n ≤ r := by
    have hli : LinearIndependent ℤ (fun i => (⟨e i, hmem i⟩ : T)) :=
      LinearIndependent.of_comp T.subtype (good_li b hg)
    simpa using hli.fintype_card_le_finrank
  let g : (Fin r → Fin ℓ) → M ⧸ mulRange M ℓ := fun f =>
    Submodule.Quotient.mk (∑ i, (((f i : ℕ) : ℤ)) • (B i : M))
  have hgi : Function.Injective g := by
    intro f₁ f₂ h
    have h' := (Submodule.Quotient.eq _).1 h
    obtain ⟨y, hy⟩ := h'
    simp only [LinearMap.smul_apply, LinearMap.id_apply] at hy
    set X : T := ∑ i, (((f₁ i : ℕ) : ℤ) - ((f₂ i : ℕ) : ℤ)) • B i with hX
    have hXc : (X : M) = (∑ i, (((f₁ i : ℕ) : ℤ)) • (B i : M)) - ∑ i, (((f₂ i : ℕ) : ℤ)) • (B i : M) := by
      rw [hX, ← Finset.sum_sub_distrib]
      simp [sub_smul]
    have hyT : y ∈ T := by
      refine mem_sat_of_smul_mem (l := (ℓ : ℤ)) (by exact_mod_cast hℓ.ne_zero) ?_
      rw [hy, ← hXc]; exact X.2
    have hyX : (ℓ : ℤ) • (⟨y, hyT⟩ : T) = X := by
      apply Subtype.ext
      simp [hXc, hy]
    have hrep := congrArg (fun w => B.repr w) hyX
    funext i
    have hi := congrArg (fun w => w i) hrep
    simp only [map_smul, Finsupp.smul_apply, hX, Module.Basis.repr_sum_self, smul_eq_mul] at hi
    have hd : (ℓ : ℤ) ∣ ((f₁ i : ℕ) : ℤ) - ((f₂ i : ℕ) : ℤ) := ⟨_, hi.symm⟩
    have h1 := (f₁ i).2
    have h2 := (f₂ i).2
    have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
    exact Fin.ext (by omega)
  have hcard := Nat.card_le_card_of_injective g hgi
  simp only [Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
  calc n ≤ r := hnr
    _ < ℓ ^ r := Nat.lt_pow_self hℓ.one_lt
    _ ≤ _ := by simpa using hcard


/-- NB: in the statement, `ℓ M` is written `mulRange M ℓ` (image of multiplication by `ℓ`);
the literal `ℓ • (⊤ : Submodule ℤ M)` elaborates to the iterated *sup* `⊤ ⊔ … ⊔ ⊤ = ⊤`
(pointwise `nsmul` of `Submodule`), which would make the hypothesis vacuous. -/
theorem fg_of_bounded_denominator_form {M : Type*} [AddCommGroup M] [NoZeroSMulDivisors ℤ M]
    (b : M →+ M →+ ℚ) (hsymm : ∀ x y, b x y = b y x) (N : ℕ) (hN : 0 < N)
    (hint : ∀ x y, ∃ z : ℤ, (N : ℚ) * b x y = z)
    (hnd : ∀ x, (∀ y, b x y = 0) → x = 0)
    (ℓ : ℕ) (hℓ : ℓ.Prime)
    (hfin : Finite (M ⧸ mulRange M ℓ)) :
    AddGroup.FG M := by
  classical
  set c := Nat.card (M ⧸ mulRange M ℓ)
  let S : Set ℕ := {n | ∃ e : Fin n → M, Good b e}
  have h0 : 0 ∈ S := ⟨Fin.elim0, fun c _ => funext fun i => i.elim0⟩
  have hbdd : BddAbove S := ⟨c, fun n ⟨e, he⟩ => (card_bound b N hN hint he ℓ hℓ hfin).le⟩
  obtain ⟨e, he⟩ : sSup S ∈ S := Nat.sSup_mem ⟨0, h0⟩ hbdd
  have hiso : ∀ v, (∀ j, b v (e j) = 0) → b v v = 0 := by
    intro v hv
    by_contra hvv
    have : sSup S + 1 ∈ S := ⟨_, good_snoc b hsymm he v hv hvv⟩
    exact absurd (le_csSup hbdd this) (by omega)
  have hU := eq_zero_of_isotropic b hsymm hnd he hiso
  obtain ⟨φ, hφ⟩ := exists_phi_lattice b N hN hint he
  have hall : ∀ y : M, y ∈ sat (Submodule.span ℤ (Set.range e)) := by
    intro y
    obtain ⟨m, hm, a, hw⟩ := proj_exists b hsymm he y
    have := hU _ hw
    refine ⟨m, hm, ?_⟩
    rw [sub_eq_zero] at this
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hinj : Function.Injective φ := by
    intro x y hxy
    have := @hφ ⟨x, hall x⟩ ⟨y, hall y⟩ hxy
    exact congrArg Subtype.val this
  haveI : Module.Finite ℤ M := Module.Finite.of_injective φ hinj
  exact Module.Finite.iff_addGroup_fg.1 inferInstance

end KLOS.Descent

