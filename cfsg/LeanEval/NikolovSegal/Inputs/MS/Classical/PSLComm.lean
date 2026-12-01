module

public import LeanEval.NikolovSegal.Inputs.MS.Classical.CommClasses
public import CFSG.LocalAnalysis.ComponentInitial.LinearHigherAutomorphismGeneration
public import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Commutant scheme for `PSL_n(K)`: matrix-algebra layer

`BLUEPRINT-MSClassical.md`.  For `H ≤ SL_n(K)` let `commutant H` be its commutant subalgebra of
`M_n(K)`, and for a subalgebra `C` let `normC C ≤ SL_n(K)` be its normaliser (conjugation
stabiliser).  Sorried sub-lemmas (each with its own task):
* `normC_ne_top`: only `K·1` and `M_n(K)` are normalised by `SL_n(K)`;
* `NaturalAut` for `slConjugation`, `slFieldAut`, `slGraphAut`;
* `commutant_classes`: semisimple commutants fall into `≤ 6^n` `GL_n`-conjugacy classes.
-/

@[expose] public section

namespace NikolovSegal.MS.PSL.Comm

open Matrix CFSG.ComponentClassification

variable {n : ℕ} {K : Type} [Field K]

/-- Conjugation `x ↦ A⁻¹ x A` as an algebra endomorphism of `M_n(K)`. -/
def conjHom (A : GL (Fin n) K) : Matrix (Fin n) (Fin n) K →ₐ[K] Matrix (Fin n) (Fin n) K where
  toFun x := ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * x * (A : Matrix (Fin n) (Fin n) K)
  map_one' := by simp
  map_mul' x y := by
    have h : (A : Matrix (Fin n) (Fin n) K) * ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
        = 1 := by
      rw [← Units.val_mul]; simp
    calc _ = ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * x * 1 * y
        * (A : Matrix (Fin n) (Fin n) K) := by
            rw [Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [← h]; simp only [Matrix.mul_assoc]
  map_zero' := by simp
  map_add' x y := by simp [Matrix.mul_add, Matrix.add_mul]
  commutes' r := by
    simp [Algebra.algebraMap_eq_smul_one]

/-- The conjugate subalgebra `A C A⁻¹`. -/
def conjSubalg (A : GL (Fin n) K) (C : Subalgebra K (Matrix (Fin n) (Fin n) K)) :
    Subalgebra K (Matrix (Fin n) (Fin n) K) :=
  C.comap (conjHom A)

theorem mem_conjSubalg {A : GL (Fin n) K} {C : Subalgebra K (Matrix (Fin n) (Fin n) K)}
    {x : Matrix (Fin n) (Fin n) K} :
    x ∈ conjSubalg A C ↔ ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * x *
      (A : Matrix (Fin n) (Fin n) K) ∈ C := Iff.rfl

theorem conjSubalg_one (C : Subalgebra K (Matrix (Fin n) (Fin n) K)) :
    conjSubalg (1 : GL (Fin n) K) C = C := by
  ext x; simp [mem_conjSubalg]

theorem conjSubalg_mul (A B : GL (Fin n) K) (C : Subalgebra K (Matrix (Fin n) (Fin n) K)) :
    conjSubalg (A * B) C = conjSubalg A (conjSubalg B C) := by
  ext x; simp [mem_conjSubalg, Matrix.mul_assoc]

/-- The commutant of `H ≤ SL_n(K)` in `M_n(K)`. -/
def commutant (H : Subgroup (SpecialLinearGroup (Fin n) K)) :
    Subalgebra K (Matrix (Fin n) (Fin n) K) :=
  Subalgebra.centralizer K
    ((fun g : SpecialLinearGroup (Fin n) K => (g : Matrix (Fin n) (Fin n) K)) ''
      (H : Set (SpecialLinearGroup (Fin n) K)))

/-- The normaliser in `SL_n(K)` of a subalgebra of `M_n(K)`. -/
def normC (C : Subalgebra K (Matrix (Fin n) (Fin n) K)) :
    Subgroup (SpecialLinearGroup (Fin n) K) where
  carrier := {g | conjSubalg (SpecialLinearGroup.toGL g) C = C}
  one_mem' := by simpa using conjSubalg_one C
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, map_mul, conjSubalg_mul] at *
    rw [hb, ha]
  inv_mem' {a} ha := by
    simp only [Set.mem_setOf_eq, map_inv] at *
    conv_lhs => rw [← ha]
    rw [← conjSubalg_mul]; simp [conjSubalg_one]

/-- The transvection-derived operator `X ↦ X E_ab - E_ab X - X_ba E_ab`, equal to
`(1 - E_ab) X (1 + E_ab) - X`. -/
def Dop (a b : Fin n) (X : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  X * Matrix.single a b 1 - Matrix.single a b 1 * X - X b a • Matrix.single a b 1

theorem Dop_apply (a b : Fin n) (X : Matrix (Fin n) (Fin n) K) (c d : Fin n) :
    Dop a b X c d = (if d = b then X c a else 0) - (if c = a then X b d else 0)
      - (if c = a ∧ d = b then X b a else 0) := by
  by_cases h1 : d = b <;> by_cases h2 : c = a
  · subst h1; subst h2; simp [Dop]
  · subst h1; simp [Dop, h2, Matrix.single_apply_of_ne, Ne.symm h2]
  · subst h2; simp [Dop, h1, Matrix.single_apply_of_ne, Ne.symm h1]
  · simp [Dop, h1, h2, Matrix.single_apply_of_ne, Ne.symm h1, Ne.symm h2]

theorem Dop_mem {C : Subalgebra K (Matrix (Fin n) (Fin n) K)} (hC : normC C = ⊤)
    {X : Matrix (Fin n) (Fin n) K} (hX : X ∈ C) {i j : Fin n} (hij : i ≠ j) :
    Dop i j X ∈ C := by
  set g : SpecialLinearGroup (Fin n) K :=
    ⟨Matrix.transvection i j (1 : K), Matrix.det_transvection_of_ne i j hij 1⟩ with hg
  have hmem : g ∈ normC C := by rw [hC]; trivial
  have h1 : conjSubalg (SpecialLinearGroup.toGL g) C = C := hmem
  have hinv : (((SpecialLinearGroup.toGL g)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
      = Matrix.transvection i j (-1 : K) := by
    have : (SpecialLinearGroup.toGL g : Matrix (Fin n) (Fin n) K) *
        Matrix.transvection i j (-1 : K) = 1 := by
      change Matrix.transvection i j (1 : K) * _ = 1
      rw [Matrix.transvection_mul_transvection_same i j hij]; simp [Matrix.transvection_zero]
    exact Units.inv_eq_of_mul_eq_one_right this
  have hmem2 : X ∈ conjSubalg (SpecialLinearGroup.toGL g) C := by rw [h1]; exact hX
  rw [mem_conjSubalg, hinv] at hmem2
  have heq : Dop i j X = Matrix.transvection i j (-1 : K) * X *
      (SpecialLinearGroup.toGL g : Matrix (Fin n) (Fin n) K) - X := by
    change _ = Matrix.transvection i j (-1 : K) * X * Matrix.transvection i j (1 : K) - X
    have e1 : (Matrix.single i j (-1 : K) : Matrix (Fin n) (Fin n) K) = -Matrix.single i j 1 := by
      simp [Matrix.single_neg]
    have e2 : (Matrix.single i j (1 : K) : Matrix (Fin n) (Fin n) K) * X *
        Matrix.single i j 1 = X j i • Matrix.single i j 1 := by
      rw [Matrix.single_mul_mul_single]; simp [Matrix.smul_single]
    simp only [Dop, Matrix.transvection, e1, add_mul, mul_add, Matrix.neg_mul, Matrix.mul_neg,
      one_mul, mul_one, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Matrix.single i j (1 : K)), e2]
    abel
  rw [heq]
  exact C.sub_mem hmem2 hX

theorem Dop_triple (X : Matrix (Fin n) (Fin n) K) {i j k : Fin n} (hij : i ≠ j) (hki : k ≠ i)
    (hkj : k ≠ j) :
    Dop i k (Dop k j (Dop i j X)) = X j i • Matrix.single i j 1 := by
  ext c d
  simp only [Dop_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  by_cases h1 : c = i <;> by_cases h2 : d = j <;> by_cases h3 : c = k <;> by_cases h4 : d = k <;>
    simp_all [eq_comm]

theorem exists_third (hn : 3 ≤ n) (i j : Fin n) : ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
  by_cases h0 : (⟨0, by omega⟩ : Fin n) ≠ i ∧ (⟨0, by omega⟩ : Fin n) ≠ j
  · exact ⟨_, h0⟩
  by_cases h1 : (⟨1, by omega⟩ : Fin n) ≠ i ∧ (⟨1, by omega⟩ : Fin n) ≠ j
  · exact ⟨_, h1⟩
  refine ⟨⟨2, by omega⟩, ?_, ?_⟩ <;>
  · intro h
    simp only [not_and_or, not_not] at h0 h1
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
      simp only [Fin.ext_iff] at * <;> omega

theorem single_mem_of_ne {C : Subalgebra K (Matrix (Fin n) (Fin n) K)} (hC : normC C = ⊤)
    (hn : 3 ≤ n) {i j : Fin n} (hij : i ≠ j) (h : Matrix.single i j (1 : K) ∈ C)
    (k l : Fin n) (hkl : k ≠ l) : Matrix.single k l (1 : K) ∈ C := by
  -- row move: `E_ij → E_ib`
  have row : ∀ {i j : Fin n}, i ≠ j → Matrix.single i j (1 : K) ∈ C →
      ∀ b, b ≠ i → Matrix.single i b (1 : K) ∈ C := by
    intro i j hij h b hb
    by_cases hbj : b = j
    · subst hbj; exact h
    · have := Dop_mem hC h (i := j) (j := b) (Ne.symm hbj)
      have e : Dop j b (Matrix.single i j (1 : K)) = Matrix.single i b 1 := by
        ext c d
        simp only [Dop_apply, Matrix.single_apply]
        by_cases h1 : c = i <;> by_cases h2 : d = b <;> simp_all [eq_comm]
      rwa [e] at this
  have col : ∀ {i j : Fin n}, i ≠ j → Matrix.single i j (1 : K) ∈ C →
      ∀ a, a ≠ j → Matrix.single a j (1 : K) ∈ C := by
    intro i j hij h a ha
    by_cases hai : a = i
    · subst hai; exact h
    · have := Dop_mem hC h (i := a) (j := i) hai
      have e : Dop a i (Matrix.single i j (1 : K)) = -Matrix.single a j 1 := by
        ext c d
        simp only [Dop_apply, Matrix.single_apply, Matrix.neg_apply]
        by_cases h1 : c = a <;> by_cases h2 : d = j <;> simp_all [eq_comm]
      rw [e] at this
      simpa using C.neg_mem this
  by_cases hli : l = i
  · subst hli
    obtain ⟨m, hm1, hm2⟩ := exists_third hn l k
    have h1 := row hij h m hm1
    have h2 := col (Ne.symm hm1) h1 k (Ne.symm hm2)
    exact row (i := k) (j := m) (Ne.symm hm2) h2 l (Ne.symm hkl)
  · have h1 := row hij h l hli
    exact col (Ne.symm hli) h1 k hkl

/-- **Sub-lemma A.**  A subalgebra of `M_n(K)`, `n ≥ 3`, normalised by `SL_n(K)` and different from
`K·1` and `M_n(K)` does not exist. -/
theorem normC_ne_top (hn : 3 ≤ n) [Finite K] {C : Subalgebra K (Matrix (Fin n) (Fin n) K)}
    (h1 : C ≠ ⊥) (h2 : C ≠ ⊤) : normC C ≠ ⊤ := by
  intro hC
  obtain ⟨X, hXC, hXb⟩ : ∃ X ∈ C, X ∉ (⊥ : Subalgebra K (Matrix (Fin n) (Fin n) K)) := by
    by_contra hcon
    push Not at hcon
    exact h1 (le_bot_iff.1 hcon)
  have hex : ∃ i j : Fin n, i ≠ j ∧ Matrix.single i j (1 : K) ∈ C := by
    by_cases hA : ∃ i j : Fin n, i ≠ j ∧ X j i ≠ 0
    · obtain ⟨i, j, hij, hx⟩ := hA
      obtain ⟨k, hki, hkj⟩ := exists_third hn i j
      have h3 := Dop_mem hC (Dop_mem hC (Dop_mem hC hXC hij) hkj) (Ne.symm hki)
      rw [Dop_triple X hij hki hkj] at h3
      refine ⟨i, j, hij, ?_⟩
      have := C.smul_mem h3 (X j i)⁻¹
      rwa [smul_smul, inv_mul_cancel₀ hx, one_smul] at this
    · push Not at hA
      by_cases hB : ∃ i j : Fin n, X i i ≠ X j j
      · obtain ⟨i, j, hd⟩ := hB
        have hij : i ≠ j := fun h => hd (by rw [h])
        refine ⟨i, j, hij, ?_⟩
        have h3 := Dop_mem hC hXC hij
        have e : Dop i j X = (X i i - X j j) • Matrix.single i j 1 := by
          ext c d
          simp only [Dop_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
          by_cases h1 : c = i <;> by_cases h2 : d = j
          · subst h1; subst h2; simp [hA _ _ hij]
          · subst h1; simp [h2, Ne.symm h2, hA d j h2]
          · subst h2; simp [h1, Ne.symm h1, hA i c (Ne.symm h1)]
          · simp [h1, h2, Ne.symm h1, Ne.symm h2]
        rw [e] at h3
        have := C.smul_mem h3 (X i i - X j j)⁻¹
        rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hd), one_smul] at this
      · push Not at hB
        exfalso
        apply hXb
        refine Algebra.mem_bot.2 ⟨X ⟨0, by omega⟩ ⟨0, by omega⟩, ?_⟩
        ext a b
        rw [Algebra.algebraMap_eq_smul_one]
        by_cases hab : a = b
        · subst hab; simp [hB a ⟨0, by omega⟩]
        · simp [Matrix.one_apply_ne hab, hA b a (Ne.symm hab)]
  obtain ⟨i, j, hij, hE⟩ := hex
  apply h2
  rw [eq_top_iff]
  intro M _
  rw [Matrix.matrix_eq_sum_single M]
  refine C.sum_mem fun k _ => C.sum_mem fun l _ => ?_
  have hk := single_mem_of_ne hC hn hij hE
  have : Matrix.single k l (M k l) = M k l • Matrix.single k l (1 : K) := by
    simp [Matrix.smul_single]
  rw [this]
  refine C.smul_mem ?_ _
  by_cases hkl : k = l
  · subst hkl
    obtain ⟨m, hm, -⟩ := exists_third hn k k
    have := C.mul_mem (hk k m (Ne.symm hm)) (hk m k hm)
    simpa using this
  · exact hk k l hkl

/-- An automorphism `φ` of `SL_n(K)` is *natural* for commutant/normaliser if there is an induced
operation `τ` on subalgebras. -/
def NaturalAut (φ : MulAut (SpecialLinearGroup (Fin n) K)) : Prop :=
  ∃ τ : Subalgebra K (Matrix (Fin n) (Fin n) K) → Subalgebra K (Matrix (Fin n) (Fin n) K),
    (∀ H : Subgroup (SpecialLinearGroup (Fin n) K), commutant (H.map φ.toMonoidHom) =
      τ (commutant H)) ∧
    ∀ C, normC (τ C) = (normC C).map φ.toMonoidHom

theorem NaturalAut.one : NaturalAut (1 : MulAut (SpecialLinearGroup (Fin n) K)) :=
  ⟨id, fun H => by
    have : (1 : MulAut (SpecialLinearGroup (Fin n) K)).toMonoidHom = MonoidHom.id _ := rfl
    rw [this, Subgroup.map_id]; rfl, fun C => by
    have : (1 : MulAut (SpecialLinearGroup (Fin n) K)).toMonoidHom = MonoidHom.id _ := rfl
    rw [this, Subgroup.map_id]; rfl⟩

theorem NaturalAut.mul {φ ψ : MulAut (SpecialLinearGroup (Fin n) K)} (hφ : NaturalAut φ)
    (hψ : NaturalAut ψ) : NaturalAut (φ * ψ) := by
  obtain ⟨τ, a1, a2⟩ := hφ
  obtain ⟨τ', b1, b2⟩ := hψ
  refine ⟨fun C => τ (τ' C), fun H => ?_, fun C => ?_⟩
  · have : H.map (φ * ψ).toMonoidHom = (H.map ψ.toMonoidHom).map φ.toMonoidHom := by
      rw [Subgroup.map_map]; rfl
    rw [this, a1, b1]
  · have : (normC C).map (φ * ψ).toMonoidHom = ((normC C).map ψ.toMonoidHom).map φ.toMonoidHom := by
      rw [Subgroup.map_map]; rfl
    rw [this, a2, b2]

theorem conjSubalg_inv_conjSubalg (A : GL (Fin n) K)
    (C : Subalgebra K (Matrix (Fin n) (Fin n) K)) :
    conjSubalg A⁻¹ (conjSubalg A C) = C := by
  rw [← conjSubalg_mul, inv_mul_cancel, conjSubalg_one]

theorem comm_conj_iff {a b x m : Matrix (Fin n) (Fin n) K} (hab : a * b = 1) (hba : b * a = 1) :
    (a * m * b) * x = x * (a * m * b) ↔ m * (b * x * a) = (b * x * a) * m := by
  have k1 : m * (b * x * a) = b * ((a * m * b) * x) * a := by
    calc m * (b * x * a) = (b * a) * m * (b * x * a) := by rw [hba, Matrix.one_mul]
      _ = _ := by simp only [Matrix.mul_assoc]
  have k2 : (b * x * a) * m = b * (x * (a * m * b)) * a := by
    calc (b * x * a) * m = (b * x * a) * m * (b * a) := by rw [hba, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  have k3 : (a * m * b) * x = a * (m * (b * x * a)) * b := by
    calc (a * m * b) * x = (a * m * b) * x * (a * b) := by rw [hab, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  have k4 : x * (a * m * b) = a * ((b * x * a) * m) * b := by
    calc x * (a * m * b) = (a * b) * x * (a * m * b) := by rw [hab, Matrix.one_mul]
      _ = _ := by simp only [Matrix.mul_assoc]
  constructor
  · intro h; rw [k1, k2, h]
  · intro h; rw [k3, k4, h]

/-- **Sub-lemma B1.** Conjugation by `GL_n(K)` is natural, with `τ = conjSubalg A`. -/
theorem commutant_map_conj (A : GL (Fin n) K) (H : Subgroup (SpecialLinearGroup (Fin n) K)) :
    commutant (H.map (CatalogueBHigherLinearAction.slConjugation n K A).toMonoidHom) =
      conjSubalg A (commutant H) := by
  have hab : (A : Matrix (Fin n) (Fin n) K) * ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
      = 1 := by rw [← Units.val_mul]; simp
  have hba : ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * (A : Matrix (Fin n) (Fin n) K)
      = 1 := by rw [← Units.val_mul]; simp
  ext x
  rw [mem_conjSubalg, commutant, commutant, Subalgebra.mem_centralizer_iff,
    Subalgebra.mem_centralizer_iff]
  constructor
  · rintro hx _ ⟨h, hh, rfl⟩
    have := hx _ ⟨_, ⟨h, hh, rfl⟩, rfl⟩
    simp only [MulEquiv.coe_toMonoidHom,
      CatalogueBHigherLinearAction.slConjugation_matrix] at this
    exact (comm_conj_iff hab hba).1 this
  · rintro hx _ ⟨_, ⟨h, hh, rfl⟩, rfl⟩
    simp only [MulEquiv.coe_toMonoidHom,
      CatalogueBHigherLinearAction.slConjugation_matrix]
    exact (comm_conj_iff hab hba).2 (hx _ ⟨h, hh, rfl⟩)

theorem normC_conjSubalg (A : GL (Fin n) K) (C : Subalgebra K (Matrix (Fin n) (Fin n) K)) :
    normC (conjSubalg A C) =
      (normC C).map (CatalogueBHigherLinearAction.slConjugation n K A).toMonoidHom := by
  have mem_normC : ∀ {g : SpecialLinearGroup (Fin n) K}
      {C : Subalgebra K (Matrix (Fin n) (Fin n) K)},
      g ∈ normC C ↔ conjSubalg (SpecialLinearGroup.toGL g) C = C := fun {_ _} => Iff.rfl
  ext g
  rw [Subgroup.mem_map, mem_normC]
  have key : ∀ k : SpecialLinearGroup (Fin n) K,
      CatalogueBHigherLinearAction.slConjugation n K A k = g ↔
        SpecialLinearGroup.toGL g * A = A * SpecialLinearGroup.toGL k := by
    intro k
    constructor
    · rintro rfl
      rw [CatalogueBHigherLinearAction.toGL_slConjugation]; group
    · intro h
      apply SpecialLinearGroup.toGL_injective
      rw [CatalogueBHigherLinearAction.toGL_slConjugation, ← h]; group
  constructor
  · intro hg
    refine ⟨(CatalogueBHigherLinearAction.slConjugation n K A).symm g, ?_, by simp⟩
    rw [mem_normC]
    have h := (key ((CatalogueBHigherLinearAction.slConjugation n K A).symm g)).1 (by simp)
    have : conjSubalg A (conjSubalg
        (SpecialLinearGroup.toGL ((CatalogueBHigherLinearAction.slConjugation n K A).symm g)) C)
        = conjSubalg A C := by
      rw [← conjSubalg_mul, ← h, conjSubalg_mul, hg]
    simpa [conjSubalg_inv_conjSubalg] using congrArg (conjSubalg A⁻¹) this
  · rintro ⟨k, hk, rfl⟩
    rw [mem_normC] at hk
    have h := (key k).1 rfl
    rw [← conjSubalg_mul, h, conjSubalg_mul, hk]

theorem naturalAut_conj (A : GL (Fin n) K) :
    NaturalAut (CatalogueBHigherLinearAction.slConjugation n K A) :=
  ⟨conjSubalg A, commutant_map_conj A, normC_conjSubalg A⟩

/-- Apply a field automorphism `σ` entrywise to a subalgebra of `M_n(K)`. -/
def fieldSubalg (σ : K ≃+* K) (C : Subalgebra K (Matrix (Fin n) (Fin n) K)) :
    Subalgebra K (Matrix (Fin n) (Fin n) K) where
  carrier := {y | y.map σ.symm ∈ C}
  mul_mem' {a b} ha hb := by
    have : (a * b).map σ.symm = a.map σ.symm * b.map σ.symm :=
      (σ.symm.toRingHom.mapMatrix.map_mul a b)
    simpa [this] using C.mul_mem ha hb
  add_mem' {a b} ha hb := by
    have : (a + b).map σ.symm = a.map σ.symm + b.map σ.symm := Matrix.map_add _ (by simp) a b
    simpa [this] using C.add_mem ha hb
  algebraMap_mem' c := by
    have : (algebraMap K (Matrix (Fin n) (Fin n) K) c).map σ.symm =
        algebraMap K (Matrix (Fin n) (Fin n) K) (σ.symm c) := by
      ext i j
      by_cases h : i = j <;> simp [Matrix.algebraMap_matrix_apply, h]
    show (algebraMap K (Matrix (Fin n) (Fin n) K) c).map σ.symm ∈ C
    rw [this]; exact C.algebraMap_mem _

@[simp] theorem map_map_symm' (σ : K ≃+* K) (M : Matrix (Fin n) (Fin n) K) :
    (M.map σ).map σ.symm = M := by ext; simp

@[simp] theorem map_symm_map' (σ : K ≃+* K) (M : Matrix (Fin n) (Fin n) K) :
    (M.map σ.symm).map σ = M := by ext; simp

theorem mem_fieldSubalg {σ : K ≃+* K} {C : Subalgebra K (Matrix (Fin n) (Fin n) K)}
    {y : Matrix (Fin n) (Fin n) K} : y ∈ fieldSubalg σ C ↔ y.map σ.symm ∈ C := Iff.rfl

theorem fieldSubalg_injective (σ : K ≃+* K) :
    Function.Injective (fieldSubalg (n := n) σ) := by
  intro C D h
  ext x
  have := congrArg (fun E => x.map σ ∈ E) h
  rw [mem_fieldSubalg, mem_fieldSubalg, map_map_symm'] at this
  exact iff_of_eq this

theorem conjSubalg_slFieldAut (σ : K ≃+* K) (g : SpecialLinearGroup (Fin n) K)
    (C : Subalgebra K (Matrix (Fin n) (Fin n) K)) :
    conjSubalg (SpecialLinearGroup.toGL
      (CatalogueBHigherLinearField.slFieldAut (Fin n) K σ g)) (fieldSubalg σ C) =
      fieldSubalg σ (conjSubalg (SpecialLinearGroup.toGL g) C) := by
  ext x
  rw [mem_conjSubalg, mem_fieldSubalg, mem_fieldSubalg, mem_conjSubalg]
  have h1 : (((SpecialLinearGroup.toGL
      (CatalogueBHigherLinearField.slFieldAut (Fin n) K σ g))⁻¹ : GL (Fin n) K) :
      Matrix (Fin n) (Fin n) K) = (((SpecialLinearGroup.toGL g)⁻¹ : GL (Fin n) K) :
      Matrix (Fin n) (Fin n) K).map σ := by
    rw [← map_inv, ← map_inv]
    ext i j; rfl
  have h2 : ((SpecialLinearGroup.toGL
      (CatalogueBHigherLinearField.slFieldAut (Fin n) K σ g) : GL (Fin n) K) :
      Matrix (Fin n) (Fin n) K) = ((SpecialLinearGroup.toGL g : GL (Fin n) K) :
      Matrix (Fin n) (Fin n) K).map σ := by
    ext i j; rfl
  rw [h1, h2]
  have : (((SpecialLinearGroup.toGL g)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map σ * x *
      ((SpecialLinearGroup.toGL g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map σ =
      (((((SpecialLinearGroup.toGL g)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *
        x.map σ.symm * ((SpecialLinearGroup.toGL g : GL (Fin n) K) :
          Matrix (Fin n) (Fin n) K))).map σ := by
    simp only [Matrix.map_mul, map_symm_map']
  rw [this, map_map_symm']

/-- **Sub-lemma B2.** Field automorphisms are natural (`τ` = apply `σ` entrywise). -/
theorem naturalAut_field [Finite K] (σ : K ≃+* K) :
    NaturalAut (CatalogueBHigherLinearField.slFieldAut (Fin n) K σ) := by
  refine ⟨fieldSubalg σ, fun H => ?_, fun C => ?_⟩
  · ext y
    rw [mem_fieldSubalg]
    simp only [commutant, Subalgebra.mem_centralizer_iff, Set.mem_image, SetLike.mem_coe,
      Subgroup.mem_map]
    have hφ : ∀ g : SpecialLinearGroup (Fin n) K,
        (((CatalogueBHigherLinearField.slFieldAut (Fin n) K σ).toMonoidHom g :
          SpecialLinearGroup (Fin n) K) :
          Matrix (Fin n) (Fin n) K) = (g : Matrix (Fin n) (Fin n) K).map σ := fun g => rfl
    constructor
    · rintro h z ⟨g, hg, rfl⟩
      have := h _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      rw [hφ] at this
      have h3 := congrArg (fun M => M.map σ.symm) this
      simpa only [Matrix.map_mul, map_map_symm'] using h3
    · rintro h z ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      have := h _ ⟨g, hg, rfl⟩
      have h3 := congrArg (fun M => M.map σ) this
      rw [hφ]
      simpa only [Matrix.map_mul, map_symm_map'] using h3
  · ext g'
    obtain ⟨g, rfl⟩ := (CatalogueBHigherLinearField.slFieldAut (Fin n) K σ).surjective g'
    have hinj := (CatalogueBHigherLinearField.slFieldAut (Fin n) K σ).injective
    have hm := Subgroup.mem_map_iff_mem
      (f := (CatalogueBHigherLinearField.slFieldAut (Fin n) K σ).toMonoidHom) hinj
      (K := normC C) (x := g)
    refine Iff.trans ?_ hm.symm
    change conjSubalg _ _ = _ ↔ conjSubalg _ _ = _
    rw [conjSubalg_slFieldAut]
    exact (fieldSubalg_injective σ).eq_iff

/-- Transpose of a subalgebra (closed under products since `(XY)ᵀ = YᵀXᵀ`). -/
def transposeSubalg (C : Subalgebra K (Matrix (Fin n) (Fin n) K)) :
    Subalgebra K (Matrix (Fin n) (Fin n) K) where
  carrier := {x | xᵀ ∈ C}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, Matrix.transpose_mul] at *
    exact C.mul_mem hb ha
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, Matrix.transpose_add] at *
    exact C.add_mem ha hb
  algebraMap_mem' r := by
    simp only [Set.mem_setOf_eq, Algebra.algebraMap_eq_smul_one, Matrix.transpose_smul,
      Matrix.transpose_one]
    exact C.smul_mem C.one_mem r

theorem mem_transposeSubalg {C : Subalgebra K (Matrix (Fin n) (Fin n) K)}
    {x : Matrix (Fin n) (Fin n) K} : x ∈ transposeSubalg C ↔ xᵀ ∈ C := Iff.rfl

theorem transposeSubalg_injective :
    Function.Injective (transposeSubalg : Subalgebra K (Matrix (Fin n) (Fin n) K) → _) := by
  intro C D h
  ext x
  have := congrArg (fun E : Subalgebra K (Matrix (Fin n) (Fin n) K) => xᵀ ∈ E) h
  simpa [mem_transposeSubalg] using this

/-- **Sub-lemma B3.** Inverse transpose is natural (`τ C = Cᵀ`). -/
theorem naturalAut_graph :
    NaturalAut (CatalogueBGraphForm.slGraphAut n K) := by
  refine ⟨transposeSubalg, fun H => ?_, fun C => ?_⟩
  · ext x
    rw [mem_transposeSubalg, commutant, commutant, Subalgebra.mem_centralizer_iff,
      Subalgebra.mem_centralizer_iff]
    constructor
    · rintro hx _ ⟨h, hh, rfl⟩
      have := hx _ ⟨_, ⟨h⁻¹, H.inv_mem hh, rfl⟩, rfl⟩
      simp only [MulEquiv.coe_toMonoidHom, CatalogueBGraphForm.slGraphAut_matrix,
        inv_inv] at this
      have := congrArg Matrix.transpose this
      simpa [Matrix.transpose_mul] using this.symm
    · rintro hx _ ⟨_, ⟨h, hh, rfl⟩, rfl⟩
      simp only [MulEquiv.coe_toMonoidHom, CatalogueBGraphForm.slGraphAut_matrix]
      have := hx _ ⟨h⁻¹, H.inv_mem hh, rfl⟩
      have := congrArg Matrix.transpose this
      simpa [Matrix.transpose_mul] using this.symm
  · ext g
    rw [Subgroup.mem_map]
    have key : conjSubalg (SpecialLinearGroup.toGL g) (transposeSubalg C) =
        transposeSubalg (conjSubalg (SpecialLinearGroup.toGL
          (CatalogueBGraphForm.slGraphAut n K g)) C) := by
      ext x
      have e1 : (((SpecialLinearGroup.toGL g)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
          = ((g⁻¹ : SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
        rw [← map_inv]; rfl
      have e2 : (((SpecialLinearGroup.toGL (CatalogueBGraphForm.slGraphAut n K g))⁻¹ :
          GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = (g : Matrix (Fin n) (Fin n) K)ᵀ := by
        rw [← map_inv]
        change (((CatalogueBGraphForm.slGraphAut n K g)⁻¹ : SpecialLinearGroup (Fin n) K) :
          Matrix (Fin n) (Fin n) K) = _
        rw [← map_inv, CatalogueBGraphForm.slGraphAut_matrix, inv_inv]
      have e3 : ((SpecialLinearGroup.toGL (CatalogueBGraphForm.slGraphAut n K g) :
          GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
          ((g⁻¹ : SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ := by
        rw [← CatalogueBGraphForm.slGraphAut_matrix]; rfl
      have e4 : ((SpecialLinearGroup.toGL g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
          (g : Matrix (Fin n) (Fin n) K) := rfl
      rw [mem_transposeSubalg, mem_conjSubalg, mem_transposeSubalg, mem_conjSubalg, e1, e2, e3, e4,
        Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]
    have hg : g ∈ normC (transposeSubalg C) ↔
        CatalogueBGraphForm.slGraphAut n K g ∈ normC C := by
      change conjSubalg _ _ = _ ↔ conjSubalg _ _ = _
      rw [key]
      constructor
      · intro h; exact transposeSubalg_injective h
      · intro h; rw [h]
    rw [hg]
    constructor
    · intro h
      exact ⟨CatalogueBGraphForm.slGraphAut n K g, h,
        (CatalogueBGraphForm.slGraphAut n K).left_inv g⟩
    · rintro ⟨k, hk, rfl⟩
      change CatalogueBGraphForm.slGraphAut n K (CatalogueBGraphForm.slGraphAut n K k) ∈ _
      rw [show CatalogueBGraphForm.slGraphAut n K (CatalogueBGraphForm.slGraphAut n K k) = k from
        (CatalogueBGraphForm.slGraphAut n K).left_inv k]
      exact hk

/-- `K^n` is a semisimple `H`-module (as in `PSL.lean`, unfolded). -/
def SemisimpleRep (H : Subgroup (SpecialLinearGroup (Fin n) K)) : Prop :=
  ∀ W : Submodule K (Fin n → K),
    (∀ h ∈ H, ∀ v ∈ W, (h : Matrix (Fin n) (Fin n) K).mulVec v ∈ W) →
    ∃ W' : Submodule K (Fin n → K),
      (∀ h ∈ H, ∀ v ∈ W', (h : Matrix (Fin n) (Fin n) K).mulVec v ∈ W') ∧ IsCompl W W'

/-- **Sub-lemma C** (orbit count).  The commutants of subgroups `H ≤ SL_n(K)` with `K^n`
semisimple fall into `≤ 6^n` conjugacy classes under `GL_n(K)`: `C ≅ ∏ M_{m_i}(F_{q^{e_i}})` and
`K^n ≅ ⊕ S_i^{μ_i}` with `Σ m_i e_i μ_i = n` (Wedderburn–Artin, Wedderburn's little theorem,
uniqueness of simple modules). -/
theorem commutant_classes (n : ℕ) (K : Type) [Field K] [Fintype K] :
    ∃ R : Set (Subalgebra K (Matrix (Fin n) (Fin n) K)), Nat.card R ≤ 6 ^ n ∧
      ∀ H : Subgroup (SpecialLinearGroup (Fin n) K), SemisimpleRep H →
        ∃ C₀ ∈ R, ∃ A : GL (Fin n) K, conjSubalg A C₀ = commutant H := by
  obtain ⟨R, hR, hcl⟩ := CommClasses.exists_classes n K
  refine ⟨R, hR, fun H hH => ?_⟩
  let S : Set (Matrix (Fin n) (Fin n) K) :=
    (fun g : SpecialLinearGroup (Fin n) K => (g : Matrix (Fin n) (Fin n) K)) '' (H : Set _)
  have hS : CommClasses.SemisimpleSet S := by
    intro W hW
    obtain ⟨W', h1, h2⟩ := hH W (fun h hh v hv => hW _ ⟨h, hh, rfl⟩ v hv)
    exact ⟨W', by rintro _ ⟨h, hh, rfl⟩ v hv; exact h1 h hh v hv, h2⟩
  obtain ⟨C₀, hC₀, A, hA⟩ := hcl S hS
  refine ⟨C₀, hC₀, A, ?_⟩
  ext x
  rw [mem_conjSubalg]
  exact (hA x).symm


section Wiring

open CFSG.LocalAnalysis.ComponentInitial.LinearFlag

theorem coe_toGL_inv (g : SpecialLinearGroup (Fin n) K) :
    (((SpecialLinearGroup.toGL g)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      ((g⁻¹ : SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
  rw [← map_inv]; rfl

theorem mem_conjSubalg_sl {g : SpecialLinearGroup (Fin n) K}
    {C : Subalgebra K (Matrix (Fin n) (Fin n) K)} {x : Matrix (Fin n) (Fin n) K} :
    x ∈ conjSubalg (SpecialLinearGroup.toGL g) C ↔
      ((g⁻¹ : SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) * x *
        (g : Matrix (Fin n) (Fin n) K) ∈ C := by
  rw [mem_conjSubalg, coe_toGL_inv]; rfl

theorem mem_normC {g : SpecialLinearGroup (Fin n) K}
    {C : Subalgebra K (Matrix (Fin n) (Fin n) K)} :
    g ∈ normC C ↔ conjSubalg (SpecialLinearGroup.toGL g) C = C := Iff.rfl

theorem scalars_le_normC (C : Subalgebra K (Matrix (Fin n) (Fin n) K)) :
    scalars n K ≤ normC C := by
  intro g hg
  obtain ⟨c, -, hc⟩ := mem_scalars.1 hg
  rw [mem_normC]
  ext x
  rw [mem_conjSubalg_sl]
  have h1 : (g : Matrix (Fin n) (Fin n) K) * x = x * g := by
    rw [hc]; exact (Matrix.scalar_commute _ (fun r => Commute.all _ r) x).eq
  have h2 : ((g⁻¹ : SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *
      (g : Matrix (Fin n) (Fin n) K) = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul g⁻¹ g, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one]
  have : ((g⁻¹ : SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) * x * g = x := by
    rw [Matrix.mul_assoc, ← h1, ← Matrix.mul_assoc, h2, Matrix.one_mul]
  rw [this]

theorem mem_normC_commutant {H : Subgroup (SpecialLinearGroup (Fin n) K)}
    {g : SpecialLinearGroup (Fin n) K} (hg : g ∈ H) : g ∈ normC (commutant H) := by
  have P : ∀ g ∈ H, ∀ x ∈ commutant H,
      ((g⁻¹ : SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) * x *
        (g : Matrix (Fin n) (Fin n) K) ∈ commutant H := by
    intro g hg x hx
    rw [commutant, Subalgebra.mem_centralizer_iff K] at hx ⊢
    rintro y ⟨h, hh, rfl⟩
    have hk := hx _ ⟨g * h * g⁻¹, H.mul_mem (H.mul_mem hg hh) (H.inv_mem hg), rfl⟩
    have e1 : (g : Matrix (Fin n) (Fin n) K) * ((g⁻¹ : SpecialLinearGroup (Fin n) K) :
        Matrix (Fin n) (Fin n) K) = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul g g⁻¹, mul_inv_cancel,
        Matrix.SpecialLinearGroup.coe_one]
    have e2 : ((g⁻¹ : SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *
        (g : Matrix (Fin n) (Fin n) K) = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul g⁻¹ g, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one]
    simp only [Matrix.SpecialLinearGroup.coe_mul] at hk
    set G := (g : Matrix (Fin n) (Fin n) K)
    set G' := ((g⁻¹ : SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K)
    set Hh := (h : Matrix (Fin n) (Fin n) K)
    calc Hh * (G' * x * G) = G' * (G * Hh * G' * x) * G := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc G' G, e2, Matrix.one_mul]
      _ = G' * (x * (G * Hh * G')) * G := by rw [hk]
      _ = G' * x * G * Hh := by
          simp only [Matrix.mul_assoc]
          rw [e2, Matrix.mul_one]
  rw [mem_normC]
  ext x
  rw [mem_conjSubalg_sl]
  have e1 : (g : Matrix (Fin n) (Fin n) K) * ((g⁻¹ : SpecialLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K) = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul g g⁻¹, mul_inv_cancel,
        Matrix.SpecialLinearGroup.coe_one]
  refine ⟨fun hx => ?_, fun hx => P g hg x hx⟩
  have := P g⁻¹ (H.inv_mem hg) _ hx
  rw [inv_inv] at this
  have e : (g : Matrix (Fin n) (Fin n) K) * (((g⁻¹ : SpecialLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K) * x * g) * ((g⁻¹ : SpecialLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K) = x := by
    simp only [Matrix.mul_assoc]
    rw [e1, Matrix.mul_one, ← Matrix.mul_assoc (g : Matrix (Fin n) (Fin n) K), e1,
      Matrix.one_mul]
  rwa [e] at this

theorem commutant_ne_top {H : Subgroup (SpecialLinearGroup (Fin n) K)}
    (hH : ∃ g ∈ H, g ∉ scalars n K) : commutant H ≠ ⊤ := by
  intro htop
  obtain ⟨g, hg, hgs⟩ := hH
  apply hgs
  rw [scalars_eq_center, Subgroup.mem_center_iff]
  intro h
  apply Subtype.ext
  have hz : (h : Matrix (Fin n) (Fin n) K) ∈ commutant H := by rw [htop]; trivial
  have := (Subalgebra.mem_centralizer_iff K).1 hz _ ⟨g, hg, rfl⟩
  exact this.symm

theorem commutant_ne_bot {H : Subgroup (SpecialLinearGroup (Fin n) K)}
    (hH : ¬ ∀ X : Matrix (Fin n) (Fin n) K,
      (∀ h ∈ H, X * (h : Matrix (Fin n) (Fin n) K) = (h : Matrix (Fin n) (Fin n) K) * X) →
        ∃ c : K, X = c • 1) : commutant H ≠ ⊥ := by
  intro hbot
  apply hH
  intro X hX
  have hm : X ∈ commutant H := by
    rw [commutant, Subalgebra.mem_centralizer_iff K]
    rintro y ⟨h, hh, rfl⟩
    exact (hX h hh).symm
  rw [hbot, Algebra.mem_bot] at hm
  obtain ⟨c, rfl⟩ := hm
  exact ⟨c, by simp [Algebra.algebraMap_eq_smul_one]⟩

/-- The scheme subgroup of `PSL_n(K)`: image of the normaliser of the commutant of the lift. -/
def XC (L : Subgroup (projectiveSL n K)) : Subgroup (projectiveSL n K) :=
  (normC (commutant (L.comap (proj n K)))).map (proj n K)

theorem le_XC (L : Subgroup (projectiveSL n K)) : L ≤ XC L := by
  intro x hx
  obtain ⟨g, rfl⟩ := proj_surjective n K x
  exact ⟨g, mem_normC_commutant (H := L.comap (proj n K)) hx, rfl⟩

theorem XC_ne_top (hn : 3 ≤ n) [Finite K] (L : Subgroup (projectiveSL n K)) (hL : L ≠ ⊥)
    (hC : ¬ ∀ X : Matrix (Fin n) (Fin n) K,
      (∀ h ∈ L.comap (proj n K), X * (h : Matrix (Fin n) (Fin n) K) =
        (h : Matrix (Fin n) (Fin n) K) * X) → ∃ c : K, X = c • 1) : XC L ≠ ⊤ := by
  have hH : ∃ g ∈ L.comap (proj n K), g ∉ scalars n K := by
    obtain ⟨⟨x, hx⟩, hx1'⟩ := (Subgroup.ne_bot_iff_exists_ne_one.1 hL)
    have hx1 : x ≠ 1 := fun h => hx1' (Subtype.ext h)
    obtain ⟨g, rfl⟩ := proj_surjective n K x
    refine ⟨g, hx, fun hs => hx1 ?_⟩
    simpa using proj_eq_one_iff.2 hs
  have h1 := commutant_ne_bot hC
  have h2 := commutant_ne_top hH
  have h3 := normC_ne_top hn h1 h2
  intro htop
  apply h3
  have := congrArg (Subgroup.comap (proj n K)) htop
  rw [XC, Subgroup.comap_map_eq, ker_proj, Subgroup.comap_top] at this
  rwa [sup_eq_left.2 (scalars_le_normC _)] at this

theorem comap_map_descendAut (φ : MulAut (SpecialLinearGroup (Fin n) K))
    (L : Subgroup (projectiveSL n K)) :
    (L.map (descendAut n K φ).toMonoidHom).comap (proj n K) =
      (L.comap (proj n K)).map φ.toMonoidHom := by
  ext g
  constructor
  · intro hg
    obtain ⟨y, hy, hyg⟩ := hg
    obtain ⟨k, rfl⟩ := proj_surjective n K y
    have h1 : proj n K (φ k) = proj n K g := by
      rw [← descendAut_proj]; exact hyg
    have h2 := proj_eq_proj_iff.1 h1
    have h3 : (φ k)⁻¹ * g ∈ (scalars n K).map φ.toMonoidHom := by
      have hs := map_scalars_eq n K φ
      change _ ∈ Subgroup.map (φ : SpecialLinearGroup (Fin n) K →* SpecialLinearGroup (Fin n) K) _
      rw [hs]; exact h2
    obtain ⟨t, ht, hts⟩ := h3
    refine ⟨k * t, ?_, ?_⟩
    · show proj n K (k * t) ∈ L
      rw [map_mul, proj_eq_one_iff.2 ht, mul_one]; exact hy
    · show φ (k * t) = g
      rw [map_mul]
      have : φ t = (φ k)⁻¹ * g := hts
      rw [this]; group
  · rintro ⟨k, hk, rfl⟩
    exact ⟨proj n K k, hk, descendAut_proj n K φ k⟩

theorem XC_map_natural {φ : MulAut (SpecialLinearGroup (Fin n) K)} (hφ : NaturalAut φ)
    (L : Subgroup (projectiveSL n K)) :
    XC (L.map (descendAut n K φ).toMonoidHom) = (XC L).map (descendAut n K φ).toMonoidHom := by
  obtain ⟨τ, h1, h2⟩ := hφ
  rw [XC, XC, comap_map_descendAut, h1, h2, Subgroup.map_map, Subgroup.map_map]
  congr 1

theorem XC_conj (A : GL (Fin n) K) (C₀ : Subalgebra K (Matrix (Fin n) (Fin n) K)) :
    (normC (conjSubalg A C₀)).map (proj n K) =
      ((normC C₀).map (proj n K)).map (conjAut n K A).toMonoidHom := by
  rw [normC_conjSubalg, Subgroup.map_map, Subgroup.map_map]
  congr 1

theorem NaturalAut.pow {φ : MulAut (SpecialLinearGroup (Fin n) K)} (hφ : NaturalAut φ) :
    ∀ k : ℕ, NaturalAut (φ ^ k)
  | 0 => by rw [pow_zero]; exact NaturalAut.one
  | k + 1 => by rw [pow_succ]; exact (NaturalAut.pow hφ k).mul hφ

/-- Every automorphism of `PSL_n(K)` (`n ≥ 3`) descends from a natural automorphism of `SL_n(K)`. -/
theorem exists_natural_descend [Finite K] (hn : 3 ≤ n) (α : MulAut (projectiveSL n K)) :
    ∃ φ : MulAut (SpecialLinearGroup (Fin n) K), NaturalAut φ ∧ α = descendAut n K φ := by
  obtain ⟨-, h⟩ := automorphism_generation (K := K) hn
  obtain ⟨A, σ, ε, hε, rfl⟩ := h α
  refine ⟨CatalogueBHigherLinearAction.slConjugation n K A *
    CatalogueBHigherLinearField.slFieldAut (Fin n) K σ * CatalogueBGraphForm.slGraphAut n K ^ ε,
    ((naturalAut_conj A).mul (naturalAut_field σ)).mul (naturalAut_graph.pow ε), ?_⟩
  simp only [map_mul, map_pow]
  rfl

theorem finite_subalgebra [Finite K] :
    Finite (Subalgebra K (Matrix (Fin n) (Fin n) K)) :=
  Finite.of_injective (fun C => (C : Set (Matrix (Fin n) (Fin n) K)))
    (fun _ _ h => SetLike.coe_injective h)

end Wiring

end NikolovSegal.MS.PSL.Comm
