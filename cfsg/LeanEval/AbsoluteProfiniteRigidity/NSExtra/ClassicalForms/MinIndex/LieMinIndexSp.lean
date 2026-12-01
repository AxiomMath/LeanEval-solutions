module

public import Mathlib
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.ClassS.MaxClassDefs
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.MinIndex.MaxClassCongr
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.MinIndex.OrbitBound
public import CFSG.Open.StatedDefs
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.MinIndex.LinearCharacters
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.MinIndex.SpUnipotent

/-!
# Minimal index of `PSp_{2r}(q)` (node M-Sp)

`q ^ r ≤ 4 m(PSp_{2r}(q))²`. The model is `CFSG.Open.StatedProj (CFSG.Open.StatedSp r K)`
(Gram matrix `J = [[0, 1], [-1, 0]]` on `Fin r ⊕ Fin r`). Landazuri–Seitz in permutation form:
`Z` = image of the Siegel unipotent radical `{[[1, S], [0, 1]] : S = Sᵀ}` (`≅ Sym_r(K)`, elementary
abelian), `L` = image of `{diag(A, A⁻ᵀ) : A ∈ GL_r(K)}` acting by `S ↦ A S Aᵀ`. Characters of
`Sym_r(K)` are `S ↦ Tr_{K/𝔽_p}(tr(T S))`, `T` symmetric, and `L` acts by congruence `T ↦ A⁻ᵀ T A⁻¹`;
a nonzero symmetric `T` has at least `(q^r - 1)/2` congruent matrices (e.g. if `rank T = 1`,
`T = c·w wᵀ` and its orbit contains all `c a² w' w'ᵀ`; for `rank ≥ 2` the orbit is larger — it
suffices to show every orbit of nonzero `T` contains `≥ (q^r - 1)/2` elements, e.g. by exhibiting
`(q^r-1)/2` distinct conjugates `A⁻ᵀ T A⁻¹`). In characteristic `2` use alternating/quadratic forms
care: the bound `(q^r - 1)/2` still holds.
-/

@[expose] public section

namespace RandomGeneration

open Matrix CFSG.Open in
/-- Generic Landazuri–Seitz step for `PSp_{2r}(K)`: an injective additive family `S` of symmetric
matrices gives an elementary abelian subgroup `Z` of the projective symplectic group, and a family
`𝓜` of invertible matrices realised by Levi elements gives `n + 1 ≤ m` whenever every nonzero
vector has `n` images `c₀ ᵥ* T`, `T ∈ 𝓜`. -/
theorem succ_le_minMaxIndex_of_family (K : Type) [Field K] [Fintype K] (r : ℕ)
    [IsSimpleGroup (StatedProj (StatedSp r K))]
    {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (S : (ι → K) →+ Matrix (Fin r) (Fin r) K) (hS : ∀ x, (S x)ᵀ = S x)
    (hinj : Function.Injective S) (M : Set (Matrix ι ι K))
    (hM : ∀ T ∈ M, IsUnit T ∧ ∃ A : (Matrix (Fin r) (Fin r) K)ˣ,
      ∀ x, (A : Matrix _ _ K) * S x * (A : Matrix _ _ K)ᵀ = S (T *ᵥ x))
    (n : ℕ) (hn : ∀ c₀ : ι → K, c₀ ≠ 0 → n ≤ {c | ∃ T ∈ M, c = c₀ ᵥ* T}.ncard) :
    n + 1 ≤ minMaxIndex (StatedProj (StatedSp r K)) := by
  classical
  set φ := upperHom S hS with hφdef
  have hφ : Function.Injective φ := upperHom_injective S hS hinj
  apply le_minMaxIndex_of_faithful
  intro Ω _ _ _
  refine le_card_of_character_orbits (ringChar K) φ.range (Subgroup.normalizer (φ.range : Set _))
    ?_ ?_ ?_ le_rfl n ?_
  · intro h
    have h1 : φ (Multiplicative.ofAdd (fun _ : ι => (1 : K))) = 1 := by
      have : φ (Multiplicative.ofAdd (fun _ : ι => (1 : K))) ∈ φ.range := ⟨_, rfl⟩
      rw [h] at this
      simpa using this
    have h2 := hφ (h1.trans (map_one φ).symm)
    obtain ⟨i⟩ := ‹Nonempty ι›
    have := congrFun (Multiplicative.ofAdd.injective h2) i
    simp at this
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    rw [← map_mul, ← map_mul, mul_comm]
  · rintro _ ⟨a, rfl⟩
    rw [← map_pow]
    obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective a
    have : (Multiplicative.ofAdd x) ^ ringChar K = 1 := by
      rw [← ofAdd_nsmul]
      have : ringChar K • x = 0 := by
        funext i
        simp [← Nat.cast_smul_eq_nsmul K]
      rw [this]; rfl
    rw [this, map_one]
  · intro χ hχ
    obtain ⟨c₀, hc₀, hle⟩ := ncard_orbit_le_ncard_conjugates φ hφ M (fun T hT => by
      obtain ⟨hu, A, hA⟩ := hM T hT
      exact ⟨hu, leviProj A, fun x => leviProj_conj S hS A T hA x⟩) χ hχ
    exact (hn c₀ hc₀).trans hle

open Matrix CFSG.Open in
/-- The case `r = 1`: `q ≤ 4 m(PSp_2(q))²`. -/
theorem psp_one_card_le_minMaxIndex (K : Type) [Field K] [Fintype K]
    [IsSimpleGroup (StatedProj (StatedSp 1 K))] :
    Fintype.card K ≤ 4 * minMaxIndex (StatedProj (StatedSp 1 K)) ^ 2 := by
  classical
  let S : (Fin 1 → K) →+ Matrix (Fin 1) (Fin 1) K :=
    { toFun := fun x => Matrix.of fun _ _ => x 0
      map_zero' := by ext; simp
      map_add' := fun x y => by ext; simp }
  have hS : ∀ x, (S x)ᵀ = S x := fun x => by ext; simp [S]
  have hinj : Function.Injective S := by
    intro x y h
    funext i
    have := congrFun (congrFun h 0) 0
    simpa [S, Fin.fin_one_eq_zero i] using this
  let sq : K → Matrix (Fin 1) (Fin 1) K := fun a => Matrix.of fun _ _ => a
  have hsq : ∀ a : K, a ≠ 0 → IsUnit (sq a) := by
    intro a ha
    rw [Matrix.isUnit_iff_isUnit_det]
    simpa [sq, Matrix.det_unique] using ha
  let M : Set (Matrix (Fin 1) (Fin 1) K) := {T | ∃ a : K, a ≠ 0 ∧ T = sq (a ^ 2)}
  have hM : ∀ T ∈ M, IsUnit T ∧ ∃ A : (Matrix (Fin 1) (Fin 1) K)ˣ,
      ∀ x, (A : Matrix _ _ K) * S x * (A : Matrix _ _ K)ᵀ = S (T *ᵥ x) := by
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨hsq _ (pow_ne_zero 2 ha), (hsq a ha).unit, fun x => ?_⟩
    ext i j
    simp [S, sq, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.fin_one_eq_zero i,
      Fin.fin_one_eq_zero j, pow_two, mul_assoc, mul_comm, mul_left_comm]
  have hcount : ∀ c₀ : Fin 1 → K, c₀ ≠ 0 →
      (Fintype.card K - 1) / 2 ≤ {c | ∃ T ∈ M, c = c₀ ᵥ* T}.ncard := by
    intro c₀ hc₀
    have hu : c₀ 0 ≠ 0 := by
      intro h; apply hc₀; funext i; simpa [Fin.fin_one_eq_zero i] using h
    let h : Kˣ → (Fin 1 → K) := fun a => fun _ => c₀ 0 * (a : K) ^ 2
    have h1 : Fintype.card Kˣ ≤ 2 * (Finset.univ.image h).card := by
      refine Finset.card_le_mul_card_image Finset.univ 2 ?_
      intro y hy
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hy
      refine (Finset.card_le_card (t := {a, -a}) ?_).trans Finset.card_le_two
      intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, h] at hb
      have hb' : (b : K) ^ 2 = (a : K) ^ 2 := by
        have := congrFun hb 0
        exact mul_left_cancel₀ hu this
      have : (b : K) = a ∨ (b : K) = -a := sq_eq_sq_iff_eq_or_eq_neg.mp hb'
      rcases this with h2 | h2
      · simp [Units.ext h2]
      · have : b = -a := Units.ext (by simpa using h2)
        simp [this]
    have h2 : (Finset.univ.image h : Set (Fin 1 → K)) ⊆ {c | ∃ T ∈ M, c = c₀ ᵥ* T} := by
      intro c hc
      obtain ⟨a, rfl⟩ : ∃ a, h a = c := by simpa using hc
      refine ⟨sq ((a : K) ^ 2), ⟨a, a.ne_zero, rfl⟩, ?_⟩
      funext j
      simp [h, sq, Matrix.vecMul, dotProduct, Fin.fin_one_eq_zero j]
    have h3 := Set.ncard_le_ncard h2 (Set.toFinite _)
    rw [Set.ncard_coe_finset] at h3
    rw [Fintype.card_units] at h1
    omega
  have key := succ_le_minMaxIndex_of_family K 1 S hS hinj M hM _ hcount
  set m := minMaxIndex (StatedProj (StatedSp 1 K))
  have hq : 1 ≤ Fintype.card K := Fintype.card_pos
  have : Fintype.card K ≤ 2 * m := by omega
  nlinarith

open Matrix CFSG.Open in
/-- The case `r ≥ 2`: `q ^ r ≤ m(PSp_{2r}(q))²`. -/
theorem psp_two_le_card_pow_le_minMaxIndex (K : Type) [Field K] [Fintype K] (r : ℕ) (hr : 2 ≤ r)
    [IsSimpleGroup (StatedProj (StatedSp r K))] :
    Fintype.card K ^ r ≤ minMaxIndex (StatedProj (StatedSp r K)) ^ 2 := by
  classical
  let i0 : Fin r := ⟨0, by omega⟩
  haveI : Nonempty {j : Fin r // j ≠ i0} := ⟨⟨⟨1, by omega⟩, by simp [i0, Fin.ext_iff]⟩⟩
  have hcard : Fintype.card {j : Fin r // j ≠ i0} = r - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; simp
  have hM : ∀ T ∈ {T : Matrix {j : Fin r // j ≠ i0} {j : Fin r // j ≠ i0} K | IsUnit T},
      IsUnit T ∧ ∃ A : (Matrix (Fin r) (Fin r) K)ˣ,
        ∀ x, (A : Matrix _ _ K) * firstRowS i0 x * (A : Matrix _ _ K)ᵀ =
          firstRowS i0 (T *ᵥ x) := by
    intro T hT
    refine ⟨hT, (hT.map blockHom).unit, fun x => ?_⟩
    rw [IsUnit.unit_spec]
    exact blockHom_conj T x
  have key := succ_le_minMaxIndex_of_family K r (firstRowS i0) (firstRowS_symm i0)
    (firstRowS_injective i0) _ hM (Nat.card ({j : Fin r // j ≠ i0} → K) - 1)
    (fun c₀ hc₀ => ncard_orbit_ge_of_units c₀ hc₀)
  have hN : Nat.card ({j : Fin r // j ≠ i0} → K) = Fintype.card K ^ (r - 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, hcard]
  have hpos : 0 < Fintype.card K ^ (r - 1) := pow_pos Fintype.card_pos _
  rw [hN] at key
  set m := minMaxIndex (StatedProj (StatedSp r K))
  have h1 : Fintype.card K ^ (r - 1) ≤ m := by omega
  calc Fintype.card K ^ r ≤ Fintype.card K ^ (2 * (r - 1)) :=
        Nat.pow_le_pow_right Fintype.card_pos (by omega)
    _ = (Fintype.card K ^ (r - 1)) ^ 2 := by rw [← pow_mul, mul_comm]
    _ ≤ m ^ 2 := Nat.pow_le_pow_left h1 2

/-- **Node M-Sp**: `q ^ r ≤ 4 m(PSp_{2r}(q))²`. -/
theorem psp_card_pow_le_minMaxIndex (K : Type) [Field K] [Fintype K] (r : ℕ) (hr : 1 ≤ r)
    [IsSimpleGroup (CFSG.Open.StatedProj (CFSG.Open.StatedSp r K))] :
    Fintype.card K ^ r ≤ 4 * minMaxIndex (CFSG.Open.StatedProj (CFSG.Open.StatedSp r K)) ^ 2 := by
  rcases Nat.lt_or_ge r 2 with h | h
  · obtain rfl : r = 1 := by omega
    simpa using psp_one_card_le_minMaxIndex K
  · have := psp_two_le_card_pow_le_minMaxIndex K r h
    omega

end RandomGeneration
