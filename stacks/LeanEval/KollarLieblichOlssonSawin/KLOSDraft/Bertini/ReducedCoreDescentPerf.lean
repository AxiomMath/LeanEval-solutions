module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.ReducedCoreDescentLoc
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.ReducedCoreDescentBC

set_option maxSynthPendingDepth 3

/-!
# The `q`-th root fields `F(X^{1/q})` inside an algebraic closure of `F(X)`

Let `F` be a perfect field of exponential characteristic `p`, `𝔽 = F(X) = Frac F[X]` and `K̄` an
algebraic closure of `𝔽`.  For `n : ℕ` choose `zⁿᵢ ∈ K̄` with `(zⁿᵢ)^{pⁿ} = Xᵢ`.  The set
`Eₙ = {w ∈ K̄ | w^{pⁿ} ∈ 𝔽}` is an intermediate field (`KLOS.rootField`); since `F` is perfect,
every `w ∈ Eₙ` is `a(zⁿ)/b(zⁿ)` with `a, b ∈ F[X]` (`KLOS.rootField_generated`), and `zⁿ` is
algebraically independent over `F`.  The perfect closure of `𝔽` in `K̄` is the union of the `Eₙ`.
-/

@[expose] public noncomputable section

universe u

namespace KLOS

open scoped TensorProduct
open MvPolynomial

/-- `(a(z))^{pⁿ} = (Frobⁿ a)(z^{pⁿ})`. -/
theorem aeval_pow_expChar_pow {F K : Type*} [Field F] [CommRing K] [Algebra F K] {ι : Type*}
    (p : ℕ) [ExpChar F p] [ExpChar K p] (n : ℕ) (z : ι → K) (a : MvPolynomial ι F) :
    aeval z a ^ p ^ n = aeval (fun i => z i ^ p ^ n) (map (iterateFrobenius F p n) a) := by
  induction a using MvPolynomial.induction_on with
  | C c => rw [aeval_C, map_C, aeval_C, iterateFrobenius_def, map_pow]
  | add a b ha hb => rw [map_add, add_pow_expChar_pow, ha, hb, map_add, map_add]
  | mul_X a i ha => rw [map_mul, mul_pow, ha]; simp

variable {F : Type u} [Field F] {ι : Type}

local notation "𝔽" => FractionRing (MvPolynomial ι F)
local notation "K̄" => AlgebraicClosure (FractionRing (MvPolynomial ι F))

/-- The image of `Xᵢ` in `K̄`. -/
def genX (i : ι) : K̄ := algebraMap 𝔽 K̄ (algebraMap (MvPolynomial ι F) 𝔽 (X i))

theorem aeval_genX (a : MvPolynomial ι F) :
    aeval (genX (F := F)) a = algebraMap 𝔽 K̄ (algebraMap (MvPolynomial ι F) 𝔽 a) := by
  induction a using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, IsScalarTower.algebraMap_apply F 𝔽 K̄,
      IsScalarTower.algebraMap_apply F (MvPolynomial ι F) 𝔽, MvPolynomial.algebraMap_eq]
  | add a b ha hb => simp [ha, hb]
  | mul_X a i ha => simp [ha, genX]

theorem algebraicIndependent_genX : AlgebraicIndependent F (genX (F := F) (ι := ι)) := by
  intro a b h
  simp only [aeval_genX] at h
  exact IsFractionRing.injective (MvPolynomial ι F) 𝔽 ((algebraMap 𝔽 K̄).injective h)

variable (p : ℕ) [ExpChar F p]

theorem expChar_algebraicClosure : ExpChar K̄ p :=
  expChar_of_injective_algebraMap (algebraMap F K̄).injective p

/-- A chosen `pⁿ`-th root of `Xᵢ` in `K̄`. -/
def rootX (n : ℕ) (i : ι) : K̄ :=
  Classical.choose (IsAlgClosed.exists_pow_nat_eq (genX (F := F) i) (pow_pos (expChar_pos F p) n))

theorem rootX_pow (n : ℕ) (i : ι) : rootX p n i ^ p ^ n = genX (F := F) i :=
  Classical.choose_spec
    (IsAlgClosed.exists_pow_nat_eq (genX (F := F) i) (pow_pos (expChar_pos F p) n))

theorem rootX_pow_fun (n : ℕ) : (fun i => rootX (F := F) (ι := ι) p n i ^ p ^ n) = genX :=
  funext (rootX_pow p n)

theorem algebraicIndependent_rootX (n : ℕ) :
    AlgebraicIndependent F (rootX (F := F) (ι := ι) p n) := by
  have := expChar_algebraicClosure (F := F) (ι := ι) p
  intro a b h
  have h' := congrArg (· ^ p ^ n) h
  simp only [aeval_pow_expChar_pow p n, rootX_pow_fun] at h'
  exact MvPolynomial.map_injective _ (iterateFrobenius_inj F p n) (algebraicIndependent_genX h')

/-- `Eₙ = {w ∈ K̄ | w^{pⁿ} ∈ 𝔽}`. -/
def rootField (n : ℕ) : IntermediateField 𝔽 K̄ where
  carrier := {w | w ^ p ^ n ∈ (algebraMap 𝔽 K̄).range}
  mul_mem' := by
    rintro a b ⟨y, hy⟩ ⟨y', hy'⟩
    exact ⟨y * y', by rw [map_mul, hy, hy', mul_pow]⟩
  add_mem' := by
    have := expChar_algebraicClosure (F := F) (ι := ι) p
    rintro a b ⟨y, hy⟩ ⟨y', hy'⟩
    exact ⟨y + y', by rw [map_add, hy, hy', add_pow_expChar_pow]⟩
  algebraMap_mem' y := ⟨y ^ p ^ n, by simp⟩
  inv_mem' := by
    rintro a ⟨y, hy⟩
    exact ⟨y⁻¹, by rw [map_inv₀, hy, inv_pow]⟩

theorem mem_rootField {n : ℕ} {w : K̄} :
    w ∈ rootField (F := F) (ι := ι) p n ↔ w ^ p ^ n ∈ (algebraMap 𝔽 K̄).range := Iff.rfl

/-- Since `F` is perfect, every `w ∈ K̄` with `w^{pⁿ} ∈ 𝔽` is `a(zⁿ)/b(zⁿ)`. -/
theorem exists_eq_div_rootX [PerfectRing F p] {n : ℕ} {w : K̄}
    (hw : w ^ p ^ n ∈ (algebraMap 𝔽 K̄).range) :
    ∃ a b : MvPolynomial ι F, b ≠ 0 ∧ w * aeval (rootX p n) b = aeval (rootX p n) a := by
  have := expChar_algebraicClosure (F := F) (ι := ι) p
  obtain ⟨y, hy⟩ := hw
  obtain ⟨⟨a₀, ⟨b₀, hb₀⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (MvPolynomial ι F)) y
  set σ := iterateFrobeniusEquiv F p n
  have hσ : ∀ c : MvPolynomial ι F, map (iterateFrobenius F p n) (map σ.symm.toRingHom c) = c := by
    intro c
    rw [MvPolynomial.map_map]
    convert MvPolynomial.map_id c
    ext x
    simp [σ, ← coe_iterateFrobeniusEquiv]
  refine ⟨map σ.symm.toRingHom a₀, map σ.symm.toRingHom b₀, ?_, ?_⟩
  · intro h0
    have := hσ b₀
    rw [h0, map_zero] at this
    exact nonZeroDivisors.ne_zero hb₀ this.symm
  · apply iterateFrobenius_inj K̄ p n
    simp only [iterateFrobenius_def, mul_pow, aeval_pow_expChar_pow p n, rootX_pow_fun, hσ,
      aeval_genX, ← hy, ← map_mul]
    congr 1
    exact IsLocalization.mk'_spec 𝔽 a₀ ⟨b₀, hb₀⟩

end KLOS

end
