module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2a.RedComm
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2b.Core
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2b.QuadMain
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2b.Centre
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.OrbitDefs

/-!
# O2b: types of field centres and the three-orbit statements

BLUEPRINT-MSForms.md §3, node O2b (centre a field `Z ≅ F_{q^e}`; `ctr2b_orbits_sesq`,
`ctr2b_orbits_quad`).  A centre `C ∈ ctr2b P` is a finite field `E ≅ F_{q^e}` with
`e = dim_K C ≤ n`.  Its *type* is the pair `(e, [C is self-adjoint for B])`; the adjoint involution
of `B` restricts to `C` as a field automorphism of order `≤ 2`, which is the identity or the
(unique) involution of the cyclic group `Gal(C/F_p)`, so the type determines it up to isomorphism.
For fixed type, `B = Tr_{E/K} ∘ h` for an `E`-form `h` (sesquilinear / hermitian / alternating /
symmetric), and the classification of such forms over finite fields (`FormsWitt`) gives: among any
three members of the same type, two are conjugate under the isometry group.

## Main definitions
* `SelfAdjAlg B C`: every element of `C` is self-adjoint for `B`.
* `typeOf B C`: the numerical type `2 · dim_K C + [C self-adjoint]`.

## Main results
* `ctr2b_finrank_le`: a centre in `ctr2b P` has `K`-dimension at most `|ι|`.
* `ctr2b_three_sesq`, `ctr2b_three_quad`: among three centres of the same type, two are conjugate
  under `isomGL B` (resp. `isomQ Q`).
* `typeOf_eq`, `typeOf_lt`: the type function separates dimension and self-adjointness, and takes
  fewer than `2 (|ι| + 1)` values; with `algOrbitBound_of_three` this yields the orbit bounds.

Literature: Aschbacher, Invent. Math. 76 (1984); Kleidman–Liebeck, Ch. 4 (the field-extension
family `𝒞₃`); Nikolov–Segal, Ann. of Math. 165 (2007) (arXiv 1102.3037).  Finite fields: Lidl–Niederreiter,
*Finite Fields*, Ch. 2 (trace form), Wedderburn's little theorem.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K] [Fintype K]

/-- Every element of `C` is self-adjoint for `B`. -/
def SelfAdjAlg {σ : K →+* K} (B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K)
    (C : Subalgebra K (Matrix ι ι K)) : Prop :=
  ∀ X ∈ C, ∀ u v, B (X *ᵥ u) v = B u (X *ᵥ v)

/-- **Sub-lemma A1 (algebra).**  A centre in `ctr2b P` is a field acting faithfully on `V` through
a one-dimensional-over-itself action, hence has `K`-dimension `≤ n`.
Proof: `Z = commCenter H` is a commutative reduced algebra (`commCenter_isRedComm`) without
nontrivial idempotents, hence a finite field (Artinian reduced local); `X ↦ X v` is injective for
`v ≠ 0`. -/
theorem ctr2b_finrank_le (P : Subgroup (GL ι K)) {C : Subalgebra K (Matrix ι ι K)}
    (hC : C ∈ ctr2b P) : Module.finrank K C ≤ Fintype.card ι := by
  classical
  obtain ⟨H, -, hss, hno, hns, rfl⟩ := hC
  obtain ⟨hcomm, hred⟩ := commCenter_isRedComm hss
  set Z := commCenter H
  -- some power of a matrix is idempotent
  have hidem : ∀ X : Matrix ι ι K, ∃ k, 0 < k ∧ X ^ k * X ^ k = X ^ k := by
    intro X
    obtain ⟨m, n, hmn, h⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => X ^ n)
    wlog hlt : m < n generalizing m n
    · exact this n m hmn.symm h.symm (lt_of_le_of_ne (not_lt.1 hlt) hmn.symm)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have key : ∀ j, X ^ (m + j * (d + 1)) = X ^ m := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        calc X ^ (m + (j + 1) * (d + 1)) = X ^ (j * (d + 1)) * X ^ (m + d + 1) := by
              rw [← pow_add]; congr 1; ring
          _ = X ^ (j * (d + 1)) * X ^ m := by rw [← h]
          _ = X ^ m := by rw [← pow_add, add_comm, ih]
    have key2 : ∀ a, m ≤ a → ∀ j, X ^ (a + j * (d + 1)) = X ^ a := by
      intro a ha j
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le ha
      have e : m + c + j * (d + 1) = c + (m + j * (d + 1)) := by ring
      rw [e, pow_add, key, ← pow_add, add_comm]
    refine ⟨(m + 1) * (d + 1), by positivity, ?_⟩
    rw [← pow_add]
    exact key2 _ (by nlinarith) (m + 1)
  have hunit : ∀ X ∈ Z, X ≠ 0 → ∃ Y ∈ Z, X * Y = 1 := by
    intro X hX hX0
    obtain ⟨k, hk, hkk⟩ := hidem X
    have hkZ : X ^ k ∈ Z := Subalgebra.pow_mem _ hX k
    have : ¬ (X ^ k ≠ 0 ∧ X ^ k ≠ 1) := fun h => hno ⟨X ^ k, hkZ, hkk, h.1, h.2⟩
    have h0 : X ^ k ≠ 0 := fun h => hX0 (hred X hX k h)
    have h1 : X ^ k = 1 := by tauto
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    exact ⟨X ^ k', Subalgebra.pow_mem _ hX _, by rw [← pow_succ']; exact h1⟩
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hns fun X _ => ⟨0, Subsingleton.elim _ _⟩
  obtain ⟨i⟩ := hne
  let f : Z →ₗ[K] (ι → K) :=
    { toFun := fun X => (X : Matrix ι ι K) *ᵥ (Pi.single i (1 : K) : ι → K)
      map_add' := fun X Y => by simp only [Subalgebra.coe_add, Matrix.add_mulVec]
      map_smul' := fun c X => by simp only [Subalgebra.coe_smul, Matrix.smul_mulVec, RingHom.id_apply] }
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro X hX
    by_contra hX0
    have hX0' : (X : Matrix ι ι K) ≠ 0 := fun h => hX0 (Subtype.ext h)
    obtain ⟨Y, hY, hXY⟩ := hunit X X.2 hX0'
    have h1 : (X : Matrix ι ι K) *ᵥ (Pi.single i (1 : K) : ι → K) = 0 := hX
    have : (Pi.single i (1 : K) : ι → K) = 0 := by
      calc (Pi.single i (1 : K) : ι → K) = ((Y * X : Matrix ι ι K)) *ᵥ (Pi.single i (1 : K) : ι → K) := by
            rw [hcomm Y hY X X.2, hXY, Matrix.one_mulVec]
        _ = 0 := by rw [← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero]
    have := congrFun this i
    simp at this
  simpa using LinearMap.finrank_le_finrank_of_injective hinj

/-- **Sub-lemma A2 (sesquilinear kind).**  Among three members of `ctr2b (isomGL B)` of the same
`K`-dimension and the same self-adjointness, two are conjugate under `isomGL B`.  Route: field
isomorphism intertwining the adjoint involutions + Skolem–Noether in `GL` (`V` is an `E`-space of
dimension `n/e` either way) transports to a second form `Tr∘h'`; then `h, h'` are
alternating (1 class), hermitian (1 class, `hermitian_equiv`) or symmetric (2 classes,
`symmetric_two_classes`, char 2: `symmetric_two_classes_char2`).  Generalises
`FieldExtForms.exists_intertwine` (self-adjoint, odd char, symmetric) to the adjoint twist. -/
theorem ctr2b_three_sesq {σ : K →+* K} {B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K}
    (hB : IsAltOrHerm σ B) (hnd : KeyThm.T1.ClassNum.NondegOn B ⊤)
    {C₁ C₂ C₃ : Subalgebra K (Matrix ι ι K)} (h₁ : C₁ ∈ ctr2b (isomGL B))
    (h₂ : C₂ ∈ ctr2b (isomGL B)) (h₃ : C₃ ∈ ctr2b (isomGL B))
    (hd₁ : Module.finrank K C₁ = Module.finrank K C₂)
    (hd₂ : Module.finrank K C₂ = Module.finrank K C₃)
    (hs₁ : SelfAdjAlg B C₁ ↔ SelfAdjAlg B C₂) (hs₂ : SelfAdjAlg B C₂ ↔ SelfAdjAlg B C₃) :
    GConj (isomGL B) C₁ C₂ ∨ GConj (isomGL B) C₁ C₃ ∨ GConj (isomGL B) C₂ C₃ := by
  exact Or.inl (ctr2b_conj hB hnd h₁ h₂ hd₁ hs₁)

/-- **Sub-lemma A3 (quadratic kind).**  As A2 for `isomQ Q` (the form is `polarBilin Q`);
additionally in characteristic 2 one needs `Q` itself to be (the trace of) an `E`-quadratic form
(`quadratic_two_classes`, `witt_extension_quad_char_two`). -/
theorem ctr2b_three_quad (Q : QuadraticForm K (ι → K))
    (hnd : (QuadraticMap.polarBilin Q).Nondegenerate)
    {C₁ C₂ C₃ : Subalgebra K (Matrix ι ι K)} (h₁ : C₁ ∈ ctr2b (isomQ Q))
    (h₂ : C₂ ∈ ctr2b (isomQ Q)) (h₃ : C₃ ∈ ctr2b (isomQ Q))
    (hd₁ : Module.finrank K C₁ = Module.finrank K C₂)
    (hd₂ : Module.finrank K C₂ = Module.finrank K C₃)
    (hs₁ : SelfAdjAlg (σ := RingHom.id K) (QuadraticMap.polarBilin Q) C₁ ↔
      SelfAdjAlg (σ := RingHom.id K) (QuadraticMap.polarBilin Q) C₂)
    (hs₂ : SelfAdjAlg (σ := RingHom.id K) (QuadraticMap.polarBilin Q) C₂ ↔
      SelfAdjAlg (σ := RingHom.id K) (QuadraticMap.polarBilin Q) C₃) :
    GConj (isomQ Q) C₁ C₂ ∨ GConj (isomQ Q) C₁ C₃ ∨ GConj (isomQ Q) C₂ C₃ := by
  exact ctr2b_three_quad_main Q hnd h₁ h₂ h₃ hd₁ hd₂ hs₁ hs₂

/-- The type function: dimension and self-adjointness. -/
noncomputable def typeOf {σ : K →+* K} (B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K)
    (C : Subalgebra K (Matrix ι ι K)) : ℕ :=
  Module.finrank K C * 2 + (by classical exact if SelfAdjAlg B C then 1 else 0)

/-- The type determines the `K`-dimension and the self-adjointness of a subalgebra: `typeOf B C =
typeOf B D` implies `dim_K C = dim_K D` and `SelfAdjAlg B C ↔ SelfAdjAlg B D`. -/
theorem typeOf_eq {σ : K →+* K} {B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K}
    {C D : Subalgebra K (Matrix ι ι K)} (h : typeOf B C = typeOf B D) :
    Module.finrank K C = Module.finrank K D ∧ (SelfAdjAlg B C ↔ SelfAdjAlg B D) := by
  classical
  unfold typeOf at h
  by_cases h1 : SelfAdjAlg B C <;> by_cases h2 : SelfAdjAlg B D <;> simp [h1, h2] at h ⊢ <;> omega

/-- If `dim_K C ≤ |ι|` then `typeOf B C < 2 (|ι| + 1)`, so there are only boundedly many types. -/
theorem typeOf_lt {σ : K →+* K} (B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K)
    (C : Subalgebra K (Matrix ι ι K)) (h : Module.finrank K C ≤ Fintype.card ι) :
    typeOf B C < 2 * (Fintype.card ι + 1) := by
  classical
  unfold typeOf
  split_ifs <;> omega

end NikolovSegal.MS.Forms
