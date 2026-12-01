module

public import LeanEval.NikolovSegal.Inputs.Quasisimple.Width.Om.Shape
public import LeanEval.NikolovSegal.Inputs.Quasisimple.Width.Om.Singer

/-!
# The unipotent radicals are single commutators (node `wOm-radical`)

`dMat a = diag(a, 1_κ, (aᵀ)⁻¹)`.  If `a` satisfies the Singer properties (P1),(P2) then no
nontrivial
`u ∈ R⁺` commutes with `dMat a` (conjugation by `dMat a` acts on the blocks `(X,V₀),(V₀,Y),(X,Y)` of
`u - 1` by `Ñ ↦ aÑ`, `N ↦ N aᵀ`, `T ↦ a T aᵀ`).  Since `R⁺` is a finite group on which
conjugation by `ℓ = dMat a` has trivial fixed points, `r' ↦ ℓ r' ℓ⁻¹ r'⁻¹` is injective hence
surjective:
every `r ∈ R⁺` is `[ℓ, r']`.  Same for `R⁻` with `dMat c`, `c = aᵀ`.
-/

public section

namespace NikolovSegal.Quasisimple.Width.Om

open Matrix

variable {K : Type} [Field K] {m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The Levi element `diag(a, 1, (aᵀ)⁻¹)`. -/
@[expose] def dMat (m : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ] (a : GL (Fin m) K) :
    GL (OI m κ) K :=
  ⟨fromBlocks (fromBlocks (a : Matrix (Fin m) (Fin m) K) 0 0 1) 0 0
      (((a⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ),
   fromBlocks (fromBlocks ((a⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) 0 0 1) 0 0
      ((a : Matrix (Fin m) (Fin m) K)ᵀ),
   by
     have h1 : (a : Matrix (Fin m) (Fin m) K) * ((a⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) =
       1 :=
       Units.mul_inv a
     have h2 : ((a⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ *
       (a : Matrix (Fin m) (Fin m) K)ᵀ = 1 := by
       rw [← transpose_mul, h1, transpose_one]
     generalize ((a⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = b at *
     generalize (a : Matrix (Fin m) (Fin m) K) = c at *
     simp [fromBlocks_multiply, h1, h2, fromBlocks_one],
   by
     have h1 : ((a⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * (a : Matrix (Fin m) (Fin m) K) =
       1 :=
       Units.inv_mul a
     have h2 : (a : Matrix (Fin m) (Fin m) K)ᵀ * ((a⁻¹ : GL (Fin m) K) :
       Matrix (Fin m) (Fin m) K)ᵀ = 1 := by
       rw [← transpose_mul, h1, transpose_one]
     generalize ((a⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = b at *
     generalize (a : Matrix (Fin m) (Fin m) K) = c at *
     simp [fromBlocks_multiply, h1, h2, fromBlocks_one]⟩

theorem dMat_val (a : GL (Fin m) K) : ((dMat m κ a : GL (OI m κ) K) : Matrix (OI m κ) (OI m κ) K) =
    fromBlocks (fromBlocks (a : Matrix (Fin m) (Fin m) K) 0 0 1) 0 0
      (((a⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ) := rfl

theorem dMat_mul (a b : GL (Fin m) K) : dMat m κ (a * b) = dMat m κ a * dMat m κ b := by
  apply Units.ext
  rw [Units.val_mul, dMat_val, dMat_val, dMat_val]
  simp [fromBlocks_multiply, _root_.mul_inv_rev, transpose_mul]

theorem dMat_one : dMat m κ (1 : GL (Fin m) K) = 1 := by
  apply Units.ext
  rw [dMat_val]
  simp [fromBlocks_one]

theorem dMat_mulVec_x (a : GL (Fin m) K) (v : OI m κ → K) :
    vx ((dMat m κ a : Matrix (OI m κ) (OI m κ) K) *ᵥ v) = (a : Matrix (Fin m) (Fin m) K) *ᵥ vx v :=
      by
  funext i
  simp [vx, mulVec, dotProduct, Fintype.sum_sum_type, dMat, fromBlocks]

theorem dMat_mulVec_z (a : GL (Fin m) K) (v : OI m κ → K) :
    vz ((dMat m κ a : Matrix (OI m κ) (OI m κ) K) *ᵥ v) = vz v := by
  funext i
  simp [vz, mulVec, dotProduct, Fintype.sum_sum_type, dMat, fromBlocks, one_apply]

theorem dMat_mulVec_y (a : GL (Fin m) K) (v : OI m κ → K) :
    vy ((dMat m κ a : Matrix (OI m κ) (OI m κ) K) *ᵥ v) =
      (((a⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ) *ᵥ vy v := by
  funext i
  simp [vy, mulVec, dotProduct, Fintype.sum_sum_type, dMat, fromBlocks]

theorem dMat_mem_Lg (M₀ : Matrix κ κ K) (a : GL (Fin m) K) : dMat m κ a ∈ Lg m M₀ := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro v
    simp only [Qf, dMat_mulVec_x, dMat_mulVec_y, dMat_mulVec_z]
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
    rw [show ((a⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * (a : Matrix (Fin m) (Fin m) K) =
      1 from
      Units.inv_mul a, Matrix.one_mulVec]
  · intro i j h
    rcases i with (i | i) | i <;> rcases j with (j | j) | j <;> simp [dMat, rk, fromBlocks] at h ⊢
  · intro i j h
    rcases i with (i | i) | i <;> rcases j with (j | j) | j <;>
      simp [dMat, rkd, rk, fromBlocks] at h ⊢

theorem dMat_inv (a : GL (Fin m) K) : (dMat m κ a)⁻¹ = dMat m κ a⁻¹ := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← dMat_mul, mul_inv_cancel, dMat_one]

/-- (node `wOm-radical`) No nontrivial element of `R⁺` commutes with `dMat a` (Singer `a`). -/
theorem om_centralizer_Rp (M₀ : Matrix κ κ K) {a : GL (Fin m) K}
    (h1 : ∀ S : Matrix (Fin m) (Fin m) K,
      (a : Matrix (Fin m) (Fin m) K) * S * (a : Matrix (Fin m) (Fin m) K)ᵀ = S → S = 0)
    (h2 : ∀ x : Fin m → K, (a : Matrix (Fin m) (Fin m) K) *ᵥ x = x → x = 0)
    {u : GL (OI m κ) K} (hu : u ∈ Rp m M₀) (hc : dMat m κ a * u = u * dMat m κ a) : u = 1 := by
  have hU := hu.2
  have hE : ∀ i j, ((dMat m κ a : Matrix (OI m κ) (OI m κ) K) *
    (u : Matrix (OI m κ) (OI m κ) K)) i j =
      ((u : Matrix (OI m κ) (OI m κ) K) * (dMat m κ a : Matrix (OI m κ) (OI m κ) K)) i j := by
    intro i j
    have := congrArg (fun g : GL (OI m κ) K => (g : Matrix (OI m κ) (OI m κ) K) i j) hc
    simpa only [Units.val_mul] using this
  have ha' : ((a⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * (a : Matrix (Fin m) (Fin m) K) =
    1 :=
    Units.inv_mul a
  have ha'' : (a : Matrix (Fin m) (Fin m) K) * ((a⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) =
    1 :=
    Units.mul_inv a
  -- the three free blocks
  have hxz : ∀ k i, (u : Matrix (OI m κ) (OI m κ) K) (.inl (.inl i)) (.inl (.inr k)) = 0 := by
    intro k
    have : (a : Matrix (Fin m) (Fin m) K) *ᵥ (fun i =>
      (u : Matrix (OI m κ) (OI m κ) K) (.inl (.inl i)) (.inl (.inr k)))
        = fun i => (u : Matrix (OI m κ) (OI m κ) K) (.inl (.inl i)) (.inl (.inr k)) := by
      funext i
      have := hE (.inl (.inl i)) (.inl (.inr k))
      simpa [Matrix.mul_apply, Fintype.sum_sum_type, dMat, fromBlocks, mulVec, dotProduct,
        one_apply] using this
    intro i
    exact congrFun (h2 _ this) i
  have hzy : ∀ k j, (u : Matrix (OI m κ) (OI m κ) K) (.inl (.inr k)) (.inr j) = 0 := by
    intro k
    have : (a : Matrix (Fin m) (Fin m) K) *ᵥ (fun j =>
      (u : Matrix (OI m κ) (OI m κ) K) (.inl (.inr k)) (.inr j))
        = fun j => (u : Matrix (OI m κ) (OI m κ) K) (.inl (.inr k)) (.inr j) := by
      have e : (fun j => (u : Matrix (OI m κ) (OI m κ) K) (.inl (.inr k)) (.inr j)) ᵥ*
          (((a⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ) =
          (fun j => (u : Matrix (OI m κ) (OI m κ) K) (.inl (.inr k)) (.inr j)) := by
        funext j
        have := hE (.inl (.inr k)) (.inr j)
        simpa [Matrix.mul_apply, Fintype.sum_sum_type, dMat, fromBlocks, vecMul, dotProduct,
          one_apply, mul_comm] using this.symm
      rw [Matrix.vecMul_transpose] at e
      calc (a : Matrix (Fin m) (Fin m) K) *ᵥ _ = (a : Matrix (Fin m) (Fin m) K) *ᵥ
            (((a⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *ᵥ
              (fun j => (u : Matrix (OI m κ) (OI m κ) K) (.inl (.inr k)) (.inr j))) := by rw [e]
        _ = _ := by rw [Matrix.mulVec_mulVec, ha'', Matrix.one_mulVec]
    intro j
    exact congrFun (h2 _ this) j
  have hxy : ∀ i j, (u : Matrix (OI m κ) (OI m κ) K) (.inl (.inl i)) (.inr j) = 0 := by
    have : ∀ S : Matrix (Fin m) (Fin m) K, S = Matrix.of (fun i j =>
      (u : Matrix (OI m κ) (OI m κ) K) (.inl (.inl i)) (.inr j)) → S = 0 := by
      intro S hS
      apply h1
      have e : (a : Matrix (Fin m) (Fin m) K) * S =
          S * (((a⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ) := by
        ext i j
        have := hE (.inl (.inl i)) (.inr j)
        subst hS
        simpa [Matrix.mul_apply, Fintype.sum_sum_type, dMat, fromBlocks, one_apply] using this
      rw [e, Matrix.mul_assoc, ← transpose_mul, ha'', transpose_one, mul_one]
    intro i j
    have := this _ rfl
    exact congrFun (congrFun this i) j
  apply Units.ext
  ext i j
  by_cases hij : rk j ≤ rk i
  · rw [hU i j hij]; rfl
  · push Not at hij
    rcases i with (i | i) | i <;> rcases j with (j | j) | j <;> simp [rk] at hij <;>
      simp_all [hxz, hzy, hxy]

/-- (node `wOm-radical`) Same for `R⁻`, with the transposed Singer properties. -/
theorem om_centralizer_Rm (M₀ : Matrix κ κ K) {c : GL (Fin m) K}
    (h1 : ∀ S : Matrix (Fin m) (Fin m) K,
      (c : Matrix (Fin m) (Fin m) K)ᵀ * S * (c : Matrix (Fin m) (Fin m) K) = S → S = 0)
    (h2 : ∀ x : Fin m → K, (c : Matrix (Fin m) (Fin m) K)ᵀ *ᵥ x = x → x = 0)
    {u : GL (OI m κ) K} (hu : u ∈ Rm m M₀) (hc : dMat m κ c * u = u * dMat m κ c) : u = 1 := by
  have hU := hu.2
  have hE : ∀ i j, ((dMat m κ c : Matrix (OI m κ) (OI m κ) K) *
    (u : Matrix (OI m κ) (OI m κ) K)) i j =
      ((u : Matrix (OI m κ) (OI m κ) K) * (dMat m κ c : Matrix (OI m κ) (OI m κ) K)) i j := by
    intro i j
    have := congrArg (fun g : GL (OI m κ) K => (g : Matrix (OI m κ) (OI m κ) K) i j) hc
    simpa only [Units.val_mul] using this
  have ha' : ((c⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * (c : Matrix (Fin m) (Fin m) K) =
    1 :=
    Units.inv_mul c
  have hzx : ∀ k i, (u : Matrix (OI m κ) (OI m κ) K) (.inl (.inr k)) (.inl (.inl i)) = 0 := by
    intro k
    have : (c : Matrix (Fin m) (Fin m) K)ᵀ *ᵥ (fun i =>
      (u : Matrix (OI m κ) (OI m κ) K) (.inl (.inr k)) (.inl (.inl i)))
        = fun i => (u : Matrix (OI m κ) (OI m κ) K) (.inl (.inr k)) (.inl (.inl i)) := by
      funext i
      have := hE (.inl (.inr k)) (.inl (.inl i))
      simpa [Matrix.mul_apply, Fintype.sum_sum_type, dMat, fromBlocks, mulVec, dotProduct,
        one_apply, mul_comm] using this.symm
    intro i
    exact congrFun (h2 _ this) i
  have hyz : ∀ j k, (u : Matrix (OI m κ) (OI m κ) K) (.inr j) (.inl (.inr k)) = 0 := by
    intro j k
    have e : (((c⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ) *ᵥ
          (fun j => (u : Matrix (OI m κ) (OI m κ) K) (.inr j) (.inl (.inr k))) =
          (fun j => (u : Matrix (OI m κ) (OI m κ) K) (.inr j) (.inl (.inr k))) := by
      funext j
      have := hE (.inr j) (.inl (.inr k))
      simpa [Matrix.mul_apply, Fintype.sum_sum_type, dMat, fromBlocks, mulVec, dotProduct,
        one_apply] using this
    have : (c : Matrix (Fin m) (Fin m) K)ᵀ *ᵥ
          (fun j => (u : Matrix (OI m κ) (OI m κ) K) (.inr j) (.inl (.inr k))) =
          (fun j => (u : Matrix (OI m κ) (OI m κ) K) (.inr j) (.inl (.inr k))) := by
      calc _ = (c : Matrix (Fin m) (Fin m) K)ᵀ *ᵥ (((c⁻¹ : GL (Fin m) K) :
        Matrix (Fin m) (Fin m) K)ᵀ *ᵥ
              (fun j => (u : Matrix (OI m κ) (OI m κ) K) (.inr j) (.inl (.inr k)))) := by rw [e]
        _ = _ := by rw [Matrix.mulVec_mulVec, ← transpose_mul, ha', transpose_one,
                      Matrix.one_mulVec]
    exact congrFun (h2 _ this) j
  have hyx : ∀ j i, (u : Matrix (OI m κ) (OI m κ) K) (.inr j) (.inl (.inl i)) = 0 := by
    have : ∀ S : Matrix (Fin m) (Fin m) K, S = Matrix.of (fun j i =>
      (u : Matrix (OI m κ) (OI m κ) K) (.inr j) (.inl (.inl i))) → S = 0 := by
      intro S hS
      apply h1
      have e : (((c⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ) * S = S *
        (c : Matrix (Fin m) (Fin m) K) := by
        ext j i
        have := hE (.inr j) (.inl (.inl i))
        subst hS
        simpa [Matrix.mul_apply, Fintype.sum_sum_type, dMat, fromBlocks, one_apply] using this
      rw [Matrix.mul_assoc, ← e, ← Matrix.mul_assoc, ← transpose_mul, ha', transpose_one,
        Matrix.one_mul]
    intro j i
    have := this _ rfl
    exact congrFun (congrFun this j) i
  apply Units.ext
  ext i j
  by_cases hij : rkd j ≤ rkd i
  · rw [hU i j hij]; rfl
  · push Not at hij
    rcases i with (i | i) | i <;> rcases j with (j | j) | j <;> simp [rkd, rk] at hij <;>
      simp_all [hzx, hyz, hyx]

/-- (node `wOm-radical`) finite-group argument: `r' ↦ ℓ r' ℓ⁻¹ r'⁻¹` is a bijection of a finite
group `R` normalised by `ℓ` with no nontrivial fixed points. -/
theorem commutator_surj_of_centralizer {G : Type*} [Group G] (R : Subgroup G) [Finite R] (l : G)
    (hn : ∀ r ∈ R, l * r * l⁻¹ ∈ R) (hc : ∀ r ∈ R, l * r = r * l → r = 1) :
    ∀ r ∈ R, ∃ r' ∈ R, r = l * r' * l⁻¹ * r'⁻¹ := by
  let f : R → R := fun r => ⟨l * r * l⁻¹ * (r : G)⁻¹, R.mul_mem (hn r r.2) (R.inv_mem r.2)⟩
  have hf : Function.Injective f := by
    intro r1 r2 h
    have h0 : l * r1 * l⁻¹ * (r1 : G)⁻¹ = l * r2 * l⁻¹ * (r2 : G)⁻¹ := congrArg Subtype.val h
    have h' : (r1 : G) * l⁻¹ * (r1 : G)⁻¹ = r2 * l⁻¹ * (r2 : G)⁻¹ := by
      apply mul_left_cancel (a := l)
      simpa [mul_assoc] using h0
    have h'' : ((r2 : G)⁻¹ * r1) * l⁻¹ = l⁻¹ * ((r2 : G)⁻¹ * r1) := by
      calc ((r2 : G)⁻¹ * r1) * l⁻¹ = (r2 : G)⁻¹ * ((r1 : G) * l⁻¹ * (r1 : G)⁻¹) * r1 := by group
        _ = (r2 : G)⁻¹ * (r2 * l⁻¹ * (r2 : G)⁻¹) * r1 := by rw [h']
        _ = _ := by group
    have hx : l * ((r2 : G)⁻¹ * r1) = ((r2 : G)⁻¹ * r1) * l := by
      calc l * ((r2 : G)⁻¹ * r1) = l * (((r2 : G)⁻¹ * r1) * l⁻¹) * l := by group
        _ = l * (l⁻¹ * ((r2 : G)⁻¹ * r1)) * l := by rw [h'']
        _ = _ := by group
    have h1 := hc _ (R.mul_mem (R.inv_mem r2.2) r1.2) hx
    apply Subtype.ext
    exact (inv_mul_eq_one.1 h1).symm
  intro r hr
  obtain ⟨r', hr'⟩ := (Finite.injective_iff_surjective.1 hf) ⟨r, hr⟩
  exact ⟨r', r'.2, (congrArg Subtype.val hr').symm⟩

theorem om_radical_plus [Finite K] (M₀ : Matrix κ κ K) {a : GL (Fin m) K}
    (h1 : ∀ S : Matrix (Fin m) (Fin m) K,
      (a : Matrix (Fin m) (Fin m) K) * S * (a : Matrix (Fin m) (Fin m) K)ᵀ = S → S = 0)
    (h2 : ∀ x : Fin m → K, (a : Matrix (Fin m) (Fin m) K) *ᵥ x = x → x = 0) :
    ∀ r ∈ Rp m M₀, ∃ r' ∈ Rp m M₀, r = dMat m κ a * r' * (dMat m κ a)⁻¹ * r'⁻¹ :=
  commutator_surj_of_centralizer (Rp m M₀) (dMat m κ a)
    (fun _ hr => Lg_conj_Rp M₀ (dMat_mem_Lg M₀ a) hr)
    (fun _ hr hc => om_centralizer_Rp M₀ h1 h2 hr hc)

theorem om_radical_minus [Finite K] (M₀ : Matrix κ κ K) {c : GL (Fin m) K}
    (h1 : ∀ S : Matrix (Fin m) (Fin m) K,
      (c : Matrix (Fin m) (Fin m) K)ᵀ * S * (c : Matrix (Fin m) (Fin m) K) = S → S = 0)
    (h2 : ∀ x : Fin m → K, (c : Matrix (Fin m) (Fin m) K)ᵀ *ᵥ x = x → x = 0) :
    ∀ r ∈ Rm m M₀, ∃ r' ∈ Rm m M₀, r = dMat m κ c * r' * (dMat m κ c)⁻¹ * r'⁻¹ :=
  commutator_surj_of_centralizer (Rm m M₀) (dMat m κ c)
    (fun _ hr => Lg_conj_Rm M₀ (dMat_mem_Lg M₀ c) hr)
    (fun _ hr hc => om_centralizer_Rm M₀ h1 h2 hr hc)

end NikolovSegal.Quasisimple.Width.Om
