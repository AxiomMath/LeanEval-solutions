module

public import LeanEval.Ore.Lie.GLNielsen.KrylovCyc

/-!
# Cyclicity from a Krylov-type recurrence, main statement
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Matrix Polynomial CFSG.LeanEval.Ore.GLCore

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `E^j κ_0 - κ_j` lies in the span of the earlier `κ_s`. -/
theorem krylov_flag (E : Matrix ι ι K) (n : ℕ) (hn : 0 < n) (κ : ℕ → ι → K) (ρ : ℕ → K)
    (hrec : ∀ t, t < n → E *ᵥ κ t = κ (t + 1) + ρ t • κ 0) :
    ∀ j, j < n → (E ^ j) *ᵥ κ 0 - κ j ∈
      Submodule.span K (Set.image (fun t : Fin n => κ t) {t | t.val < j}) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have hj' : j < n := by omega
    set W : ℕ → Submodule K (ι → K) := fun i =>
      Submodule.span K (Set.image (fun t : Fin n => κ t) {t | t.val < i}) with hW
    have hκ : ∀ s, s < j + 1 → κ s ∈ W (j + 1) := fun s hs =>
      Submodule.subset_span ⟨⟨s, by omega⟩, hs, rfl⟩
    have hmono : W j ≤ W (j + 1) :=
      Submodule.span_mono (Set.image_mono fun t ht => by simp only [Set.mem_setOf_eq] at ht ⊢; omega)
    have hE : ∀ w ∈ W j, E *ᵥ w ∈ W (j + 1) := by
      intro w hw
      refine Submodule.span_induction (p := fun w _ => E *ᵥ w ∈ W (j + 1)) ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨t, ht, rfl⟩
        have ht' : t.val < j := ht
        have := hrec t.val t.2
        simp only at this ⊢
        rw [this]
        exact (W (j + 1)).add_mem (hκ _ (by omega)) ((W (j + 1)).smul_mem _ (hκ 0 (by omega)))
      · simp
      · intro x y _ _ hx hy; rw [Matrix.mulVec_add]; exact (W (j + 1)).add_mem hx hy
      · intro a x _ hx; rw [Matrix.mulVec_smul]; exact (W (j + 1)).smul_mem _ hx
    have h1 := ih hj'
    have h2 : (E ^ (j + 1)) *ᵥ κ 0 - κ (j + 1) =
        E *ᵥ ((E ^ j) *ᵥ κ 0 - κ j) + ρ j • κ 0 := by
      have := hrec j hj'
      rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec_sub, this]; abel
    rw [h2]
    exact (W (j + 1)).add_mem (hE _ h1) ((W (j + 1)).smul_mem _ (hκ 0 (by omega)))


theorem aeval_mulVec_zero (E : Matrix ι ι K) (n : ℕ) (hn : 0 < n) (κ : ℕ → ι → K) (ρ : ℕ → K)
    (hrec : ∀ t, t < n → E *ᵥ κ t = κ (t + 1) + ρ t • κ 0) (hlast : κ n = 0) :
    aeval E (recPoly n ρ) *ᵥ κ 0 = 0 := by
  have := krylov_eq E κ ρ n hrec n le_rfl
  rw [hlast] at this
  rw [aeval_recPoly, Matrix.sub_mulVec, Matrix.sum_mulVec]
  simp only [Matrix.smul_mulVec]
  rw [this]


theorem aeval_recPoly_eq_zero (E : Matrix ι ι K) (n : ℕ) (hn : 0 < n) (hcard : Fintype.card ι = n)
    (κ : ℕ → ι → K) (ρ : ℕ → K)
    (hrec : ∀ t, t < n → E *ᵥ κ t = κ (t + 1) + ρ t • κ 0) (hlast : κ n = 0)
    (hli : LinearIndependent K (fun t : Fin n => κ t)) : aeval E (recPoly n ρ) = 0 := by
  haveI : NeZero n := ⟨by omega⟩
  set g := recPoly n ρ with hg
  have h0 := aeval_mulVec_zero E n hn κ ρ hrec hlast
  have hcomm : ∀ i : ℕ, aeval E g *ᵥ ((E ^ i) *ᵥ κ 0) = 0 := by
    intro i
    have h1 : aeval E (g * X ^ i) = aeval E g * E ^ i := by simp
    have h2 : aeval E (X ^ i * g) = E ^ i * aeval E g := by simp
    have h3 : aeval E g * E ^ i = E ^ i * aeval E g := by rw [← h1, ← h2, mul_comm]
    rw [Matrix.mulVec_mulVec, h3, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  have hκ : ∀ t : Fin n, aeval E g *ᵥ κ t = 0 := by
    intro t
    rw [krylov_eq E κ ρ n hrec t t.2.le, Matrix.mulVec_sub, Matrix.mulVec_sum, hcomm]
    simp [Matrix.mulVec_smul, hcomm]
  have hspan : Submodule.span K (Set.range fun t : Fin n => κ t) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank (by simp [hcard])
  have hlin : Matrix.mulVecLin (aeval E g) = 0 :=
    LinearMap.ext_on_range hspan fun t => by simpa using hκ t
  have hall : ∀ x, aeval E g *ᵥ x = 0 := fun x => by
    simpa using congrArg (fun f => f x) hlin
  exact Matrix.ext fun i j => by
    have := congrFun (hall (Pi.single j 1)) i
    simpa [Matrix.mulVec_single_one] using this

end CFSG.LeanEval.Ore.GLNielsen
