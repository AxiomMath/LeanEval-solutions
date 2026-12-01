module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicLimitWeights
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicHigherDirectImageShriekLeray

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Leray degeneration with a single nonzero row, on towers (leaf L1.C2, algebra)

Pure tower algebra behind the degeneration of the Leray filtration when only the row `n = 1`
survives rationally.  Let `T n i` (the cohomology `Hⁱ_c(τ_{≥ n} -)`) and `G n i` (the graded pieces)
be towers of `ℤ_ℓ`-modules with the maps of the truncation long exact sequences
`G n i → T n i → T (n+1) i → G n (i+1) → T n (i+1)`, exact levelwise.  If the `G n` are levelwise
finite, `T n i = 0` for `i < n`, and the rational limits of `G n i` vanish for `n ≠ 1`, then
`G 1 i → T 1 i ← T 0 i` induce isomorphisms on rational limits.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v

namespace DirichletWeylBound.CharSum

open Stacks.EtaleCohomology

section Towers

variable {ℓ : ℕ} [Fact ℓ.Prime] [HasLimitsOfShape ℕᵒᵖ (ModuleCat.{v} ℤ_[ℓ])]

/-- The data of the truncation long exact sequences on towers. -/
structure LerayTruncData (ℓ : ℕ) [Fact ℓ.Prime] where
  T : ℤ → ℤ → (ℕᵒᵖ ⥤ ModuleCat.{v} ℤ_[ℓ])
  G : ℤ → ℤ → (ℕᵒᵖ ⥤ ModuleCat.{v} ℤ_[ℓ])
  a : ∀ n i, G n i ⟶ T n i
  c : ∀ n i, T n i ⟶ T (n + 1) i
  d : ∀ n i, T (n + 1) i ⟶ G n (i + 1)
  exact_ac : ∀ n i m, Function.Exact ((a n i).app m) ((c n i).app m)
  exact_cd : ∀ n i m, Function.Exact ((c n i).app m) ((d n i).app m)
  exact_da : ∀ n i m, Function.Exact ((d n i).app m) ((a n (i + 1)).app m)
  finite_G : ∀ n i m, 0 ≤ n → Finite ((G n i).obj m)
  isZero_T : ∀ n i m, i < n → IsZero ((T n i).obj m)

variable (D : LerayTruncData.{v} ℓ)

omit [HasLimitsOfShape ℕᵒᵖ (ModuleCat ℤ_[ℓ])] in
/-- `T n i` is levelwise finite for `n ≥ 0`. -/
theorem LerayTruncData.finite_T (n i : ℤ) (hn : 0 ≤ n) (m : ℕᵒᵖ) : Finite ((D.T n i).obj m) := by
  suffices H : ∀ k : ℕ, ∀ n : ℤ, 0 ≤ n → i + 1 - k ≤ n → Finite ((D.T n i).obj m) from
    H (i + 1 - n).toNat n hn (by omega)
  intro k
  induction k with
  | zero =>
    intro n hn h
    have : Subsingleton ((D.T n i).obj m) :=
      ModuleCat.subsingleton_of_isZero (D.isZero_T n i m (by omega))
    infer_instance
  | succ k ih =>
    intro n hn h
    by_cases h' : i + 1 - k ≤ n
    · exact ih n hn h'
    · have : Finite ((D.T (n + 1) i).obj m) := ih (n + 1) (by omega) (by omega)
      have : Finite ((D.G n i).obj m) := D.finite_G n i m hn
      let f : (D.T n i).obj m →+ (D.T (n + 1) i).obj m := ((D.c n i).app m).hom.toAddMonoidHom
      refine (AddMonoidHom.finite_iff_finite_ker_range f).2 ⟨?_, ?_⟩
      · have : (f.ker : Set _) = Set.range ((D.a n i).app m).hom := by
          ext x
          exact AddMonoidHom.mem_ker.trans ((D.exact_ac n i m) x)
        exact (Set.finite_range ((D.a n i).app m).hom).subset this.le |>.to_subtype
      · exact Finite.of_injective (fun y : f.range => (y : (D.T (n + 1) i).obj m))
          Subtype.val_injective

/-- `rl (T n i) = 0` for `n ≥ 2` when `rl (G n i) = 0` for `n ≥ 2`. -/
theorem LerayTruncData.subsingleton_T (hG : ∀ n i, 2 ≤ n → Subsingleton
    ((rationalLim (ℓ := ℓ)).obj (D.G n i)))
    (n i : ℤ) (hn : 2 ≤ n) : Subsingleton ((rationalLim (ℓ := ℓ)).obj (D.T n i)) := by
  suffices H : ∀ k : ℕ, ∀ n : ℤ, 2 ≤ n → i + 1 - k ≤ n → Subsingleton
      ((rationalLim (ℓ := ℓ)).obj (D.T n i)) from
    H (i + 1 - n).toNat n hn (by omega)
  intro k
  induction k with
  | zero =>
    intro n hn h
    exact ModuleCat.subsingleton_of_isZero
      (isZero_rationalLim_of_isZero _ (fun m => D.isZero_T n i m (by omega)))
  | succ k ih =>
    intro n hn h
    by_cases h' : i + 1 - k ≤ n
    · exact ih n hn h'
    · have := ih (n + 1) (by omega) (by omega)
      have := hG n i hn
      have hex := exact_rationalLimMap_of_finite (D.a n i) (D.c n i) (D.exact_ac n i)
        (fun m => D.finite_G n i m (by omega))
      refine ⟨fun x y => ?_⟩
      have h1 : ((rationalLim (ℓ := ℓ)).map (D.c n i)).hom x = 0 := Subsingleton.elim _ _
      obtain ⟨z, hz⟩ := (hex x).1 h1
      have hz' : z = 0 := Subsingleton.elim _ _
      have hx : x = 0 := by rw [← hz, hz']; exact map_zero _
      have hy : y = 0 := by
        have h1 : ((rationalLim (ℓ := ℓ)).map (D.c n i)).hom y = 0 := Subsingleton.elim _ _
        obtain ⟨z, hz⟩ := (hex y).1 h1
        have hz' : z = 0 := Subsingleton.elim _ _
        rw [← hz, hz']; exact map_zero _
      rw [hx, hy]

variable {D}

/-- `rl (T 0 i) → rl (T 1 i)` is bijective. -/
theorem LerayTruncData.bijective_c
    (hG0 : ∀ i, Subsingleton ((rationalLim (ℓ := ℓ)).obj (D.G 0 i))) (i : ℤ) :
    Function.Bijective ((rationalLim (ℓ := ℓ)).map (D.c 0 i)).hom := by
  constructor
  · have hex := exact_rationalLimMap_of_finite (D.a 0 i) (D.c 0 i) (D.exact_ac 0 i)
      (fun m => D.finite_G 0 i m le_rfl)
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨z, hz⟩ := (hex x).1 hx
    have := hG0 i
    have : z = 0 := Subsingleton.elim _ _
    rw [← hz, this]; exact map_zero _
  · have hex := exact_rationalLimMap_of_finite (D.c 0 i) (D.d 0 i) (D.exact_cd 0 i)
      (fun m => D.finite_T 0 i le_rfl m)
    intro y
    have := hG0 (i + 1)
    exact (hex y).1 (Subsingleton.elim _ _)

/-- `rl (G 1 i) → rl (T 1 i)` is bijective. -/
theorem LerayTruncData.bijective_a
    (hG : ∀ n i, 2 ≤ n → Subsingleton ((rationalLim (ℓ := ℓ)).obj (D.G n i))) (i : ℤ) :
    Function.Bijective ((rationalLim (ℓ := ℓ)).map (D.a 1 i)).hom := by
  constructor
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by ring⟩
    have hex := exact_rationalLimMap_of_finite (D.d 1 j) (D.a 1 (j + 1)) (D.exact_da 1 j)
      (fun m => D.finite_T 2 j (by norm_num) m)
    have : Subsingleton ((rationalLim (ℓ := ℓ)).obj (D.T (1 + 1) j)) :=
      D.subsingleton_T hG 2 j le_rfl
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨z, hz⟩ := (hex x).1 hx
    have : z = 0 := Subsingleton.elim _ _
    rw [← hz, this]; exact map_zero _
  · have hex := exact_rationalLimMap_of_finite (D.a 1 i) (D.c 1 i) (D.exact_ac 1 i)
      (fun m => D.finite_G 1 i m (by norm_num))
    have : Subsingleton ((rationalLim (ℓ := ℓ)).obj (D.T (1 + 1) i)) :=
      D.subsingleton_T hG 2 i le_rfl
    intro y
    exact (hex y).1 (Subsingleton.elim _ _)

end Towers

end DirichletWeylBound.CharSum
