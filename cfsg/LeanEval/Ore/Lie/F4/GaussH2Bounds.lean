module

public import LeanEval.Ore.Lie.F4.GaussH2Defs
public import LeanEval.Ore.Lie.F4.GaussH2BoundsStr

/-!
# H2′ W0: degree bounds (`polySup`), machine-checks the concrete `q₀` table.

Worker task: prove `natDegree_Ay_le_two/three`, `natDegree_AxP_le_two/three`
from the definitions of `yOp`/`xOp` (entries are `c^k` with `k ≤ stringDown/stringUp`, or `c²`
for `±α_j`) and the fact that root strings have length `≤ 2` (simply-laced), `≤ 3` (F4), `≤ 4` (G2).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.TauCetiBridge.BigCell Polynomial

variable {τ : Tag}

/-- All coordinates of `v` are polynomials of degree `≤ n`. -/
def DL (n : ℕ) (v : Label τ →₀ ℤ[X]) : Prop := ∀ a, (v a).natDegree ≤ n

theorem DL.mono {n m : ℕ} {v : Label τ →₀ ℤ[X]} (h : DL n v) (hnm : n ≤ m) : DL m v :=
  fun a => (h a).trans hnm

theorem DL.add {n : ℕ} {v w : Label τ →₀ ℤ[X]} (hv : DL n v) (hw : DL n w) : DL n (v + w) :=
  fun a => by
    rw [Finsupp.add_apply]
    exact natDegree_add_le_of_degree_le (hv a) (hw a)

theorem DL.smul {n k : ℕ} {p : ℤ[X]} {v : Label τ →₀ ℤ[X]} (hp : p.natDegree ≤ k) (hv : DL n v) :
    DL (k + n) (p • v) := fun a => by
  rw [Finsupp.smul_apply, smul_eq_mul]
  exact natDegree_mul_le.trans (add_le_add hp (hv a))

theorem DL.sum {n : ℕ} {ι : Type*} (s : Finset ι) {f : ι → Label τ →₀ ℤ[X]}
    (h : ∀ i ∈ s, DL n (f i)) : DL n (∑ i ∈ s, f i) := fun a => by
  rw [Finsupp.finset_sum_apply]
  exact natDegree_sum_le_of_forall_le _ _ fun i hi => h i hi a

theorem DL.single (b : Label τ) : DL 0 (Finsupp.single b (1 : ℤ[X])) := fun a => by
  rw [Finsupp.single_apply]; split_ifs <;> simp

theorem DL.rootVec (β : Fin τ.rank → ℤ) : DL 0 (rootVec τ ℤ[X] β) := by
  unfold _root_.CFSG.Blueprint.Chevalley.rootVec
  split_ifs
  · exact DL.single _
  · intro a; simp

theorem DL.hVec (j : Fin τ.rank) : DL 0 (hVec τ ℤ[X] j) := DL.single _

theorem natDegree_cartan_mul_X (n : ℕ) : (((n : ℤ[X])) * X).natDegree ≤ 1 := by
  refine natDegree_mul_le.trans ?_
  simp

theorem natDegree_natCast_mul_X_pow (n k : ℕ) : (((n : ℤ[X])) * X ^ k).natDegree ≤ k := by
  refine natDegree_mul_le.trans ?_
  simp

theorem DL_yOp {B : ℕ} (hB : 2 ≤ B) (hs : ∀ (i : Fin τ.rank) (α : Fin τ.rank → ℤ), IsRoot τ α →
      α ≠ Pi.single i 1 → α ≠ -Pi.single i 1 → stringDown τ i α ≤ B)
    (i : Fin τ.rank) (b : Label τ) : DL B (yOp τ ℤ[X] i X (Finsupp.single b 1)) := by
  classical
  rw [yOp, Finsupp.linearCombination_single, one_smul]
  rcases b with j | α
  · simp only
    refine DL.add (DL.hVec j |>.mono (Nat.zero_le _)) ?_
    have := (DL.rootVec (τ := τ) (-Pi.single i 1)).smul (p := ((τ.cartan j i).natAbs : ℤ[X]) * X)
      (natDegree_cartan_mul_X _)
    exact (by simpa using this : DL 1 _).mono (by omega)
  · simp only
    split_ifs with h1 h2
    · exact (DL.single _).mono (Nat.zero_le _)
    · refine DL.add (DL.add ((DL.single _).mono (Nat.zero_le _)) ?_) ?_
      · have := (DL.hVec (τ := τ) i).smul (p := X) (k := 1) (by simp)
        exact (by simpa using this : DL 1 _).mono (by omega)
      · have := (DL.rootVec (τ := τ) (-Pi.single i 1)).smul (p := X ^ 2) (k := 2) (by simp)
        exact (by simpa using this : DL 2 _).mono hB
    · refine DL.sum _ fun k hk => ?_
      have hk' := Finset.mem_range.1 hk
      have hle := hs i α.1 α.2 h2 h1
      have := (DL.rootVec (τ := τ) (α.1 - (k : ℤ) • Pi.single i 1)).smul
        (p := ((stringUp τ i α.1 + k).choose k : ℤ[X]) * X ^ k) (k := k)
        (natDegree_natCast_mul_X_pow _ _)
      exact (by simpa using this : DL k _).mono (by omega)

theorem DL_xOp {B : ℕ} (hB : 2 ≤ B) (hs : ∀ (i : Fin τ.rank) (α : Fin τ.rank → ℤ), IsRoot τ α →
      α ≠ Pi.single i 1 → α ≠ -Pi.single i 1 → stringUp τ i α ≤ B)
    (i : Fin τ.rank) (b : Label τ) : DL B (xOp τ ℤ[X] i X (Finsupp.single b 1)) := by
  classical
  rw [xOp, Finsupp.linearCombination_single, one_smul]
  rcases b with j | α
  · simp only
    refine DL.add (DL.hVec j |>.mono (Nat.zero_le _)) ?_
    have := (DL.rootVec (τ := τ) (Pi.single i 1)).smul (p := ((τ.cartan j i).natAbs : ℤ[X]) * X)
      (natDegree_cartan_mul_X _)
    exact (by simpa using this : DL 1 _).mono (by omega)
  · simp only
    split_ifs with h1 h2
    · exact (DL.single _).mono (Nat.zero_le _)
    · refine DL.add (DL.add ((DL.single _).mono (Nat.zero_le _)) ?_) ?_
      · have := (DL.hVec (τ := τ) i).smul (p := X) (k := 1) (by simp)
        exact (by simpa using this : DL 1 _).mono (by omega)
      · have := (DL.rootVec (τ := τ) (Pi.single i 1)).smul (p := X ^ 2) (k := 2) (by simp)
        exact (by simpa using this : DL 2 _).mono hB
    · refine DL.sum _ fun k hk => ?_
      have hk' := Finset.mem_range.1 hk
      have hle := hs i α.1 α.2 h1 h2
      have := (DL.rootVec (τ := τ) (α.1 + (k : ℤ) • Pi.single i 1)).smul
        (p := ((stringDown τ i α.1 + k).choose k : ℤ[X]) * X ^ k) (k := k)
        (natDegree_natCast_mul_X_pow _ _)
      exact (by simpa using this : DL k _).mono (by omega)

theorem natDegree_Ay_le_of {B : ℕ} (hB : 2 ≤ B)
    (hs : ∀ (i : Fin τ.rank) (α : Fin τ.rank → ℤ), IsRoot τ α →
      α ≠ Pi.single i 1 → α ≠ -Pi.single i 1 → stringDown τ i α ≤ B)
    (j : Fin τ.rank) (a b : Fin (nLab τ)) : (Ay τ j a b).natDegree ≤ B := by
  have := DL_yOp hB hs j ((posEquiv τ).symm b) ((posEquiv τ).symm a)
  change (natMat τ ℤ[X] (yOp τ ℤ[X] j X) a b).natDegree ≤ B
  rw [natMat_apply]
  exact this

theorem natDegree_AxP_le_of {B : ℕ} (hB : 2 ≤ B)
    (hs : ∀ (i : Fin τ.rank) (α : Fin τ.rank → ℤ), IsRoot τ α →
      α ≠ Pi.single i 1 → α ≠ -Pi.single i 1 → stringUp τ i α ≤ B)
    (j : Fin τ.rank) (a b : Fin (nLab τ)) : (AxP τ j a b).natDegree ≤ B := by
  have := DL_xOp hB hs j ((posEquiv τ).symm b) ((posEquiv τ).symm a)
  change (natMat τ ℤ[X] (xOp τ ℤ[X] j X) a b).natDegree ≤ B
  rw [natMat_apply]
  exact this

theorem natDegree_Ay_le_two (hτ : τ ≠ Tag.G2) (j : Fin τ.rank) (a b : Fin (nLab τ)) :
    (Ay τ j a b).natDegree ≤ 2 :=
  natDegree_Ay_le_of le_rfl (fun i α hα h1 h2 =>
    (stringDown_le_of_ne (B := 2) (Or.inl ⟨hτ, rfl⟩) hα h1 h2).1) j a b

theorem natDegree_Ay_le_three (j : Fin τ.rank) (a b : Fin (nLab τ)) :
    (Ay τ j a b).natDegree ≤ 3 :=
  natDegree_Ay_le_of (by norm_num) (fun i α hα h1 h2 =>
    (stringDown_le_of_ne (B := 3) (Or.inr rfl) hα h1 h2).1) j a b

theorem natDegree_AxP_le_two (hτ : τ ≠ Tag.G2) (j : Fin τ.rank) (a b : Fin (nLab τ)) :
    (AxP τ j a b).natDegree ≤ 2 :=
  natDegree_AxP_le_of le_rfl (fun i α hα h1 h2 =>
    (stringDown_le_of_ne (B := 2) (Or.inl ⟨hτ, rfl⟩) hα h1 h2).2) j a b

theorem natDegree_AxP_le_three (j : Fin τ.rank) (a b : Fin (nLab τ)) :
    (AxP τ j a b).natDegree ≤ 3 :=
  natDegree_AxP_le_of (by norm_num) (fun i α hα h1 h2 =>
    (stringDown_le_of_ne (B := 3) (Or.inr rfl) hα h1 h2).2) j a b

theorem polySup_le_two (hτ : τ ≠ Tag.G2) : polySup τ ≤ 2 :=
  polySup_le (natDegree_Ay_le_two hτ)

theorem polySup_le_three : polySup τ ≤ 3 := polySup_le (natDegree_Ay_le_three)

theorem polySupX_le_two (hτ : τ ≠ Tag.G2) : polySupX τ ≤ 2 :=
  polySupX_le (natDegree_AxP_le_two hτ)

theorem polySupX_le_three : polySupX τ ≤ 3 := polySupX_le (natDegree_AxP_le_three)

end CFSG.LeanEval.Ore.Chev
