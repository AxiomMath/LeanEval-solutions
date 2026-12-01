module

public import LeanEval.Ore.Sporadic.MatCert2

/-!
# Packed vectors/matrices: injectivity of the packing
-/

public section

namespace CFSG.LeanEval.Ore.HNE

open CFSG.LeanEval.Ore.Sporadic

variable {D p d : ℕ} [NeZero p]

theorem digit_cV (hp : p ≤ D) (v : Fin d → ZMod p) (i : Fin d) :
    digit D (cV D v) i = (v i).val := by
  unfold cV
  rw [digit_codeL D _ i (fun x hx => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
    exact lt_of_lt_of_le (ZMod.val_lt _) hp) (by simp)]
  simp

theorem cV_inj (hp : p ≤ D) {v w : Fin d → ZMod p} (h : cV D v = cV D w) : v = w := by
  funext i
  have := digit_cV hp v i
  rw [h, digit_cV hp w i] at this
  exact ZMod.val_injective _ this.symm

theorem digit_cM (hp : p ≤ D) (hD : 0 < D) (M : Matrix (Fin d) (Fin d) (ZMod p)) (k : Fin d) :
    digit (D ^ d) (cM D M) k = cV D (fun i => M i k) := by
  unfold cM
  rw [digit_codeL (D ^ d) _ k (fun x hx => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
    exact cV_lt D hp hD _) (by simp)]
  simp

theorem cM_inj (hp : p ≤ D) (hD : 0 < D) {M N : Matrix (Fin d) (Fin d) (ZMod p)}
    (h : cM D M = cM D N) : M = N := by
  ext i k
  have := digit_cM hp hD M k
  rw [h, digit_cM hp hD N k] at this
  exact congrFun (cV_inj hp this.symm) i


/-- `V` (packed vector) times the matrix whose packed columns are `cols`, accumulated. -/
@[expose] def mvC (D : ℕ) : ℕ → List ℕ → ℕ → ℕ
  | _, [], acc => acc
  | V, c :: cs, acc => mvC D (V / D) cs (acc + V % D * c)

theorem mvC_eq {D Dd : ℕ} (hDd : 0 < Dd) :
    ∀ (cs : List ℕ) (V acc : ℕ), (∀ y ∈ cs, y < Dd) →
      mvC D V cs acc = mvA D Dd cs.length V (codeL Dd cs) acc
  | [], V, acc, _ => rfl
  | c :: cs, V, acc, h => by
    have hc := h c (by simp)
    rw [mvC, List.length_cons, mvA, codeL_mod _ hc, codeL_div _ hDd hc]
    exact mvC_eq hDd cs _ _ (fun z hz => h z (by simp [hz]))

/-- matrix-vector product with the matrix given by its packed columns, reduced mod `p` -/
@[expose] def mvrC (D p d : ℕ) (V : ℕ) (cols : List ℕ) : ℕ := redA D p d (mvC D V cols 0)

theorem mvrC_spec (hp : p ≤ D) (hD : d * (p * p) < D) (M : Matrix (Fin d) (Fin d) (ZMod p))
    (cols : List ℕ) (hlen : cols.length = d) (hlt : ∀ y ∈ cols, y < D ^ d)
    (hcols : codeL (D ^ d) cols = cM D M) (v : Fin d → ZMod p) :
    mvrC D p d (cV D v) cols = cV D (M.mulVec v) := by
  have hD0 : 0 < D := lt_of_le_of_lt (Nat.zero_le _) hD
  have hDd : 0 < D ^ d := pow_pos hD0 d
  rw [← mvr_spec D hp hD M v, ← hcols]
  unfold mvrC mvr
  rw [mvC_eq hDd cols _ _ hlt, hlen]

theorem codeL_inj {b : ℕ} (hb : 0 < b) {l₁ l₂ : List ℕ} (hl : l₁.length = l₂.length)
    (h1 : ∀ x ∈ l₁, x < b) (h2 : ∀ x ∈ l₂, x < b) (h : codeL b l₁ = codeL b l₂) : l₁ = l₂ := by
  refine List.ext_getElem hl fun k hk hk' => ?_
  have e1 := digit_codeL b l₁ k h1 hk
  have e2 := digit_codeL b l₂ k h2 hk'
  rw [← e1, ← e2, h]

/-- a packed vector with digits `< p` is the packing of its digit vector -/
theorem cV_digits (hp : p ≤ D) (hD : 0 < D) (X : ℕ) (hX : X < D ^ d)
    (hred : redA D p d X = X) :
    cV D (fun r : Fin d => ((digit D X r : ℕ) : ZMod p)) = X := by
  have hrec := recon D hD d X hX
  have hdig : ∀ x ∈ (List.range d).map (digit D X), x < D := by
    intro x hx
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
    exact Nat.mod_lt _ hD
  have hr : redA D p d X = codeL D (((List.range d).map (digit D X)).map (· % p)) := by
    conv_lhs => rw [hrec]
    exact redA_spec p hD d _ (by simp) hdig
  have hmap : ((List.range d).map (digit D X)).map (· % p) = (List.range d).map (digit D X) := by
    refine codeL_inj hD (by simp) (fun x hx => ?_) hdig ?_
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hy
      exact lt_of_le_of_lt (Nat.mod_le _ _) (Nat.mod_lt _ hD)
    · rw [← hr, hred, ← hrec]
  have hlt : ∀ k : Fin d, digit D X k < p := by
    intro k
    have := congrArg (fun l : List ℕ => l.getD k.1 0) hmap
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range k.2] at this
    rw [← this]
    exact Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne p))
  unfold cV
  have : (List.ofFn fun r : Fin d => ((digit D X r : ℕ) : ZMod p).val) =
      (List.range d).map (digit D X) := by
    refine List.ext_getElem (by simp) fun k hk hk' => ?_
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt ⟨k, by simpa using hk⟩)]
  rw [this, ← hrec]

end CFSG.LeanEval.Ore.HNE
