module

public import LeanEval.Ore.Sporadic.MatCert

/-!
# M-3B P10′: packed codes of 12×12 matrices over `𝔽₃`

`cMat M = cM 128 M` is injective and `mm` computes the code of a product.
-/

public section

namespace CFSG.LeanEval.Ore.M3B.N3

open CFSG.LeanEval.Ore.Sporadic

abbrev Mat := Matrix (Fin 12) (Fin 12) (ZMod 3)

/-- Packed code of a matrix. -/
@[expose] def cMat (M : Mat) : ℕ := cM 128 M

/-- Code of the product. -/
@[expose] def mm (a b : ℕ) : ℕ := mmA 128 3 12 a 12 b

theorem cMat_mul (A B : Mat) : cMat (A * B) = mm (cMat A) (cMat B) :=
  (mmA_spec (D := 128) (p := 3) (d := 12) (by norm_num) (by norm_num) A B).symm

theorem codeL_inj {b : ℕ} (hb : 0 < b) : ∀ (l l' : List ℕ), l.length = l'.length →
    (∀ x ∈ l, x < b) → (∀ x ∈ l', x < b) → codeL b l = codeL b l' → l = l'
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, h, _, _, _ => absurd h (by simp)
  | _ :: _, [], h, _, _, _ => absurd h (by simp)
  | x :: l, y :: l', h, hx, hy, e => by
    have hx0 := hx x (by simp)
    have hy0 := hy y (by simp)
    have h1 : x = y := by
      have := congrArg (· % b) e
      simpa [codeL_mod l hx0, codeL_mod l' hy0] using this
    subst h1
    have h2 := congrArg (· / b) e
    simp only [codeL_div l hb hx0, codeL_div l' hb hx0] at h2
    rw [codeL_inj hb l l' (by simpa using h) (fun z hz => hx z (by simp [hz]))
      (fun z hz => hy z (by simp [hz])) h2]

theorem cMat_inj {A B : Mat} (h : cMat A = cMat B) : A = B := by
  have hD : 0 < (128 : ℕ) := by norm_num
  have hDd : 0 < (128 : ℕ) ^ 12 := by norm_num
  unfold cMat cM at h
  have hcol := codeL_inj hDd _ _ (by simp) (by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact cV_lt 128 (by norm_num) hD _) (by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact cV_lt 128 (by norm_num) hD _) h
  ext i k
  have hk := congrArg (fun l => l[k.1]?) hcol
  simp only [List.getElem?_ofFn] at hk
  simp only [k.2, dif_pos, Option.some.injEq] at hk
  have hi := codeL_inj hD _ _ (by simp) (by
    intro x hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
    exact lt_of_lt_of_le (ZMod.val_lt _) (by norm_num)) (by
    intro x hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
    exact lt_of_lt_of_le (ZMod.val_lt _) (by norm_num)) hk
  have := congrArg (fun l => l[i.1]?) hi
  simp only [List.getElem?_ofFn, i.2, dif_pos, Option.some.injEq] at this
  exact ZMod.val_injective _ this

end CFSG.LeanEval.Ore.M3B.N3
