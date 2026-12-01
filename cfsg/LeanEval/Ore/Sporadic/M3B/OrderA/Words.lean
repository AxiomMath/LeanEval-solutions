module

public import LeanEval.Ore.Sporadic.M3B.OrderA.Level

/-!
# M-3B P9: words in the generators, packed evaluation

A word is a list of codes `2 * i + e` (`e = 1` means the inverse of the `i`-th generator).
`pk` multiplies the packed matrices (and packed inverses) of a word in the kernel.
-/

public section

namespace CFSG.LeanEval.Ore.M3B

open CFSG.LeanEval.Ore.Sporadic Matrix

variable {Γ : Type*} [Group Γ]

/-- evaluation of a word -/
@[expose] def evalW (g : ℕ → Γ) (w : List ℕ) : Γ :=
  (w.map fun c => if c % 2 = 0 then g (c / 2) else (g (c / 2))⁻¹).prod

theorem evalW_nil (g : ℕ → Γ) : evalW g [] = 1 := rfl

theorem evalW_cons (g : ℕ → Γ) (c : ℕ) (w : List ℕ) :
    evalW g (c :: w) = (if c % 2 = 0 then g (c / 2) else (g (c / 2))⁻¹) * evalW g w := by
  simp [evalW]

theorem evalW_mem (g : ℕ → Γ) (m : ℕ) (K : Subgroup Γ) (hg : ∀ l < m, g l ∈ K) :
    ∀ w : List ℕ, (∀ c ∈ w, c / 2 < m) → evalW g w ∈ K
  | [], _ => by rw [evalW_nil]; exact K.one_mem
  | c :: w, h => by
    rw [evalW_cons]
    refine K.mul_mem ?_ (evalW_mem g m K hg w fun c' hc' => h c' (by simp [hc']))
    have := hg (c / 2) (h c (by simp))
    split_ifs
    · exact this
    · exact K.inv_mem this

variable (D p d : ℕ)

/-- packed value of a word: (matrix, inverse matrix) -/
@[expose] def pk (idP : ℕ) (letM invM : List ℕ) : List ℕ → ℕ × ℕ
  | [] => (idP, idP)
  | c :: w =>
    let r := pk idP letM invM w
    let x := if c % 2 = 0 then letM.getD (c / 2) 0 else invM.getD (c / 2) 0
    let xi := if c % 2 = 0 then invM.getD (c / 2) 0 else letM.getD (c / 2) 0
    (mmA D p d x d r.1, mmA D p d r.2 d xi)

variable {D p d}

theorem pk_spec [NeZero p] (hp : p ≤ D) (hD : d * (p * p) < D)
    (g : ℕ → GL (Fin d) (ZMod p)) (m : ℕ) (letM invM : List ℕ)
    (hlet : ∀ l < m, letM.getD l 0 = cM D ((g l : GL (Fin d) (ZMod p)) : Matrix (Fin d) (Fin d) (ZMod p)))
    (hinv : ∀ l < m, invM.getD l 0 =
      cM D (((g l)⁻¹ : GL (Fin d) (ZMod p)) : Matrix (Fin d) (Fin d) (ZMod p))) :
    ∀ w : List ℕ, (∀ c ∈ w, c / 2 < m) →
      pk D p d (cM D (1 : Matrix (Fin d) (Fin d) (ZMod p))) letM invM w =
        (cM D ((evalW g w : GL (Fin d) (ZMod p)) : Matrix (Fin d) (Fin d) (ZMod p)),
         cM D (((evalW g w)⁻¹ : GL (Fin d) (ZMod p)) : Matrix (Fin d) (Fin d) (ZMod p)))
  | [], _ => by simp [pk, evalW_nil]
  | c :: w, h => by
    have ih := pk_spec hp hD g m letM invM hlet hinv w fun c' hc' => h c' (by simp [hc'])
    have hc := h c (by simp)
    rw [pk, ih, evalW_cons]
    by_cases h2 : c % 2 = 0
    · simp only [h2, if_true, hlet _ hc, hinv _ hc, mmA_spec D hp hD, Units.val_mul, _root_.mul_inv_rev]
    · simp only [h2, if_false, hlet _ hc, hinv _ hc, mmA_spec D hp hD, Units.val_mul, _root_.mul_inv_rev,
        inv_inv]

theorem cV_inj [NeZero p] (hp : p ≤ D) (hD0 : 0 < D) {v w : Fin d → ZMod p} (h : cV D v = cV D w) :
    v = w := by
  funext i
  have h1 : ∀ u : Fin d → ZMod p, digit D (cV D u) i = (u i).val := fun u => by
    unfold cV
    rw [digit_codeL _ _ i (fun x hx => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
      exact lt_of_lt_of_le (ZMod.val_lt _) hp) (by simp)]
    simp
  exact ZMod.val_injective _ ((h1 v).symm.trans (by rw [h, h1 w]))

end CFSG.LeanEval.Ore.M3B
