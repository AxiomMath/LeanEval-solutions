module

public import LeanEval.Ore.Sporadic.MLoc.C5B.Isol

/-!
# Matrix calculus for the action on `Q/Z`

`Act D g A` says that conjugation by `g` acts on `Q/Z` by the (row-convention) matrix `A`.  It is closed under products
(`Act_mul`) and inverses (`Act_inv`), so a word in elements with known actions has a computable action
(`Act_word`), and `card_lower'` applies to words.
-/

public section

namespace CFSG.LeanEval.Ore.M.C5B

open HeisData

variable {G : Type*} [Group G] (D : HeisData G)

/-- `g` acts on `Q/Z` by the matrix `A` -/
@[expose] def Act (g : G) (A : List (List ℕ)) : Prop :=
  ∀ i, piQ D g * pq D i * (piQ D g)⁻¹ = Pp (pq D) (Amat A i)

/-- product of list matrices over `F₅` -/
@[expose] def mmul (X Y : List (List ℕ)) : List (List ℕ) :=
  (List.range 6).map fun i => (List.range 6).map fun k =>
    ((List.range 6).foldl (fun s j => s + (X.getD i []).getD j 0 * (Y.getD j []).getD k 0) 0) % 5

/-- identity matrix -/
@[expose] def idM : List (List ℕ) :=
  (List.range 6).map fun i => (List.range 6).map fun k => if i = k then 1 else 0

/-- `Amat` of a product of matrices is the matrix product (entrywise sum formula). -/
theorem Amat_mmul (X Y : List (List ℕ)) (i k : Fin 6) :
    Amat (mmul X Y) i k = (∑ j : Fin 6, Amat X i j * Amat Y j k) % 5 := by
  have hi : (i : ℕ) < 6 := i.2
  have hk : (k : ℕ) < 6 := k.2
  unfold Amat mmul
  simp [List.getD_eq_getElem?_getD, hi, hk, foldl_six]

/-- `Amat` of the identity matrix `idM` is the Kronecker delta. -/
theorem Amat_idM (i k : Fin 6) : Amat idM i k = if i = k then 1 else 0 := by
  have hi : (i : ℕ) < 6 := i.2
  have hk : (k : ℕ) < 6 := k.2
  unfold Amat idM
  simp [List.getD_eq_getElem?_getD, hi, hk, Fin.ext_iff]

/-- Build an `Act` witness from conjugation relations of `g` on the generators `q i`. -/
theorem Act_of_conj (g : G) (A : List (List ℕ)) (c : Fin 6 → ℕ)
    (hg : ∀ i, g * D.q i * g⁻¹ = D.z ^ c i * Pp D.q (Amat A i)) : Act D g A := by
  intro i
  have := congrArg (piQ D) (hg i)
  rw [map_mul, map_mul, map_inv, map_mul, map_pow, piQ_z D, one_pow, one_mul, piQ_Pp] at this
  exact this

/-- An `Act` witness yields the matrix action `Rep` on the points `pt D`. -/
theorem rep_of_Act {g : G} {A : List (List ℕ)} (h : Act D g A) : Rep (pt D) g (mv A) := by
  haveI : Fact (CommHyp (pq D)) := ⟨commHyp D⟩
  intro v
  rw [smul_def]
  show piQ D g * Pp (pq D) (vec v) * (piQ D g)⁻¹ = Pp (pq D) (vec (mv A v))
  rw [conj_Pp (pq D) (pq_pow5 D) (piQ D g) (Amat A) h (vec v), vec_mv]

/-- An `Act` witness gives the conjugation formula for `g` on the Heisenberg monomials. -/
theorem conj_of_Act {g : G} {A : List (List ℕ)} (h : Act D g A) :
    ∃ c : Fin 6 → ℕ, ∀ i, g * D.q i * g⁻¹ = D.z ^ c i * Pp D.q (Amat A i) := by
  have key : ∀ i, ∃ n : ℕ, g * D.q i * g⁻¹ = D.z ^ n * Pp D.q (Amat A i) := by
    intro i
    have h1 : piQ D (g * D.q i * g⁻¹) = piQ D (Pp D.q (Amat A i)) := by
      rw [map_mul, map_mul, map_inv, piQ_Pp]; exact h i
    have h2 : ((g * D.q i * g⁻¹ : G) : G ⧸ Subgroup.zpowers D.z) =
        ((Pp D.q (Amat A i) : G) : G ⧸ Subgroup.zpowers D.z) := h1
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 ((QuotientGroup.eq).1 h2)
    obtain ⟨n, hn⟩ := D.zpow_exists_nat (-k)
    refine ⟨n, ?_⟩
    have hy : Pp D.q (Amat A i) = (g * D.q i * g⁻¹) * D.z ^ k := by rw [hk]; group
    have h4 : g * D.q i * g⁻¹ = D.z ^ (-k) * Pp D.q (Amat A i) := by
      have hcm : Pp D.q (Amat A i) * D.z ^ (-k) = D.z ^ (-k) * Pp D.q (Amat A i) :=
        (Commute.zpow_right (show Commute (Pp D.q (Amat A i)) D.z from D.hzc _) (-k)).eq
      rw [← hcm, zpow_neg, hy]; group
    rw [h4, hn]
  choose c hc using key
  exact ⟨c, hc⟩

/-- `Act` is multiplicative: witnesses for `g` and `h` multiply to a witness for `g * h`. -/
theorem Act_mul {g h : G} {A B : List (List ℕ)} (hg : Act D g A) (hh : Act D h B) :
    Act D (g * h) (mmul B A) := by
  haveI : Fact (CommHyp (pq D)) := ⟨commHyp D⟩
  intro i
  have e : piQ D (g * h) * pq D i * (piQ D (g * h))⁻¹ =
      piQ D g * (piQ D h * pq D i * (piQ D h)⁻¹) * (piQ D g)⁻¹ := by
    rw [map_mul]; group
  rw [e, hh i, conj_Pp (pq D) (pq_pow5 D) (piQ D g) (Amat A) hg]
  congr 1
  funext k
  rw [Amat_mmul]

/-- The identity element acts by the identity matrix. -/
theorem Act_one : Act D (1 : G) idM := by
  intro i
  rw [map_one]
  simp only [one_mul, inv_one, mul_one]
  unfold Pp
  have h : ∀ k : Fin 6, Amat idM i k = if i = k then 1 else 0 := fun k => Amat_idM i k
  rw [h 0, h 1, h 2, h 3, h 4, h 5]
  fin_cases i <;> simp

/-- Inverse of an `Act` witness, given a two-sided inverse matrix `A'`. -/
theorem Act_inv {g : G} {A A' : List (List ℕ)} (hg : Act D g A) (hAA : mmul A' A = idM) :
    Act D g⁻¹ A' := by
  haveI : Fact (CommHyp (pq D)) := ⟨commHyp D⟩
  intro i
  have h1 : piQ D g * Pp (pq D) (Amat A' i) * (piQ D g)⁻¹ = pq D i := by
    rw [conj_Pp (pq D) (pq_pow5 D) (piQ D g) (Amat A) hg]
    have : (fun k => (∑ j : Fin 6, Amat A' i j * Amat A j k) % 5) = Amat idM i := by
      funext k; rw [← Amat_mmul, hAA]
    rw [this]
    unfold Pp
    have h : ∀ k : Fin 6, Amat idM i k = if i = k then 1 else 0 := fun k => Amat_idM i k
    rw [h 0, h 1, h 2, h 3, h 4, h 5]
    fin_cases i <;> simp
  rw [map_inv]
  rw [← h1]
  group

/-- the four letters `a, a⁻¹, b, b⁻¹` -/
@[expose] def letter (a b : G) : ℕ → G
  | 0 => a
  | 1 => a⁻¹
  | 2 => b
  | _ => b⁻¹

/-- The matrix attached to the letter `n` of a word in the generators `a, a⁻¹, b, b⁻¹`. -/
@[expose] def letterM (MA MAi MB MBi : List (List ℕ)) : ℕ → List (List ℕ)
  | 0 => MA
  | 1 => MAi
  | 2 => MB
  | _ => MBi

/-- the element `s₁ s₂ ⋯ s_k` -/
@[expose] def wordElt (a b : G) (w : List ℕ) : G := w.foldl (fun acc s => acc * letter a b s) 1

/-- its action: `M_{g s} = M_s M_g` -/
@[expose] def wordMat (MA MAi MB MBi : List (List ℕ)) (w : List ℕ) : List (List ℕ) :=
  w.foldl (fun acc s => mmul (letterM MA MAi MB MBi s) acc) idM

/-- Evaluating a word in `a, b` gives an `Act` witness, with matrix the product of the letter matrices. -/
theorem Act_word (a b : G) (MA MAi MB MBi : List (List ℕ))
    (ha : Act D a MA) (hb : Act D b MB) (hai : mmul MAi MA = idM) (hbi : mmul MBi MB = idM)
    (w : List ℕ) : Act D (wordElt a b w) (wordMat MA MAi MB MBi w) := by
  have hl : ∀ s, Act D (letter a b s) (letterM MA MAi MB MBi s) := by
    intro s
    match s with
    | 0 => exact ha
    | 1 => exact Act_inv D ha hai
    | 2 => exact hb
    | n + 3 => exact Act_inv D hb hbi
  have : ∀ (w : List ℕ) (acc : G) (M : List (List ℕ)), Act D acc M →
      Act D (w.foldl (fun acc s => acc * letter a b s) acc)
        (w.foldl (fun acc s => mmul (letterM MA MAi MB MBi s) acc) M) := by
    intro w
    induction w with
    | nil => intro acc M h; exact h
    | cons s t ih => intro acc M h; exact ih _ _ (Act_mul D h (hl s))
  exact this w 1 idM (Act_one D)

end CFSG.LeanEval.Ore.M.C5B
