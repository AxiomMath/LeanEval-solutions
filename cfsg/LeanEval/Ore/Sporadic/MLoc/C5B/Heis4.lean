module

public import LeanEval.Ore.Sporadic.MLoc.C5B.Heis3

/-!
# The points, the representation of `a`, `b`, and injectivity
-/

public section

namespace CFSG.LeanEval.Ore.M.C5B

open HeisData

variable {G : Type*} [Group G] (D : HeisData G)

/-- list-vector as a function -/
@[expose] def vec (v : List ℕ) : Fin 6 → ℕ := fun k => v.getD k 0

/-- list-matrix as a function -/
@[expose] def Amat (A : List (List ℕ)) : Fin 6 → Fin 6 → ℕ := fun i k => (A.getD i []).getD k 0

/-- the points -/
@[expose] def pt (v : List ℕ) : Qt D := Pp (pq D) (vec v)

/-- Fold over `List.range 6` is the sum over `Fin 6`. -/
theorem foldl_six (f : ℕ → ℕ) : (List.range 6).foldl (fun s i => s + f i) 0 = ∑ i : Fin 6, f i := by
  simp [List.range_succ, Fin.sum_univ_six]

/-- `vec` commutes with matrix-vector multiplication `mv`. -/
theorem vec_mv (A : List (List ℕ)) (v : List ℕ) :
    vec (mv A v) = fun k => (∑ i : Fin 6, vec v i * Amat A i k) % 5 := by
  funext k
  have hk : (k : ℕ) < 6 := k.2
  unfold vec mv Amat
  simp [List.getD_eq_getElem?_getD, hk, foldl_six]

/-- Generator `g` with matrix `A` acts on points by `Rep`. -/
theorem rep_gen (g : G) (A : List (List ℕ)) (c : Fin 6 → ℕ)
    (hg : ∀ i, g * D.q i * g⁻¹ = D.z ^ c i * Pp D.q (Amat A i)) :
    Rep (pt D) g (mv A) := by
  haveI : Fact (CommHyp (pq D)) := ⟨commHyp D⟩
  intro v
  have hg' : ∀ i, piQ D g * pq D i * (piQ D g)⁻¹ = Pp (pq D) (Amat A i) := by
    intro i
    have := congrArg (piQ D) (hg i)
    rw [map_mul, map_mul, map_inv, map_mul, map_pow, piQ_z D, one_pow, one_mul, piQ_Pp] at this
    exact this
  rw [smul_def]
  show piQ D g * Pp (pq D) (vec v) * (piQ D g)⁻¹ = Pp (pq D) (vec (mv A v))
  rw [conj_Pp (pq D) (pq_pow5 D) (piQ D g) (Amat A) hg' (vec v), vec_mv]

/-- `pt D` is injective on normalised vectors, given the symplectic-independence hypothesis `hω`. -/
theorem pt_inj (hω : ∀ v w : List ℕ, Norm v → Norm w →
      (∀ i : Fin 6, D.phi (vec v) i % 5 = D.phi (vec w) i % 5) → v = w) :
    ∀ v w, Norm v → Norm w → pt D v = pt D w → v = w := by
  intro v w hv hw h
  apply hω v w hv hw
  intro i
  have h1 : piQ D (Pp D.q (vec v)) = piQ D (Pp D.q (vec w)) := by
    rw [piQ_Pp, piQ_Pp]; exact h
  have h2 : ((Pp D.q (vec v) : G) : G ⧸ Subgroup.zpowers D.z) =
      ((Pp D.q (vec w) : G) : G ⧸ Subgroup.zpowers D.z) := h1
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 ((QuotientGroup.eq).1 h2)
  have h3 : Pp D.q (vec v) * D.z ^ k = Pp D.q (vec w) := by rw [hk]; group
  have hcomm : Pp D.q (vec w) * D.z ^ (-k) = D.z ^ (-k) * Pp D.q (vec w) :=
    (Commute.zpow_right (show Commute (Pp D.q (vec w)) D.z from D.hzc _) (-k)).eq
  have e : Pp D.q (vec v) = D.z ^ (-k) * Pp D.q (vec w) := by
    rw [← hcomm, zpow_neg, ← h3]; group
  exact D.indep (vec v) (vec w) (-k) e i

end CFSG.LeanEval.Ore.M.C5B
