module

public import LeanEval.Ore.Lie.GLNielsen.MrOne7

/-!
# N5 `mr_one`: a `c`-transvection is a product of cyclic matrices with prescribed characteristic polynomials

Proof summary (Nielsen, arXiv:2606.17885, "simple-lemma"): `M = c + a φᵀ` with `φ ⬝ a = 0` (`MrOne2`).
With `B₀ = Q ⊕ R` (cyclic of char. poly. `f₁ f₂`, as `f₁, f₂` are coprime) and `Y₀ = cQ⁻¹ ⊕ cR⁻¹`
(`MrOne3`, `MrOne6`): if `g ≠ charpoly Y₀`, then in a Krylov basis of `Y₀` the companion matrix of `g` is a
rank-one perturbation `E = Y₀ + αφᵀ`, and `B₀ E = c + (B₀α) φᵀ` (`MrOne4`); if `g = charpoly Y₀` take the
block upper triangular `E` (`MrOne6`).  Finally all `c`-transvections are conjugate (`MrOne5`).
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Polynomial Matrix CFSG.LeanEval.Ore.GLCore CFSG.LeanEval.Ore.SUn.Small2

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **N5.** -/
theorem mr_one {f₁ f₂ g : K[X]} (hf₁ : f₁.Monic) (hf₂ : f₂.Monic) (hg : g.Monic)
    (hfd : (f₁ * f₂).natDegree = Fintype.card ι) (hgd : g.natDegree = Fintype.card ι)
    (hcop : IsCoprime f₁ f₂) (h1 : 0 < f₁.natDegree) (h2 : 0 < f₂.natDegree)
    (hf0 : (f₁ * f₂).coeff 0 ≠ 0) (hg0 : g.coeff 0 ≠ 0) {M : Matrix ι ι K} {c : K}
    (hr : (M - c • 1).rank = 1) (hM : ¬ NonPrimary M)
    (hdet : M.det = (f₁ * f₂).coeff 0 * g.coeff 0) :
    ∃ B E : Matrix ι ι K, M = B * E ∧ IsCyc B (f₁ * f₂) ∧ IsCyc E g := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hsub : Matrix.reindex e e M - c • 1 = Matrix.reindex e e (M - c • 1) := by
    ext i j
    simp [Matrix.reindex_apply, Matrix.one_apply]
  obtain ⟨B', E', hME, hB', hE'⟩ := mr_one_fin (n := Fintype.card ι) hf₁ hf₂ hg hfd hgd hcop h1 h2
    hf0 hg0 (M := Matrix.reindex e e M) (c := c)
    (by rw [hsub, Matrix.rank_reindex]; exact hr)
    (by
      rintro ⟨p, r, hpr, hp, hr', hch⟩
      apply hM
      exact ⟨p, r, hpr, hp, hr', by rwa [Matrix.charpoly_reindex] at hch⟩)
    (by rw [Matrix.det_reindex_self]; exact hdet)
  refine ⟨Matrix.reindex e.symm e.symm B', Matrix.reindex e.symm e.symm E', ?_,
    isCyc_reindex e.symm hB', isCyc_reindex e.symm hE'⟩
  rw [← reindex_mul', ← hME]
  ext i j
  simp [Matrix.reindex_apply]

end CFSG.LeanEval.Ore.GLNielsen
