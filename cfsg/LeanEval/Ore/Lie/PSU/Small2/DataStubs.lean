module

public import LeanEval.Ore.Lie.PSU.Small2.Stubs
public import LeanEval.Ore.Lie.GLNielsen.Nielsen2
public import LeanEval.Ore.Lie.PSU.Small2.Bundle
public import LeanEval.Ore.Lie.PSU.Small2.DataBundle
public import LeanEval.Ore.Lie.PSU.Small2.DataSwap
public import LeanEval.Ore.Lie.PSU.Small2.FullSwap3
public import LeanEval.Ore.Lie.PSU.Small2.OddFullSwap3

public import LeanEval.Ore.Lie.GLNielsen.DetFix

/-!
# Small-`q` PSU: second-level data statements (GL data ⇒ Levi factorisation)

Sorried statements (owners in brackets):
* `leviFactorEven_of_glData`, `leviFactorOdd_of_glData` (P2 / O1, psu-data / psu-odd): the unitary
  Levi data from GL-level cyclic data.
* `exists_famPoly` (P3a/b/c, psu-q2 / psu-q3 / psu-data): polynomial families for `m ≥ 4`, for the
  Nielsen split N6.
* `glData_small` (S2, S3-2, S3-3, S3-ge4 plus their polynomial families): the cases `m = 2, 3`.
`Dispatch.lean` assembles `leviFactorEven'_small`, `leviFactorOdd'_small` from these.
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Polynomial Matrix CFSG.LeanEval.Ore.GLCore CFSG.LeanEval.Ore.SUn.Small2 CFSG.LeanEval.Ore.SU3

variable {K : Type} [Field K] [Finite K] {σ : K →+* K} {m : ℕ}

/-- GL-level Levi data for `l`, direct form (`det l = 1`, `b ~ a⁻¹`) or swap form (`det l ≠ 1`). -/
@[expose] def GLDataStd (σ : K →+* K) (m : ℕ) (l : Matrix (Fin m) (Fin m) K) : Prop :=
  (∃ (a : Matrix (Fin m) (Fin m) K) (f : K[X]), IsUnit a.det ∧ IsCyc a f ∧
      IsCyc (a⁻¹ * l) (frev f) ∧ UReg σ f ∧ σ (f.coeff 0) = f.coeff 0 ∧
      (∀ t : Kˣ, ∃ Z : Matrix (Fin m) (Fin m) K, Commute Z a ∧ IsUnit Z.det ∧
        σ (t * Z.det) = t * Z.det)) ∨
  (∃ (a : Matrix (Fin m) (Fin m) K) (α : K) (h : K[X]), IsUnit a.det ∧ IsCyc a ((X - C α) * h) ∧
      h.eval α ≠ 0 ∧ IsCyc (a⁻¹ * l) ((X - C (σ α)) * frev h) ∧ UReg σ ((X - C α) * h) ∧
      UReg σ ((X - C (σ α)) * frev h) ∧ σ (((X - C α) * h).coeff 0) = ((X - C α) * h).coeff 0)

/-- **P2-core** (psu-data): the GL-level cyclic data produces the regularity/conjugacy bundle
(`isCyc_conj`, the determinant fix, and `Small2/UReg.lean`). -/
theorem bundle_of_glData {q : ℕ} (hσq : ∀ x, σ x = x ^ q) (hσ : ∀ x, σ (σ x) = x)
    (hK : Nat.card K = q ^ 2) (hq : 2 ≤ q) (hm : 2 ≤ m) (l : GL (Fin m) K)
    (h : GLDataStd σ m (l : Matrix (Fin m) (Fin m) K)) : DirectBundle σ m l ∨ SwapBundle σ m l := by
  rcases h with ⟨a, f, hu, hA, hB, hur, hf0, hfix⟩ | ⟨a, α, h, hu, hA, hh, hB, hur1, hur2, hf0σ⟩
  · exact Or.inl (directBundle_of_cyc l a f hu hA hB hur hf0 hfix)
  · obtain ⟨n, rfl⟩ : ∃ n, m = 1 + n := ⟨m - 1, by omega⟩
    exact Or.inr (swapBundle_of_cyc l a α h hu hA hh hB hur1 hur2 hf0σ)

/-- full-swap form (characteristic `2` only): `b = a⁻¹ l` is similar to the `σ`-twist of `a`. -/
@[expose] def GLDataFS (σ : K →+* K) (m : ℕ) (l : Matrix (Fin m) (Fin m) K) : Prop :=
  (2 : K) = 0 ∧ ∃ (a : Matrix (Fin m) (Fin m) K) (f : K[X]), IsUnit a.det ∧ IsCyc a f ∧
    IsCyc (a⁻¹ * l) (f.map σ) ∧ UReg σ f ∧ σ (f.coeff 0) = f.coeff 0 ∧
    (∀ t : Kˣ, ∃ Z : Matrix (Fin m) (Fin m) K, Commute Z a ∧ IsUnit Z.det ∧
      σ (t * Z.det) = t * Z.det)

/-- all GL-level Levi data -/
@[expose] def GLData (σ : K →+* K) (m : ℕ) (l : Matrix (Fin m) (Fin m) K) : Prop :=
  GLDataStd σ m l ∨ GLDataFS σ m l

/-- **det-fix from a coprime splitting** (proved by `GLNielsen.detFix_of_split`). -/
theorem detFix_of_split {a : Matrix (Fin m) (Fin m) K} {f p r : K[X]} (hc : IsCyc a f)
    (hf : f = p * r) (hcop : IsCoprime p r) (hp : 1 ≤ p.natDegree)
    (hfix : ∀ t : Kˣ, ∃ c : Kˣ, σ (t * c ^ p.natDegree) = t * c ^ p.natDegree) :
    ∀ t : Kˣ, ∃ Z : Matrix (Fin m) (Fin m) K, Commute Z a ∧ IsUnit Z.det ∧
      σ (t * Z.det) = t * Z.det :=
  CFSG.LeanEval.Ore.GLNielsen.detFix_of_split hc hf hcop hfix

/-- **P2, even (direct and swap forms).** -/
theorem leviFactorEven_of_glDataStd {q : ℕ} (hσq : ∀ x, σ x = x ^ q) (hσ : ∀ x, σ (σ x) = x)
    (hK : Nat.card K = q ^ 2) (hq : 2 ≤ q) (hm : 2 ≤ m) (l : GL (Fin m) K)
    (h : GLDataStd σ m (l : Matrix (Fin m) (Fin m) K)) :
    LeviFactor (SUn σ (m + m)) (radU σ m) (radV σ m) (levElt σ m l) :=
  leviFactorEven_of_bundle hσ (hilbert90_fin hσq hK hq) l (bundle_of_glData hσq hσ hK hq hm l h)

/-- **P2, even, full-swap form** (`q = 2`; via the block swap `W`). -/
theorem leviFactorEven_of_fullswap {q : ℕ} (hσq : ∀ x, σ x = x ^ q) (hσ : ∀ x, σ (σ x) = x)
    (hK : Nat.card K = q ^ 2) (hq : 2 ≤ q) (hm : 2 ≤ m) (l : GL (Fin m) K)
    (h : GLDataFS σ m (l : Matrix (Fin m) (Fin m) K)) :
    LeviFactor (SUn σ (m + m)) (radU σ m) (radV σ m) (levElt σ m l) := by
  obtain ⟨h2, a, f, hu, hA, hB, hur, hf0, hfix⟩ := h
  exact fullswap_levi hσ (by linear_combination (-1 : K) * h2) l a f hu hA hB hur hf0 hfix

/-- **O1, odd (direct and swap forms).** -/
theorem leviFactorOdd_of_glDataStd {q : ℕ} (hσq : ∀ x, σ x = x ^ q) (hσ : ∀ x, σ (σ x) = x)
    (hK : Nat.card K = q ^ 2) (hq : 2 ≤ q) (hm : 2 ≤ m) (l : GL (Fin m) K)
    (h : GLDataStd σ m (l : Matrix (Fin m) (Fin m) K)) :
    LeviFactor (SUn σ (m + 1 + m)) (radUO σ m) (radVO σ m) (levEltO σ m l 1) :=
  leviFactorOdd_of_bundle hσ (hilbert90_fin hσq hK hq) l (bundle_of_glData hσq hσ hK hq hm l h)

/-- **O1, odd, full-swap form.** -/
theorem leviFactorOdd_of_fullswap {q : ℕ} (hσq : ∀ x, σ x = x ^ q) (hσ : ∀ x, σ (σ x) = x)
    (hK : Nat.card K = q ^ 2) (hq : 2 ≤ q) (hm : 2 ≤ m) (l : GL (Fin m) K)
    (h : GLDataFS σ m (l : Matrix (Fin m) (Fin m) K)) :
    LeviFactor (SUn σ (m + 1 + m)) (radUO σ m) (radVO σ m) (levEltO σ m l 1) := by
  obtain ⟨h2, a, f, hu, hA, hB, hur, hf0, hfix⟩ := h
  exact fullswap_levi_odd hσ (by linear_combination (-1 : K) * h2) l a f hu hA hB hur hf0 hfix

theorem leviFactorEven_of_glData {q : ℕ} (hσq : ∀ x, σ x = x ^ q) (hσ : ∀ x, σ (σ x) = x)
    (hK : Nat.card K = q ^ 2) (hq : 2 ≤ q) (hm : 2 ≤ m) (l : GL (Fin m) K)
    (h : GLData σ m (l : Matrix (Fin m) (Fin m) K)) :
    LeviFactor (SUn σ (m + m)) (radU σ m) (radV σ m) (levElt σ m l) :=
  h.elim (leviFactorEven_of_glDataStd hσq hσ hK hq hm l) (leviFactorEven_of_fullswap hσq hσ hK hq hm l)

theorem leviFactorOdd_of_glData {q : ℕ} (hσq : ∀ x, σ x = x ^ q) (hσ : ∀ x, σ (σ x) = x)
    (hK : Nat.card K = q ^ 2) (hq : 2 ≤ q) (hm : 2 ≤ m) (l : GL (Fin m) K)
    (h : GLData σ m (l : Matrix (Fin m) (Fin m) K)) :
    LeviFactor (SUn σ (m + 1 + m)) (radUO σ m) (radVO σ m) (levEltO σ m l 1) :=
  h.elim (leviFactorOdd_of_glDataStd hσq hσ hK hq hm l) (leviFactorOdd_of_fullswap hσq hσ hK hq hm l)

/-- polynomial data for the Nielsen split (`m ≥ 4`): hypotheses of `nielsen_two` for `f = f₁ f₂`,
`g = g₁ g₂` with `f₀ g₀ = δ`, and either `g = frev f` (`δ = 1`, direct P2 data on `f`) or the swap shape. -/
@[expose] def FamPoly (σ : K →+* K) (m : ℕ) (δ : K) : Prop :=
  ∃ f₁ f₂ g₁ g₂ : K[X], f₁.Monic ∧ f₂.Monic ∧ g₁.Monic ∧ g₂.Monic ∧
    (f₁ * f₂).natDegree = m ∧ (g₁ * g₂).natDegree = m ∧ f₁.natDegree = 2 ∧ g₁.natDegree = 2 ∧
    IsCoprime f₁ f₂ ∧ IsCoprime g₁ g₂ ∧ (f₁ * f₂).coeff 0 ≠ 0 ∧ (g₁ * g₂).coeff 0 ≠ 0 ∧
    (f₁ * f₂).coeff 0 * (g₁ * g₂).coeff 0 = δ ∧
    ((g₁ * g₂ = frev (f₁ * f₂) ∧ UReg σ (f₁ * f₂) ∧ σ ((f₁ * f₂).coeff 0) = (f₁ * f₂).coeff 0 ∧
        (∃ p r : K[X], f₁ * f₂ = p * r ∧ IsCoprime p r ∧ 1 ≤ p.natDegree ∧
          ∀ t : Kˣ, ∃ c : Kˣ, σ (t * c ^ p.natDegree) = t * c ^ p.natDegree)) ∨
     (∃ (α : K) (h : K[X]), f₁ * f₂ = (X - C α) * h ∧ h.eval α ≠ 0 ∧
        g₁ * g₂ = (X - C (σ α)) * frev h ∧ UReg σ (f₁ * f₂) ∧ UReg σ (g₁ * g₂) ∧
        σ ((f₁ * f₂).coeff 0) = (f₁ * f₂).coeff 0))

end CFSG.LeanEval.Ore.SUn.Cell
