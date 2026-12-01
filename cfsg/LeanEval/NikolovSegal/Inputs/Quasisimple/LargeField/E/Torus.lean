module

public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.E.Basic

/-!
# Node `lf-E-torus`: one–parameter torus corrections inside `S`

Corpus: `simple_torus_root_conjugation` (`torusElt i t` acts on `xUnit j` by `t ^ cartan i j`, on
`yUnit j` by `t ^ (-cartan i j)`), `adjD`, `torusElt_mem_adjointGroup`.
A product `h = ∏ᵢ torusElt i (κ ^ nᵢ)` acts on `X_j` by `κ ^ (Σᵢ nᵢ cartan i j)`; for `E6, E7, E8`
the integer vector `n` with `Σᵢ nᵢ cartan i j = d · δ_{jk}` is a row of `d · cartan⁻¹`
(`d = 3, 2, 1` = det); verify by `decide` / explicit witness.
-/

public noncomputable section

namespace NikolovSegal.Quasisimple.LargeField.E

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

/-- `h` acts on `X_j` by `χ j` and on `Y_j` by `χ' j`. -/
@[expose] def TorAct (τ : Tag) (K : Type) [Field K] (h : adjointGroup τ K)
    (χ χ' : Fin τ.rank → K) : Prop :=
  ∀ (j : Fin τ.rank) (t : K), h * adjX τ K j t * h⁻¹ = adjX τ K j (χ j * t) ∧
    h * adjY τ K j t * h⁻¹ = adjY τ K j (χ' j * t)

theorem TorAct.mul {τ : Tag} {K : Type} [Field K] {h h' : adjointGroup τ K}
    {χ χ' ψ ψ' : Fin τ.rank → K}
    (H : TorAct τ K h χ χ') (H' : TorAct τ K h' ψ ψ') :
    TorAct τ K (h * h') (fun j => χ j * ψ j) (fun j => χ' j * ψ' j) := by
  intro j t
  have e : ∀ g : adjointGroup τ K, (h * h') * g * (h * h')⁻¹ = h * (h' * g * h'⁻¹) * h⁻¹ := by
    intro g; group
  rw [e, e, (H' j t).1, (H' j t).2, (H j _).1, (H j _).2]
  simp [mul_assoc]

theorem torAct_one (τ : Tag) (K : Type) [Field K] : TorAct τ K 1 (fun _ => 1) (fun _ => 1) := by
  intro j t; simp

theorem torAct_adjD (τ : Tag) (K : Type) [Field K] (i : Fin τ.rank) (s : Kˣ) :
    TorAct τ K (adjD τ K i s) (fun j => ((s ^ τ.cartan i j : Kˣ) : K))
      (fun j => ((s ^ (-τ.cartan i j) : Kˣ) : K)) := by
  intro j t
  obtain ⟨h1, h2⟩ := simple_torus_root_conjugation τ K i j s t
  exact ⟨Subtype.ext h1, Subtype.ext h2⟩

theorem torAct_congr {τ : Tag} {K : Type} [Field K] {h : adjointGroup τ K}
    {χ χ' ψ ψ' : Fin τ.rank → K}
    (H : TorAct τ K h χ χ') (e : χ = ψ) (e' : χ' = ψ') : TorAct τ K h ψ ψ' := e ▸ e' ▸ H

theorem torAct_prod (τ : Tag) (K : Type) [Field K] (r : ℕ) (f : Fin r → Fin τ.rank)
    (s : Fin r → Kˣ) :
    TorAct τ K (List.ofFn fun m => adjD τ K (f m) (s m)).prod
      (fun j => ∏ m, ((s m ^ τ.cartan (f m) j : Kˣ) : K))
      (fun j => ∏ m, ((s m ^ (-τ.cartan (f m) j) : Kˣ) : K)) := by
  induction r with
  | zero => simpa using torAct_one τ K
  | succ r ih =>
    rw [List.ofFn_succ, List.prod_cons]
    have := (torAct_adjD τ K (f 0) (s 0)).mul (ih (fun m => f m.succ) (fun m => s m.succ))
    refine torAct_congr this ?_ ?_ <;> funext j <;> simp [Fin.prod_univ_succ, mul_comm]

theorem prod_zpow_cartan {K : Type} [Field K] (r : ℕ) (b a : Fin r → ℤ) (κ : Kˣ) :
    (∏ m, (κ ^ b m) ^ a m : Kˣ) = κ ^ (∑ m, b m * a m) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ, ih (fun m => b m.succ) (fun m => a m.succ),
      zpow_add, zpow_mul]

theorem ex_torus_aux (τ : Tag) (d : ℕ) (B : Fin τ.rank → Fin τ.rank → ℤ)
    (hB : ∀ k j, ∑ i, B k i * τ.cartan i j = if j = k then (d : ℤ) else 0)
    (K : Type) [Field K] (k : Fin τ.rank) (κ : Kˣ) :
    ∃ h : adjointGroup τ K, ∀ (j : Fin τ.rank) (t : K),
      h * adjX τ K j t * h⁻¹ = adjX τ K j ((if j = k then ((κ ^ d : Kˣ) : K) else 1) * t) ∧
      h * adjY τ K j t * h⁻¹ = adjY τ K j ((if j = k then (((κ ^ d)⁻¹ : Kˣ) : K) else 1) * t) := by
  refine ⟨(List.ofFn fun m => adjD τ K (id m) (κ ^ B k m)).prod, fun j t => ?_⟩
  have H := torAct_prod τ K τ.rank id (fun m => κ ^ B k m) j t
  have e1 : (∏ m, (((κ ^ B k m) ^ τ.cartan m j : Kˣ) : K)) =
      if j = k then ((κ ^ d : Kˣ) : K) else 1 := by
    rw [← Units.coe_prod, prod_zpow_cartan, hB]
    split_ifs <;> simp
  have e2 : (∏ m, (((κ ^ B k m) ^ (-τ.cartan m j) : Kˣ) : K)) =
      if j = k then (((κ ^ d)⁻¹ : Kˣ) : K) else 1 := by
    rw [← Units.coe_prod]
    have : ∏ m, ((κ ^ B k m) ^ (-τ.cartan m j) : Kˣ) = (∏ m, (κ ^ B k m) ^ τ.cartan m j)⁻¹ := by
      rw [← Finset.prod_inv_distrib]; simp
    rw [this, prod_zpow_cartan, hB]
    split_ifs <;> simp
  simp only [id] at H
  rw [e1, e2] at H
  exact H

theorem ex_torus_cartan (τ : Tag) (hτ : IsE τ) : ∃ d : ℕ, 0 < d ∧ d ≤ 3 ∧
    ∃ B : Fin τ.rank → Fin τ.rank → ℤ,
      ∀ k j, ∑ i, B k i * τ.cartan i j = if j = k then (d : ℤ) else 0 := by
  rcases hτ with rfl | rfl | rfl
  · exact ⟨3, by norm_num, by norm_num, ![
      ![4, 3, 5, 6, 4, 2],
      ![3, 6, 6, 9, 6, 3],
      ![5, 6, 10, 12, 8, 4],
      ![6, 9, 12, 18, 12, 6],
      ![4, 6, 8, 12, 10, 5],
      ![2, 3, 4, 6, 5, 4]
    ], by decide +kernel⟩
  · exact ⟨2, by norm_num, by norm_num, ![
      ![4, 4, 6, 8, 6, 4, 2],
      ![4, 7, 8, 12, 9, 6, 3],
      ![6, 8, 12, 16, 12, 8, 4],
      ![8, 12, 16, 24, 18, 12, 6],
      ![6, 9, 12, 18, 15, 10, 5],
      ![4, 6, 8, 12, 10, 8, 4],
      ![2, 3, 4, 6, 5, 4, 3]
    ], by decide +kernel⟩
  · exact ⟨1, by norm_num, by norm_num, ![
      ![4, 5, 7, 10, 8, 6, 4, 2],
      ![5, 8, 10, 15, 12, 9, 6, 3],
      ![7, 10, 14, 20, 16, 12, 8, 4],
      ![10, 15, 20, 30, 24, 18, 12, 6],
      ![8, 12, 16, 24, 20, 15, 10, 5],
      ![6, 9, 12, 18, 15, 12, 8, 4],
      ![4, 6, 8, 12, 10, 8, 6, 3],
      ![2, 3, 4, 6, 5, 4, 3, 2]
    ], by decide +kernel⟩

/-- (`lf-E-torus`) There is `d ∈ {1,2,3}` such that for every simple root `k` and `κ ∈ Kˣ` there is
`h ∈ S` acting on `X_j` by `κ^d` if `j = k` and trivially otherwise (inversely on `Y_j`). -/
theorem ex_torus (τ : Tag) (hτ : IsE τ) : ∃ d : ℕ, 0 < d ∧ d ≤ 3 ∧ ∀ (K : Type) [Field K]
    (k : Fin τ.rank) (κ : Kˣ), ∃ h : adjointGroup τ K, ∀ (j : Fin τ.rank) (t : K),
      h * adjX τ K j t * h⁻¹ = adjX τ K j ((if j = k then ((κ ^ d : Kˣ) : K) else 1) * t) ∧
      h * adjY τ K j t * h⁻¹ = adjY τ K j ((if j = k then (((κ ^ d)⁻¹ : Kˣ) : K) else 1) * t) := by
  obtain ⟨d, h0, h3, B, hB⟩ := ex_torus_cartan τ hτ
  exact ⟨d, h0, h3, fun K _ k κ => ex_torus_aux τ d B hB K k κ⟩

end NikolovSegal.Quasisimple.LargeField.E
