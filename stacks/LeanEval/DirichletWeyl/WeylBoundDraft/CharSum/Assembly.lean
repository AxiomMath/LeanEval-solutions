module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Bridge
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FrobeniusData
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.EulerAssembly
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.AbstractBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.EulerFromCounts

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# CS assembly: the fibre-form bound from Frobenius data (BLUEPRINT-CS.md, top level)

The cohomological proof of `|Σ_r ψ(r) χ(1-r) I_χ(r)| ≤ 2p` is split into three named inputs, the
rest is proved here:

* `exists_frobeniusData` (**sheaf theory**, sorried): Kummer sheaf `L'` on `X' = {r(r-1)w(w-1)(rw-1)
≠ 0}` over `𝔽_p` (nodes K0–K4), trace formula over every `𝔽_{p^n}` (T3, with `Frob_{𝔽_{p^n}} =
Frob^n`), Weil II weights (T4), and the vanishing `H^i_c = 0` for `i ≠ 2` (PV: V0–V4 via the lisse
rank-2 sheaf of BLUEPRINT-CS-L1.md).  Packaged as the purely linear-algebraic structure
`FrobeniusData`.
* `totalMult_liftedSum_eq_two` (**Euler characteristic**, CharSum/EulerAssembly.lean; route
notes/CS-E3.md): the total multiplicity of the exponential polynomial `n ↦ S_n` is `2`.  This is a
statement about character sums only.
* `liftedSum_one` (elementary, sorried): over `𝔽_{p^1} ≅ ℤ/p` the lifted sum is the prime-field
fibre sum.

`fibreFormBound` then follows from `alternating_finrank_eq_sum_coeff` (dim `H²_c = 2`) and
`norm_altTrace_le`.
-/

@[expose] public section

noncomputable section

namespace DirichletWeylBound.CharSum.Assembly

open Module

variable {p : ℕ} [Fact p.Prime]

/-- **Sheaf-theoretic input** (nodes K0–K4, T1–T4, PV of BLUEPRINT-CS.md; BLUEPRINT-CS-L1.md for
PV). -/
theorem exists_frobeniusData (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (χ ψ : MulChar (ZMod p) ℂ)
    (hχ : χ ≠ 1) (hψ : ψ ≠ 1) : Nonempty (FrobeniusData p χ ψ) :=
  Sheaf.exists_frobeniusData_of_liftedSum hp χ ψ hχ hψ (liftedSum_eq_kummerSum χ ψ)

/-- Over `𝔽_{p^1} ≅ ℤ/p` (norm = identity) the lifted sum is the prime-field fibre-form sum. -/
theorem liftedSum_one (χ ψ : MulChar (ZMod p) ℂ) :
    liftedSum χ ψ 1 = ∑ r : ZMod p, ψ r * χ (1 - r) * fibreSum χ r := by
  classical
  let e : GaloisField p 1 ≃+* ZMod p := (GaloisField.equivZmodP (p := p)).toRingEquiv
  have hN : ∀ x : GaloisField p 1, Algebra.norm (ZMod p) x = e x := fun x => by
    rw [← Algebra.norm_eq_of_algEquiv (GaloisField.equivZmodP (p := p)) x, Algebra.norm_self]
    rfl
  have hl : ∀ (c : MulChar (ZMod p) ℂ) (x : GaloisField p 1), liftChar c 1 x = c (e x) := by
    intro c x
    by_cases hx : IsUnit x
    · obtain ⟨u, rfl⟩ := hx
      have hu : IsUnit (e u) := (Units.isUnit u).map e
      rw [liftChar, MulChar.ofUnitHom_coe]
      simp only [MonoidHom.comp_apply, Units.map_mk, MulChar.coe_toUnitHom]
      simp [hN]
    · have : ¬ IsUnit (e x) := fun h => hx (by simpa using h.map e.symm)
      rw [MulChar.map_nonunit _ hx, MulChar.map_nonunit _ this]
  unfold liftedSum
  refine Fintype.sum_equiv e.toEquiv _ _ fun r => ?_
  have hf : fibreSum (liftChar χ 1) r = fibreSum χ (e r) := by
    unfold fibreSum
    refine Fintype.sum_equiv e.toEquiv _ _ fun w => ?_
    simp [hl, e.map_sub, e.map_mul]
  simp only [hl, hf, RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe, map_sub, map_one]

/-- From Frobenius data: `dim H²_c = 2`. -/
theorem finrank_two (hp : p ≠ 2) {χ ψ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) (hψ : ψ ≠ 1)
    (D : FrobeniusData p χ ψ) : 2 ∈ D.s ∧ finrank D.E (D.V 2) = 2 := by
  classical
  -- Frobenius eigenvalues are the roots of the characteristic polynomials: an exponential
  -- polynomial
  obtain ⟨T, m, -, hT0, hn, -⟩ := exists_expPoly_of_traces D.ι D.s D.V D.F ∅ (by simp)
  have halt := alternating_finrank_eq_sum_coeff D.ι D.s D.V D.F (fun x : T => m x)
      (fun x : T => (x : ℂ))
    (fun x => hT0 x x.2) (fun n hn1 => by
      rw [Finset.sum_coe_sort T (fun x => m x * x ^ n), ← hn n])
  have htwo := totalMult_liftedSum_eq_two p hp χ ψ hχ hψ (fun x : T => m x) (fun x : T => (x : ℂ))
    (fun x => hT0 x x.2) (fun n hn1 => by
      rw [← D.trace_formula n hn1, Finset.sum_coe_sort T (fun x => m x * x ^ n), ← hn n])
  rw [htwo] at halt
  have hsum : ∑ i ∈ D.s, (-1 : ℂ) ^ i * (finrank D.E (D.V i) : ℂ) =
      if 2 ∈ D.s then (finrank D.E (D.V 2) : ℂ) else 0 := by
    rw [← Finset.sum_filter_add_sum_filter_not D.s (· = 2)]
    have h0 : ∑ i ∈ D.s.filter (fun i => ¬ i = 2), (-1 : ℂ) ^ i * (finrank D.E (D.V i) : ℂ) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [Finset.mem_filter] at hi
        rw [D.vanishing i hi.1 hi.2]; simp
    rw [h0, add_zero]
    split_ifs with h2
    · have : D.s.filter (· = 2) = {2} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ h2, h⟩⟩
      rw [this, Finset.sum_singleton]; simp
    · have : D.s.filter (· = 2) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hx hx2; exact h2 (hx2 ▸ hx)
      rw [this, Finset.sum_empty]
  rw [hsum] at halt
  split_ifs at halt with h2
  · exact ⟨h2, by exact_mod_cast halt⟩
  · norm_num at halt

/-- **The fibre-form bound** `‖Σ_r ψ(r) χ(1-r) I_χ(r)‖ ≤ 2p`, from the three inputs. -/
theorem fibreFormBound : FibreFormBound := by
  intro p _ hp χ ψ hχ hψ
  obtain ⟨D⟩ := exists_frobeniusData p hp χ ψ hχ hψ
  have h2 := finrank_two hp hχ hψ D
  rw [← liftedSum_one, ← D.trace_formula 1 le_rfl]
  have hb := norm_altTrace_le D.ι D.V (fun i => (D.F i : D.V i →ₗ[D.E] D.V i)) D.s p
    (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) D.vanishing D.weights
  simp only [pow_one]
  rw [h2.2] at hb
  simpa using hb

end DirichletWeylBound.CharSum.Assembly
