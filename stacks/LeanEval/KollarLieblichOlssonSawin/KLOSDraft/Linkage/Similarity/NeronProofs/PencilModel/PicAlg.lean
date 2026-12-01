module

public import Mathlib

set_option maxSynthPendingDepth 3

/-!
# `PicAlg`: the group-theoretic bookkeeping of the `Cl(W)` computation (book 8.4.7 step (d))

Abstract version.  `A = Pic V`, `ClV`, `ClW` abelian groups, `cV : A → ClV` bijective (`Pic V = Cl V`),
`f : A → ClW` the composite `Pic V → Pic W → Cl W` (pullback along `π₁`), `η' i ∈ ClW` the classes of the
exceptional divisors `E_i`, `bcl β ∈ ClV` the classes of the *bad* prime divisors `β ∈ bad` of `V`
(those not met by `W`), `mrow β i` the multiplicity of `E_i` in `π₁^* β`, `jcl j ∈ ClV` the classes of
the `B_j`, `Mcol j i = M i j`.  The geometric facts `H1`–`H5` are the leaves of `PicLoc.lean`.
-/

@[expose] public noncomputable section

namespace KLOS.Lsim.PicAlg

open Finset

variable {A ClV ClW : Type*} [AddCommGroup A] [AddCommGroup ClV] [AddCommGroup ClW]
  {ι J : Type*} [DecidableEq ι] [Fintype J] {r : ℕ}

/-- The hypotheses `H1`–`H5` (each a leaf of `PicLoc.lean`). -/
structure Data (cV : A →+ ClV) (f : A →+ ClW) (η' : Fin r → ClW) (bad : Finset ι)
    (bcl : ι → ClV) (mrow : ι → Fin r → ℤ) (jcl : J → ClV) (Mcol : J → Fin r → ℤ) : Prop where
  /-- a relation `f y + Σ c_i η_i = 0` forces `[y]` into the span of the bad divisors. -/
  H1 : ∀ (y : A) (c : Fin r → ℤ), f y + ∑ i, c i • η' i = 0 →
    ∃ a : ι → ℤ, cV y = ∑ β ∈ bad, a β • bcl β
  H2 : ∀ β ∈ bad, ∀ y : A, cV y = bcl β → f y = ∑ i, mrow β i • η' i
  /-- the relations among the `η_i` are the rows of the principal divisors supported on `bad`. -/
  H3 : ∀ e : Fin r → ℤ, ∑ i, e i • η' i = 0 →
    ∃ n : ι → ℤ, ∑ β ∈ bad, n β • bcl β = 0 ∧ ∀ i, e i = ∑ β ∈ bad, n β * mrow β i
  H4 : ∀ j, ∃ β ∈ bad, jcl j = bcl β ∧ mrow β = Mcol j
  H5 : ∀ β ∈ bad, ∃ N : ℕ, 0 < N ∧ ∃ mm : J → ℤ, N • bcl β = ∑ j, mm j • jcl j ∧
    ∀ i, (N : ℤ) * mrow β i = ∑ j, mm j * Mcol j i

variable {cV : A →+ ClV} {f : A →+ ClW} {η' : Fin r → ClW} {bad : Finset ι}
    {bcl : ι → ClV} {mrow : ι → Fin r → ℤ} {jcl : J → ClV} {Mcol : J → Fin r → ℤ}

/-- `y = Σ a_β y_β` with `y_β` the lift of `bcl β`. -/
theorem f_eq (hb : Function.Bijective cV) (D : Data cV f η' bad bcl mrow jcl Mcol) (y : A) (a : ι → ℤ)
    (h : cV y = ∑ β ∈ bad, a β • bcl β) :
    f y = ∑ i, (∑ β ∈ bad, a β * mrow β i) • η' i := by
  classical
  have hs : ∀ β, ∃ yβ : A, β ∈ bad → cV yβ = bcl β := fun β => by
    obtain ⟨x, hx⟩ := hb.2 (bcl β); exact ⟨x, fun _ => hx⟩
  choose yb hyb using hs
  have hy : y = ∑ β ∈ bad, a β • yb β := by
    apply hb.1
    rw [h, map_sum]
    exact Finset.sum_congr rfl fun β hβ => by rw [map_zsmul, hyb β hβ]
  rw [hy, map_sum]
  simp only [map_zsmul]
  calc ∑ β ∈ bad, a β • f (yb β)
      = ∑ β ∈ bad, a β • ∑ i, mrow β i • η' i :=
        Finset.sum_congr rfl fun β hβ => by rw [D.H2 β hβ (yb β) (hyb β hβ)]
    _ = ∑ i, (∑ β ∈ bad, a β * mrow β i) • η' i := by
        simp only [Finset.smul_sum, Finset.sum_smul, smul_smul]
        rw [Finset.sum_comm]

theorem rel_abs (hb : Function.Bijective cV) (D : Data cV f η' bad bcl mrow jcl Mcol) (j : J) :
    ∃ y : A, f y = ∑ i, Mcol j i • η' i := by
  obtain ⟨β, hβ, h1, h2⟩ := D.H4 j
  obtain ⟨y, hy⟩ := hb.2 (jcl j)
  exact ⟨y, by rw [D.H2 β hβ y (hy.trans h1), h2]⟩

theorem relComplete_abs (hb : Function.Bijective cV) (D : Data cV f η' bad bcl mrow jcl Mcol) (y : A) (c : Fin r → ℤ)
    (h : f y + ∑ i, c i • η' i = 0) :
    ∃ n : J → ℚ, ∀ i, (c i : ℚ) = ∑ j, n j * (Mcol j i : ℚ) := by
  classical
  obtain ⟨a, ha⟩ := D.H1 y c h
  have hf := f_eq hb D y a ha
  have h' : ∑ i, (c i + ∑ β ∈ bad, a β * mrow β i) • η' i = 0 := by
    simp only [add_smul, Finset.sum_add_distrib]
    rw [← hf]; simpa [add_comm] using h
  obtain ⟨n, -, hn⟩ := D.H3 _ h'
  choose! N hN mm hbcl hrow using D.H5
  refine ⟨fun j => ∑ β ∈ bad, ((n β - a β : ℤ) : ℚ) * (mm β j : ℚ) / (N β : ℚ), fun i => ?_⟩
  have hc : c i = ∑ β ∈ bad, (n β - a β) * mrow β i := by
    have := hn i
    simp only [sub_mul, Finset.sum_sub_distrib]
    linarith
  have hrowQ : ∀ β ∈ bad, (mrow β i : ℚ) = ∑ j, (mm β j : ℚ) * (Mcol j i : ℚ) / (N β : ℚ) := by
    intro β hβ
    have h1 := hrow β hβ i
    have hN0 : (N β : ℚ) ≠ 0 := by exact_mod_cast (hN β hβ).ne'
    have h2 : (N β : ℚ) * mrow β i = ∑ j, (mm β j : ℚ) * (Mcol j i : ℚ) := by exact_mod_cast h1
    rw [← Finset.sum_div, ← h2]; field_simp
  calc (c i : ℚ) = ∑ β ∈ bad, ((n β - a β : ℤ) : ℚ) * (mrow β i : ℚ) := by exact_mod_cast hc
    _ = ∑ β ∈ bad, ((n β - a β : ℤ) : ℚ) * ∑ j, (mm β j : ℚ) * (Mcol j i : ℚ) / (N β : ℚ) :=
        Finset.sum_congr rfl fun β hβ => by rw [hrowQ β hβ]
    _ = _ := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun β _ => by ring

theorem ker_abs (hb : Function.Bijective cV) (D : Data cV f η' bad bcl mrow jcl Mcol) (y : A) (hy : f y = 0) :
    ∃ N : ℕ, 0 < N ∧ ∃ m : J → ℤ, (∀ i, ∑ j, m j * Mcol j i = 0) ∧
      N • cV y = ∑ j, m j • jcl j := by
  classical
  have h0 : f y + ∑ i, (0 : Fin r → ℤ) i • η' i = 0 := by simp [hy]
  obtain ⟨a, ha⟩ := D.H1 y 0 h0
  have hf := f_eq hb D y a ha
  rw [hy] at hf
  obtain ⟨n, hn0, hn⟩ := D.H3 _ hf.symm
  choose! N hN mm hbcl hrow using D.H5
  set Ntot : ℕ := ∏ β ∈ bad, N β with hNtot
  have hNpos : 0 < Ntot := Finset.prod_pos fun β hβ => hN β hβ
  have hdiv : ∀ β ∈ bad, ∃ K : ℕ, Ntot = K * N β := fun β hβ =>
    ⟨∏ x ∈ bad.erase β, N x, by rw [hNtot, mul_comm, Finset.mul_prod_erase bad N hβ]⟩
  choose! K hK using hdiv
  refine ⟨Ntot, hNpos, fun j => ∑ β ∈ bad, (a β - n β) * (K β : ℤ) * mm β j, fun i => ?_, ?_⟩
  · have e1 : ∑ j, (∑ β ∈ bad, (a β - n β) * (K β : ℤ) * mm β j) * Mcol j i =
        ∑ β ∈ bad, (a β - n β) * (K β : ℤ) * ∑ j, mm β j * Mcol j i := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun j _ => by ring
    rw [e1]
    have e2 : ∀ β ∈ bad, (a β - n β) * (K β : ℤ) * ∑ j, mm β j * Mcol j i =
        (Ntot : ℤ) * ((a β - n β) * mrow β i) := by
      intro β hβ
      rw [← hrow β hβ i, hK β hβ]; push_cast; ring
    rw [Finset.sum_congr rfl e2, ← Finset.mul_sum, mul_eq_zero]
    right
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [hn i, sub_self]
  · have hz : ∑ β ∈ bad, n β • bcl β = 0 := hn0
    have e3 : Ntot • cV y = Ntot • ∑ β ∈ bad, (a β - n β) • bcl β := by
      rw [ha]
      congr 1
      simp only [sub_smul, Finset.sum_sub_distrib, hz, sub_zero]
    rw [e3, Finset.smul_sum]
    have e4 : ∀ β ∈ bad, Ntot • (a β - n β) • bcl β =
        ((a β - n β) * (K β : ℤ)) • ∑ j, mm β j • jcl j := by
      intro β hβ
      rw [← hbcl β hβ, hK β hβ]
      have : ∀ (c : ℤ) (x : ClV) (k l : ℕ), (k * l) • c • x = (c * (k : ℤ)) • l • x := by
        intro c x k l
        simp only [← Nat.cast_smul_eq_nsmul ℤ, smul_smul]; push_cast; ring_nf
      exact this _ _ _ _
    rw [Finset.sum_congr rfl e4]
    simp only [Finset.smul_sum, Finset.sum_smul, smul_smul]
    rw [Finset.sum_comm]

end KLOS.Lsim.PicAlg

end
