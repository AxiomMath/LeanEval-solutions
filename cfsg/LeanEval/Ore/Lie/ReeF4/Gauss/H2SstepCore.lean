module

public import LeanEval.Ore.Lie.ReeF4.Gauss.H2StepS
public import LeanEval.Ore.Lie.ReeF4.Gauss.H2LeviN
public import LeanEval.Ore.Lie.ReeF4.Gauss.SzCoord

/-!
# `ree4_Sstep`, modulo P5 (coordinate-0 formula for `Y_S`-conjugation) and P6' (polynomial nonvanishing)

`ree4_Sstep_core` takes the two inputs as hypotheses `PsiS0` and `PolyTV`; `ree4_Sstep` in `H2Main`
is `ree4_Sstep_core` applied to the delivered P5/P6' results.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree CFSG.LieType.Simplicity
  CFSG.LeanEval.Ore.Ree4 CFSG.SectionRank.LargeRee CFSG.LieType.Ree.LargeReeInvolution
  CFSG.LieType.Ree.ReeTag

variable {m : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]

/-- The group element `y(t,v) = n X_S(t,v) n⁻¹ ∈ Y_S`. -/
@[expose] def yS (hK : Nat.card K = 2 ^ (2 * m + 1)) (t v : K) : reeFixed ReeTag.F4 K m :=
  relNrepHom K m (blockGen 1) * reeXS hK t v * (relNrepHom K m (blockGen 1))⁻¹

/-- The polynomial of P5 (coordinate 0 of `Y_S`-conjugation), as a function of the data. -/
@[expose] def psiS0 (m : ℕ) (a0 a3 a5 a9 t v : K) : K :=
  a0 + a3 * t + a5 * (t * largeReeSigma m t + v) +
    a9 * (t ^ 2 * largeReeSigma m t + t * v + largeReeSigma m v)

/-- **P5 input.** -/
@[expose] def PsiS0 (m : ℕ) (K : Type) [Field K] [Finite K] [CharP K ReeTag.F4.prime]
    (hK : Nat.card K = 2 ^ (2 * m + 1)) : Prop :=
  ∀ (t v : K) (x : Fin 12 → K), x 1 = 0 → x 2 = 0 →
    HasC0 hK (yS hK t v * ucElt hK x * (yS hK t v)⁻¹) (psiS0 m (x 0) (x 3) (x 5) (x 9) t v)

/-- **P6' input.** -/
@[expose] def PolyTV (m : ℕ) (K : Type) [Field K] : Prop :=
  ∀ a0 a3 a5 a9 : K, (a3 ≠ 0 ∨ a5 ≠ 0 ∨ a9 ≠ 0) → ∀ p₀ : K × K,
    ∃ t v : K, (t, v) ≠ p₀ ∧ psiS0 m a0 a3 a5 a9 t v ≠ 0

theorem yS_mem (hK : Nat.card K = 2 ^ (2 * m + 1)) (t v : K) : yS hK t v ∈ reeYS m K :=
  ⟨reeXS hK t v, (mem_blockX_one_iff_coord hK _).2 ⟨t, v, rfl⟩, rfl⟩

theorem yS_inj (hK : Nat.card K = 2 ^ (2 * m + 1)) {t v t₀ v₀ : K}
    (h : yS hK t v = yS hK t₀ v₀) : t = t₀ ∧ v = v₀ := by
  unfold yS at h
  have h1 : reeXS hK t v = reeXS hK t₀ v₀ := by
    have := mul_right_cancel (mul_left_cancel h)
    exact this
  have h2 := congrFun (ucElt_injective hK h1)
  exact ⟨by simpa using h2 1, by simpa using h2 2⟩

theorem ree4_Sstep_core (hm : 2 ≤ m) (hK : Nat.card K = 2 ^ (2 * m + 1))
    (hpsi : PsiS0 m K hK) (hpoly : PolyTV m K)
    {v t u q X : reeFixed ReeTag.F4 K m} {xq : Fin 12 → K}
    (hv : v ∈ reeF4V m K) (ht : t ∈ reeTorusPart ReeTag.F4 K m)
    (hq : q ∈ radS hK) (hX : X ∈ blockX (K := K) m 1) (hu : u = q * X) (hxq : q = ucElt hK xq)
    (hA : xq 3 ≠ 0 ∨ xq 5 ≠ 0 ∨ xq 9 ≠ 0) :
    ∃ (kk v' t' u' : reeFixed ReeTag.F4 K m) (b' : K), v' ∈ reeF4V m K ∧
      t' ∈ reeTorusPart ReeTag.F4 K m ∧ u' ∈ reeUnipPart ReeTag.F4 K m ∧ b' ≠ 0 ∧ HasC0 hK u' b' ∧
      kk * (v * t * u) * kk⁻¹ = v' * t' * u' := by
  obtain ⟨y₀, hy₀, n, hn, rfl⟩ := V_eq_YS_mul hK hv
  obtain ⟨y₁, hy₁, H⟩ := ree4_stepS hK (by omega) hy₀ hn rfl ht hq hX hu
  obtain ⟨xr, hxr, hq1, hq2⟩ := hq
  have hxx : xr = xq := ucElt_injective hK (hxr.symm.trans hxq)
  have hq1' : xq 1 = 0 := hxx ▸ hq1
  have hq2' : xq 2 = 0 := hxx ▸ hq2
  obtain ⟨x0, hx0, e0⟩ := (inv_mem hy₁ : y₁⁻¹ ∈ reeYS m K)
  obtain ⟨t₀, v₀, rfl⟩ := (mem_blockX_one_iff_coord hK _).1 hx0
  have e0' : yS hK t₀ v₀ = y₁⁻¹ := e0
  obtain ⟨t', v', hne, hF⟩ := hpoly (xq 0) (xq 3) (xq 5) (xq 9) hA (t₀, v₀)
  have hy' : (yS hK t' v')⁻¹ ∈ reeYS m K := inv_mem (yS_mem hK t' v')
  have hne' : (yS hK t' v')⁻¹ ≠ y₁ := by
    intro h
    have : yS hK t' v' = yS hK t₀ v₀ := by rw [e0', ← h, inv_inv]
    obtain ⟨h1, h2⟩ := yS_inj hK this
    exact hne (by rw [h1, h2])
  obtain ⟨kk, V'', T'', h, x', hV'', hT'', hh, hx', e⟩ := H _ hy' hne'
  rw [inv_inv] at e
  obtain ⟨z, hz, hz0⟩ := hpsi t' v' xq hq1' hq2'
  obtain ⟨ε, hε⟩ := stepS_c0 hK hh hx'
  have hC := hε z
  rw [← hz, ← hxq] at hC
  rw [hz0] at hC
  refine ⟨kk, V'', T'', _, _, hV'', hT'', ?_, ?_, hC, ?_⟩
  · obtain ⟨w, hw, -⟩ := hC; rw [hw]; exact ucElt_mem_unip hK w
  · exact mul_ne_zero ε.ne_zero hF
  · exact e

end CFSG.LeanEval.Ore
