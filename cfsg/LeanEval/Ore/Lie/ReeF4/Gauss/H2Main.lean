module

public import LeanEval.Ore.Lie.ReeF4.Gauss.H2FixA
public import LeanEval.Ore.Lie.ReeF4.Gauss.H2Swap
public import LeanEval.Ore.Lie.ReeF4.Gauss.H2Prop
public import LeanEval.Ore.Lie.ReeF4.Gauss.H2Psi
public import LeanEval.Ore.Lie.ReeF4.Gauss.H2SstepCore
public import LeanEval.Ore.Lie.ReeF4.Gauss.H2Final
public import LeanEval.Ore.Lie.ReeF4.Gauss.H2Torus0
public import LeanEval.Ore.Lie.ReeF4.Gauss.SzCoord
public import LeanEval.Ore.Lie.ReeF4.Gauss.H2FixAAux
public import LeanEval.Ore.Lie.ReeF4.Gauss.H2LeviN
public import LeanEval.Ore.Lie.ReeF4.Gauss.H2LeviT
public import LeanEval.Ore.Lie.ReeF4.Gauss.Defs0
public import LeanEval.Ore.Lie.ReeF4.Gauss.H2AStr
public import LeanEval.Ore.Lie.ReeF4.Gauss.H2DescentDefs
public import LeanEval.Ore.Lie.ReeF4.Gauss.H2DescStepA
public import LeanEval.Ore.Lie.ReeF4.Gauss.H2Descent
public import LeanEval.Ore.Lie.ReeF4.Gauss.H2DescStepS

/-!
# `ree4_h2`: assembly (P8)

`ree4_h2_deg` (A-degenerate states with `u ≠ 1`) is the core, built from P4b (S-step), P5 (`Ψ` formulas),
P6 (`Φ` nonvanishing) and P7 (descent); everything else is assembled here.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree CFSG.LieType.Simplicity
  CFSG.LeanEval.Ore.Ree4 CFSG.SectionRank.LargeRee

variable {m : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]

/-- A-degenerate state. -/
@[expose] def ADeg (hK : Nat.card K = 2 ^ (2 * m + 1)) (v t u : reeFixed ReeTag.F4 K m) : Prop :=
  v ∈ negA hK (m := m) ∧ u ∈ radA hK ∧ ∀ x : K, t * reeUA hK x * t⁻¹ = reeUA hK x

/-- **(P0, torus-only state)** a nontrivial torus element does not centralise `V`. -/
theorem ree4_torus_not_centralise_V (hK : Nat.card K = 2 ^ (2 * m + 1)) {t : reeFixed ReeTag.F4 K m}
    (ht : t ∈ reeTorusPart ReeTag.F4 K m) (ht1 : t ≠ 1) :
    ∃ y ∈ reeF4V m K, t * y * t⁻¹ ≠ y := by
  exact ree4_torus_not_centralise_V' hK ht ht1

/-- **(S-step, P4b + P5 + P6')** If the `radS`-part `q` of `u = q X` has a nonzero A-string coordinate, one
`Y_S`-step gives `x0 ≠ 0`.  (Valid for every state, no A-degeneracy needed.) -/
theorem ree4_Sstep (hm : 2 ≤ m) (hK : Nat.card K = 2 ^ (2 * m + 1))
    {v t u q X : reeFixed ReeTag.F4 K m} {xq : Fin 12 → K}
    (hv : v ∈ reeF4V m K) (ht : t ∈ reeTorusPart ReeTag.F4 K m)
    (hq : q ∈ radS hK) (hX : X ∈ blockX (K := K) m 1) (hu : u = q * X) (hxq : q = ucElt hK xq)
    (hA : AStr xq) :
    ∃ (kk v' t' u' : reeFixed ReeTag.F4 K m) (b' : K), v' ∈ reeF4V m K ∧
      t' ∈ reeTorusPart ReeTag.F4 K m ∧ u' ∈ reeUnipPart ReeTag.F4 K m ∧ b' ≠ 0 ∧ HasC0 hK u' b' ∧
      kk * (v * t * u) * kk⁻¹ = v' * t' * u' :=
  ree4_Sstep_core hm hK (fun t v x h1 h2 => psiS0_spec hK t v x h1 h2)
    (fun a0 a3 a5 a9 hA p₀ => ree4_exists_tv hm hK a0 a3 a5 a9 hA p₀) hv ht hq hX hu hxq hA

/-- **(AStr transfer)** the A-string of `u = q X` (`q ∈ radS`, `X ∈ X_S`) vanishes iff that of `q` does. -/
theorem ree4_AStr_mul_XS (hK : Nat.card K = 2 ^ (2 * m + 1)) {q X : reeFixed ReeTag.F4 K m}
    (hq : q ∈ radS hK) (hX : X ∈ blockX (K := K) m 1) {xq xu : Fin 12 → K}
    (h0 : xq 0 = 0) (hq' : q = ucElt hK xq) (hu : q * X = ucElt hK xu) :
    AStr xu ↔ AStr xq := by
  obtain ⟨x, hx, hx1, hx2⟩ := hq
  have hxq : x = xq := ucElt_injective hK (hx.symm.trans hq')
  subst hxq
  exact ree4_AStr_mul_XS_proof hK hX hx1 hx2 hq' hu

/-- Exit lemma for A-string: a state whose `u` has nonzero A-string coordinates is finished. -/
theorem ree4_h2_AStr (hm : 2 ≤ m) (hK : Nat.card K = 2 ^ (2 * m + 1)) {v t u : reeFixed ReeTag.F4 K m}
    {x : Fin 12 → K} (hv : v ∈ reeF4V m K) (ht : t ∈ reeTorusPart ReeTag.F4 K m)
    (hu : u = ucElt hK x) (hx0 : x 0 = 0) (hA : AStr x) :
    ∃ (kk v' t' u' : reeFixed ReeTag.F4 K m) (b' : K), v' ∈ reeF4V m K ∧
      t' ∈ reeTorusPart ReeTag.F4 K m ∧ u' ∈ reeUnipPart ReeTag.F4 K m ∧ b' ≠ 0 ∧ HasC0 hK u' b' ∧
      kk * (v * t * u) * kk⁻¹ = v' * t' * u' := by
  have huU : u ∈ reeUnipPart ReeTag.F4 K m := hu ▸ ucElt_mem_unip hK x
  obtain ⟨q, hq, a, b, hqX⟩ := unip_eq_radS_mul hK huU
  have hX : reeXS hK a b ∈ blockX (K := K) m 1 :=
    (mem_blockX_one_iff_coord hK _).2 ⟨a, b, rfl⟩
  obtain ⟨xq, hqe, hq1, hq2⟩ := hq
  have hu2 : q * reeXS hK a b = ucElt hK x := hqX.symm.trans hu
  have hq0 : xq 0 = 0 := by
    have h1 : ucElt hK (mulCoord m xq (Pi.single 1 a + Pi.single 2 b)) = ucElt hK x := by
      rw [← ucElt_mul hK, ← hqe]; exact hu2
    have h2 := congrFun (ucElt_injective hK h1) 0
    rw [ree4_c0_mul] at h2
    simpa [hx0] using h2
  have hA' : AStr xq := by
    have := ree4_AStr_mul_XS hK (q := q) (X := reeXS hK a b) ⟨xq, hqe, hq1, hq2⟩ hX hq0 hqe hu2
    exact this.1 hA
  exact ree4_Sstep hm hK hv ht ⟨xq, hqe, hq1, hq2⟩ hX hqX hqe hA'

/-- States with `u ∈ radA` and (S-block or A-string) nonzero: finished. -/
theorem ree4_h2_exit (hm : 2 ≤ m) (hK : Nat.card K = 2 ^ (2 * m + 1)) {v t u : reeFixed ReeTag.F4 K m}
    {x : Fin 12 → K} (hdeg : ADeg hK v t u) (hv : v ∈ reeF4V m K) (ht : t ∈ reeTorusPart ReeTag.F4 K m)
    (hu : u = ucElt hK x) (hx0 : x 0 = 0) (hex : x 1 ≠ 0 ∨ x 2 ≠ 0 ∨ AStr x) :
    ∃ (kk v' t' u' : reeFixed ReeTag.F4 K m) (b' : K), v' ∈ reeF4V m K ∧
      t' ∈ reeTorusPart ReeTag.F4 K m ∧ u' ∈ reeUnipPart ReeTag.F4 K m ∧ b' ≠ 0 ∧ HasC0 hK u' b' ∧
      kk * (v * t * u) * kk⁻¹ = v' * t' * u' := by
  by_cases hA : AStr x
  · exact ree4_h2_AStr hm hK hv ht hu hx0 hA
  · have hS : x 1 ≠ 0 ∨ x 2 ≠ 0 := by
      rcases hex with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h hA
    have hx3 : x 3 = 0 := by by_contra h; exact hA (Or.inl h)
    have hx5 : x 5 = 0 := by by_contra h; exact hA (Or.inr (Or.inl h))
    obtain ⟨s, x', he, e0, e1, e2, e35⟩ := ree4_propagate hK x hx3 hx5 hS
    have hv' : reeUA hK s * v * (reeUA hK s)⁻¹ ∈ reeF4V m K :=
      negA_le_V hK (negA_conj_UA hK s hdeg.1)
    obtain ⟨kk, v', t', u', b', h1, h2, h3, h4, h5, h6⟩ := ree4_h2_AStr hm hK (v := reeUA hK s * v * (reeUA hK s)⁻¹)
      (t := t) (u := ucElt hK x') hv' ht rfl (by rw [e0]; exact hx0) (by
        rcases e35 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h))
    have hcomm' : t * reeUA hK s * t⁻¹ = reeUA hK s := hdeg.2.2 s
    have hc : reeUA hK s * t = t * reeUA hK s := by
      calc reeUA hK s * t = (t * reeUA hK s * t⁻¹) * t := by rw [hcomm']
        _ = t * reeUA hK s := by group
    have hUt : reeUA hK s * t * (reeUA hK s)⁻¹ = t := by rw [hc]; group
    refine ⟨kk * reeUA hK s, v', t', u', b', h1, h2, h3, h4, h5, ?_⟩
    calc kk * reeUA hK s * (v * t * u) * (kk * reeUA hK s)⁻¹
        = kk * ((reeUA hK s * v * (reeUA hK s)⁻¹) * (reeUA hK s * t * (reeUA hK s)⁻¹) *
            (reeUA hK s * u * (reeUA hK s)⁻¹)) * kk⁻¹ := by group
      _ = kk * ((reeUA hK s * v * (reeUA hK s)⁻¹) * t * ucElt hK x') * kk⁻¹ := by
          rw [hUt, hu, he]
      _ = v' * t' * u' := h6

/-- States with `u ≠ 1`, given the A-degenerate case for `u` satisfying `P` (and the same `t`). -/
theorem ree4_h2_ne_of (hm : 2 ≤ m) (hK : Nat.card K = 2 ^ (2 * m + 1)) {v t u : reeFixed ReeTag.F4 K m}
    (P : reeFixed ReeTag.F4 K m → Prop) (hP : P u)
    (H : ∀ v u : reeFixed ReeTag.F4 K m, v ∈ reeF4V m K → u ∈ reeUnipPart ReeTag.F4 K m → P u →
      ADeg hK v t u → u ≠ 1 →
      ∃ (kk v' t' u' : reeFixed ReeTag.F4 K m) (b' : K), v' ∈ reeF4V m K ∧
        t' ∈ reeTorusPart ReeTag.F4 K m ∧ u' ∈ reeUnipPart ReeTag.F4 K m ∧ b' ≠ 0 ∧ HasC0 hK u' b' ∧
        kk * (v * t * u) * kk⁻¹ = v' * t' * u')
    (hv : v ∈ reeF4V m K) (ht : t ∈ reeTorusPart ReeTag.F4 K m) (hu : u ∈ reeUnipPart ReeTag.F4 K m)
    (hu1 : u ≠ 1) :
    ∃ (kk v' t' u' : reeFixed ReeTag.F4 K m) (b' : K), v' ∈ reeF4V m K ∧
      t' ∈ reeTorusPart ReeTag.F4 K m ∧ u' ∈ reeUnipPart ReeTag.F4 K m ∧ b' ≠ 0 ∧ HasC0 hK u' b' ∧
      kk * (v * t * u) * kk⁻¹ = v' * t' * u' := by
  by_cases hd : ADeg hK v t u
  · exact H v u hv hu hP hd hu1
  · -- A nondegenerate: `fixA`
    obtain ⟨c, n, hn, hV⟩ := Ree4.V_eq_Y_mul hK hv
    obtain ⟨q, hq, b, hU⟩ := Ree4.unip_eq_radA_mul hK hu
    obtain ⟨e, he1, -⟩ := uc_conj_torus (m := m) (K := K) hK
    obtain ⟨a, b₀, hab⟩ := he1 t ht
    set ε : Kˣ := a ^ (e 0).1 * b₀ ^ (e 0).2 with hεdef
    have hε : ∀ x : K, t * reeUA hK x * t⁻¹ = reeUA hK ((ε : K) * x) := by
      intro x
      unfold reeUA
      rw [hab]
      congr 1
      funext k
      by_cases hk : k = 0
      · subst hk; simp [hεdef]
      · simp [Pi.single_apply, hk]
    refine ree4_fixA hK hm (V := v) (T := t) (U := u) (n := n) (q := q) (b := b) (c := c)
      (ε := ε) hn hV ht hq hU hε ?_
    rintro ⟨hb0, hc0, hε1⟩
    apply hd
    refine ⟨?_, ?_, fun x => ?_⟩
    · have : reeF4Y hK c = 1 := by
        subst hc0
        unfold reeF4Y
        rw [show (Pi.single 0 (0 : K) : Fin 12 → K) = 0 from by simp, ucElt_zero hK]
        group
      rw [hV, this, one_mul]; exact hn
    · rw [hU, hb0]
      rw [show (Pi.single 0 (0 : K) : Fin 12 → K) = 0 from by simp, ucElt_zero hK, mul_one]
      exact hq
    · rw [hε x, hε1, one_mul]


/-- **(core)** A-degenerate state with `u ≠ 1`: induction on the descent measure. -/
theorem ree4_h2_deg (hm : 2 ≤ m) (hK : Nat.card K = 2 ^ (2 * m + 1)) {v t u : reeFixed ReeTag.F4 K m}
    (hv : v ∈ reeF4V m K) (ht : t ∈ reeTorusPart ReeTag.F4 K m) (hu : u ∈ reeUnipPart ReeTag.F4 K m)
    (hdeg : ADeg hK v t u) (hu1 : u ≠ 1) :
    ∃ (kk v' t' u' : reeFixed ReeTag.F4 K m) (b' : K), v' ∈ reeF4V m K ∧
      t' ∈ reeTorusPart ReeTag.F4 K m ∧ u' ∈ reeUnipPart ReeTag.F4 K m ∧ b' ≠ 0 ∧ HasC0 hK u' b' ∧
      kk * (v * t * u) * kk⁻¹ = v' * t' * u' := by
  obtain ⟨x, rfl⟩ := exists_ucElt_eq hK hu
  obtain ⟨y, hyx, hy⟩ := hdeg.2.1
  have hx0 : x 0 = 0 := by
    have := ucElt_injective hK hyx
    rw [this]; exact hy
  clear hu hy hyx
  induction h : ree4Stage x using Nat.strong_induction_on generalizing v x with
  | _ n ih =>
    by_cases hex : x 1 ≠ 0 ∨ x 2 ≠ 0 ∨ AStr x
    · exact ree4_h2_exit hm hK hdeg hv ht rfl hx0 hex
    · push Not at hex
      obtain ⟨hx1, hx2, hxA⟩ := hex
      have hxne : x ≠ 0 := fun e => hu1 (by rw [e, ucElt_zero hK])
      by_cases hst1 : ree4Stage x = 1
      · -- stage 1: a `Y_S` move gives `x' 10 ≠ 0`; the new state is no longer `A`-degenerate in general
        obtain ⟨y, hyS, x', he, e0, e10⟩ := ree4_descent_stepS hm hK hx0 hx1 hx2 hxA hst1
        have hyV : y ∈ reeF4V m K := (sz_gauss_reeYS (by omega) hK).1 hyS
        have hv'' : y * v * (t * y⁻¹ * t⁻¹) ∈ reeF4V m K :=
          mul_mem (mul_mem hyV hv) (torus_conj_V ht (inv_mem hyV))
        have hx'1 : ucElt hK x' ≠ 1 := by
          intro e
          have : x' = 0 := ucElt_injective hK (e.trans (ucElt_zero hK).symm)
          exact e10 (by rw [this]; rfl)
        have hconj : y * (v * t * ucElt hK x) * y⁻¹ = (y * v * (t * y⁻¹ * t⁻¹)) * t * ucElt hK x' := by
          rw [← he]; group
        obtain ⟨kk, v₂, t₂, u₂, b₂, r1, r2, r3, r4, r5, r6⟩ :=
          ree4_h2_ne_of hm hK (v := y * v * (t * y⁻¹ * t⁻¹)) (t := t) (u := ucElt hK x')
            (fun u => ∃ x'' : Fin 12 → K, u = ucElt hK x'' ∧ x'' 0 = 0 ∧ x'' 10 ≠ 0) ⟨x', rfl, e0, e10⟩
            (fun v₁ u₁ hv₁ hu₁ hP hd hu₁1 => by
              obtain ⟨x'', rfl, h0, h10⟩ := hP
              exact ih 0 (by
                have : ree4Stage x = 1 := hst1
                omega) (v := v₁) (x := x'') hv₁ hd hu₁1 h0 (by
                  unfold ree4Stage; simp [h10]))
            hv'' ht (ucElt_mem_unip hK x') hx'1
        refine ⟨kk * y, v₂, t₂, u₂, b₂, r1, r2, r3, r4, r5, ?_⟩
        calc kk * y * (v * t * ucElt hK x) * (kk * y)⁻¹
            = kk * (y * (v * t * ucElt hK x) * y⁻¹) * kk⁻¹ := by group
          _ = _ := by rw [hconj]; exact r6
      obtain ⟨w, x', he, e0, hex'⟩ := ree4_descent_stepA hm hK hx0 hx1 hx2 hxA hxne hst1
      -- new state
      have hY : t * reeF4Y hK w * t⁻¹ = reeF4Y hK w := by
        have hwinv : (reeLongRep ReeTag.F4 K m)⁻¹ = reeLongRep ReeTag.F4 K m :=
          inv_eq_of_mul_eq_one_right (longRep_sq (K := K) (m := m))
        have h1 : (reeLongRep ReeTag.F4 K m)⁻¹ * t * reeLongRep ReeTag.F4 K m = t⁻¹ := by
          have := longRep_conj_torus ht
          rw [hwinv] at this ⊢
          exact this
        have h2 : t⁻¹ * reeUA hK w * t = reeUA hK w := by
          have e : t * reeUA hK w * t⁻¹ = reeUA hK w := hdeg.2.2 w
          calc t⁻¹ * reeUA hK w * t = t⁻¹ * (t * reeUA hK w * t⁻¹) * t := by rw [e]
            _ = reeUA hK w := by group
        calc t * reeF4Y hK w * t⁻¹
            = reeLongRep ReeTag.F4 K m * (((reeLongRep ReeTag.F4 K m)⁻¹ * t * reeLongRep ReeTag.F4 K m) *
                reeUA hK w * ((reeLongRep ReeTag.F4 K m)⁻¹ * t * reeLongRep ReeTag.F4 K m)⁻¹) *
                (reeLongRep ReeTag.F4 K m)⁻¹ := by unfold reeF4Y reeUA; group
          _ = reeLongRep ReeTag.F4 K m * (t⁻¹ * reeUA hK w * t) * (reeLongRep ReeTag.F4 K m)⁻¹ := by
              rw [h1]; group
          _ = reeF4Y hK w := by rw [h2]; rfl
      have hcomm : reeF4Y hK w * t = t * reeF4Y hK w := by
        calc reeF4Y hK w * t = (t * reeF4Y hK w * t⁻¹) * t := by rw [hY]
          _ = t * reeF4Y hK w := by group
      have hconj : reeF4Y hK w * (v * t * ucElt hK x) * (reeF4Y hK w)⁻¹ =
          (reeF4Y hK w * v * (reeF4Y hK w)⁻¹) * t * ucElt hK x' := by
        have : reeF4Y hK w * t * (reeF4Y hK w)⁻¹ = t := by rw [hcomm]; group
        calc reeF4Y hK w * (v * t * ucElt hK x) * (reeF4Y hK w)⁻¹
            = (reeF4Y hK w * v * (reeF4Y hK w)⁻¹) * (reeF4Y hK w * t * (reeF4Y hK w)⁻¹) *
                (reeF4Y hK w * ucElt hK x * (reeF4Y hK w)⁻¹) := by group
          _ = _ := by rw [this, he]
      have hv' : reeF4Y hK w * v * (reeF4Y hK w)⁻¹ ∈ reeF4V m K :=
        negA_le_V hK (negA_conj_Y hK w hdeg.1)
      have hdeg' : ADeg hK (reeF4Y hK w * v * (reeF4Y hK w)⁻¹) t (ucElt hK x') :=
        ⟨negA_conj_Y hK w hdeg.1, ⟨x', rfl, e0⟩, hdeg.2.2⟩
      have hu1' : ucElt hK x' ≠ 1 := by
        intro e
        apply hu1
        have h3 : reeF4Y hK w * ucElt hK x * (reeF4Y hK w)⁻¹ = 1 := he.trans e
        calc ucElt hK x = (reeF4Y hK w)⁻¹ * (reeF4Y hK w * ucElt hK x * (reeF4Y hK w)⁻¹) *
                reeF4Y hK w := by group
          _ = 1 := by rw [h3]; group
      have wrap : ∀ {v₂ t₂ u₂ : reeFixed ReeTag.F4 K m} {b₂ : K} {kk : reeFixed ReeTag.F4 K m},
          kk * ((reeF4Y hK w * v * (reeF4Y hK w)⁻¹) * t * ucElt hK x') * kk⁻¹ = v₂ * t₂ * u₂ →
          kk * (reeF4Y hK w * (v * t * ucElt hK x) * (reeF4Y hK w)⁻¹) * kk⁻¹ = v₂ * t₂ * u₂ := by
        intro v₂ t₂ u₂ b₂ kk h
        rw [hconj]; exact h
      rcases hex' with h | h | h | hlt
      · obtain ⟨kk, v'', t'', u'', b'', r1, r2, r3, r4, r5, r6⟩ :=
          ree4_h2_exit hm hK hdeg' hv' ht rfl e0 (Or.inl h)
        refine ⟨kk * reeF4Y hK w, v'', t'', u'', b'', r1, r2, r3, r4, r5, ?_⟩
        have := wrap (b₂ := b'') r6
        calc kk * reeF4Y hK w * (v * t * ucElt hK x) * (kk * reeF4Y hK w)⁻¹
            = kk * (reeF4Y hK w * (v * t * ucElt hK x) * (reeF4Y hK w)⁻¹) * kk⁻¹ := by group
          _ = _ := this
      · obtain ⟨kk, v'', t'', u'', b'', r1, r2, r3, r4, r5, r6⟩ :=
          ree4_h2_exit hm hK hdeg' hv' ht rfl e0 (Or.inr (Or.inl h))
        refine ⟨kk * reeF4Y hK w, v'', t'', u'', b'', r1, r2, r3, r4, r5, ?_⟩
        have := wrap (b₂ := b'') r6
        calc kk * reeF4Y hK w * (v * t * ucElt hK x) * (kk * reeF4Y hK w)⁻¹
            = kk * (reeF4Y hK w * (v * t * ucElt hK x) * (reeF4Y hK w)⁻¹) * kk⁻¹ := by group
          _ = _ := this
      · obtain ⟨kk, v'', t'', u'', b'', r1, r2, r3, r4, r5, r6⟩ :=
          ree4_h2_exit hm hK hdeg' hv' ht rfl e0 (Or.inr (Or.inr h))
        refine ⟨kk * reeF4Y hK w, v'', t'', u'', b'', r1, r2, r3, r4, r5, ?_⟩
        have := wrap (b₂ := b'') r6
        calc kk * reeF4Y hK w * (v * t * ucElt hK x) * (kk * reeF4Y hK w)⁻¹
            = kk * (reeF4Y hK w * (v * t * ucElt hK x) * (reeF4Y hK w)⁻¹) * kk⁻¹ := by group
          _ = _ := this
      · obtain ⟨kk, v'', t'', u'', b'', r1, r2, r3, r4, r5, r6⟩ :=
          ih (ree4Stage x') (h ▸ hlt) (v := reeF4Y hK w * v * (reeF4Y hK w)⁻¹) (x := x') hv' hdeg' hu1' e0 rfl
        refine ⟨kk * reeF4Y hK w, v'', t'', u'', b'', r1, r2, r3, r4, r5, ?_⟩
        have := wrap (b₂ := b'') r6
        calc kk * reeF4Y hK w * (v * t * ucElt hK x) * (kk * reeF4Y hK w)⁻¹
            = kk * (reeF4Y hK w * (v * t * ucElt hK x) * (reeF4Y hK w)⁻¹) * kk⁻¹ := by group
          _ = _ := this


/-- States with `u ≠ 1`. -/
theorem ree4_h2_ne (hm : 2 ≤ m) (hK : Nat.card K = 2 ^ (2 * m + 1)) {v t u : reeFixed ReeTag.F4 K m}
    (hv : v ∈ reeF4V m K) (ht : t ∈ reeTorusPart ReeTag.F4 K m) (hu : u ∈ reeUnipPart ReeTag.F4 K m)
    (hu1 : u ≠ 1) :
    ∃ (kk v' t' u' : reeFixed ReeTag.F4 K m) (b' : K), v' ∈ reeF4V m K ∧
      t' ∈ reeTorusPart ReeTag.F4 K m ∧ u' ∈ reeUnipPart ReeTag.F4 K m ∧ b' ≠ 0 ∧ HasC0 hK u' b' ∧
      kk * (v * t * u) * kk⁻¹ = v' * t' * u' :=
  ree4_h2_ne_of hm hK (fun _ => True) trivial
    (fun v u hv hu _ hd hu1 => ree4_h2_deg hm hK hv ht hu hd hu1) hv ht hu hu1

/-- Reformulation of the conclusion of `ree4_h2_ne` with `SimpleNeU`. -/
theorem ree4_h2_of_state {hK : Nat.card K = 2 ^ (2 * m + 1)} {g : reeFixed ReeTag.F4 K m}
    (h : ∃ (kk v' t' u' : reeFixed ReeTag.F4 K m) (b' : K), v' ∈ reeF4V m K ∧
      t' ∈ reeTorusPart ReeTag.F4 K m ∧ u' ∈ reeUnipPart ReeTag.F4 K m ∧ b' ≠ 0 ∧ HasC0 hK u' b' ∧
      kk * g * kk⁻¹ = v' * t' * u') :
    ∃ (c v' t' : reeFixed ReeTag.F4 K m) (x : Fin 12 → K), v' ∈ reeF4V m K ∧
      t' ∈ reeTorusPart ReeTag.F4 K m ∧ SimpleNeU x ∧
      c * g * c⁻¹ = v' * t' * Ree4.ucElt hK x := by
  obtain ⟨kk, v', t', u', b', hv', ht', -, hb, ⟨x, rfl, hx⟩, he⟩ := h
  refine ⟨kk, v', t', x, hv', ht', ?_, he⟩
  show x 0 ≠ 0
  rw [hx]; exact hb

/-- **`ree4_h2`** (S2a): states `v t u` in general position. -/
theorem ree4_h2_state (hm : 2 ≤ m) (hK : Nat.card K = 2 ^ (2 * m + 1)) {v t u : reeFixed ReeTag.F4 K m}
    (hv : v ∈ reeF4V m K) (ht : t ∈ reeTorusPart ReeTag.F4 K m) (hu : u ∈ reeUnipPart ReeTag.F4 K m)
    (h1 : v * t * u ≠ 1) :
    ∃ (kk v' t' u' : reeFixed ReeTag.F4 K m) (b' : K), v' ∈ reeF4V m K ∧
      t' ∈ reeTorusPart ReeTag.F4 K m ∧ u' ∈ reeUnipPart ReeTag.F4 K m ∧ b' ≠ 0 ∧ HasC0 hK u' b' ∧
      kk * (v * t * u) * kk⁻¹ = v' * t' * u' := by
  -- reduce to `v ≠ 1` when `u = 1`, and then to `u ≠ 1` by the swap
  have key : ∀ {v t u : reeFixed ReeTag.F4 K m}, v ∈ reeF4V m K → t ∈ reeTorusPart ReeTag.F4 K m →
      u ∈ reeUnipPart ReeTag.F4 K m → v ≠ 1 →
      ∃ (kk v' t' u' : reeFixed ReeTag.F4 K m) (b' : K), v' ∈ reeF4V m K ∧
        t' ∈ reeTorusPart ReeTag.F4 K m ∧ u' ∈ reeUnipPart ReeTag.F4 K m ∧ b' ≠ 0 ∧
        HasC0 hK u' b' ∧ kk * (v * t * u) * kk⁻¹ = v' * t' * u' := by
    intro v t u hv ht hu hv1
    obtain ⟨k1, v1, t1, u1, hv1', ht1', hu1', hne, he1⟩ := ree4_swap_state hv ht hu
    obtain ⟨k2, v2, t2, u2, b2, hv2, ht2, hu2, hb2, hc2, he2⟩ :=
      ree4_h2_ne hm hK hv1' ht1' hu1' (hne hv1)
    refine ⟨k2 * k1, v2, t2, u2, b2, hv2, ht2, hu2, hb2, hc2, ?_⟩
    calc (k2 * k1) * (v * t * u) * (k2 * k1)⁻¹ = k2 * (k1 * (v * t * u) * k1⁻¹) * k2⁻¹ := by group
      _ = _ := by rw [he1, he2]
  by_cases hu1 : u = 1
  · subst hu1
    by_cases hv1 : v = 1
    · subst hv1
      have ht1 : t ≠ 1 := fun e => h1 (by simp [e])
      obtain ⟨y, hy, hyt⟩ := ree4_torus_not_centralise_V hK ht ht1
      have hy' : y * (t * y⁻¹ * t⁻¹) ∈ reeF4V m K :=
        mul_mem hy (inv_mem_iff.mpr hy |> fun h => by
          simpa [mul_assoc] using torus_conj_V ht (inv_mem hy))
      obtain ⟨kk, v', t', u', b', h2, h3, h4, h5, h6, h7⟩ := key (v := y * (t * y⁻¹ * t⁻¹)) (t := t)
        (u := 1) hy' ht (one_mem _) (fun e => hyt (by
          have : y * (t * y⁻¹ * t⁻¹) = 1 := e
          have e2 : y = t * y * t⁻¹ := by
            calc y = (y * (t * y⁻¹ * t⁻¹)) * (t * y * t⁻¹) := by group
              _ = t * y * t⁻¹ := by rw [this]; group
          exact e2.symm))
      refine ⟨kk * y, v', t', u', b', h2, h3, h4, h5, h6, ?_⟩
      rw [← h7]
      group
    · exact key hv ht (one_mem _) hv1
  · exact ree4_h2_ne hm hK hv ht hu hu1

end CFSG.LeanEval.Ore
