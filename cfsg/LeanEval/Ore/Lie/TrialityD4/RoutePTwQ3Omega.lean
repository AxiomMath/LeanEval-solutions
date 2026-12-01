module

public import LeanEval.Ore.Lie.TrialityD4.RoutePTwQ3Datum
public import CFSG.ClassicalInvolution.AschTight.S19FChartD4
public import CFSG.ClassicalInvolution.ModelFacts.G2D4TD4Tori
public import CFSG.LieType.Chevalley.AllRootWeylConjugation
public import CFSG.LieType.Chevalley.ToralCentralizerBruhat
public import CFSG.LieType.Chevalley.GraphFixedD4TorusWords

/-!
# ³D₄(3): the inverter `ω = (n_a n_b)³` (the long-root–short-root Weyl word)

Chart-free Weyl-word conjugation in the `D₄` adjoint model (`nW`, signed): for the word
`w = [α2, (α1 α3 α4)]³` (which acts as `−1`), `ω xx_b(t) ω⁻¹ = yy_b(s t)`, `ω yy_b(t) ω⁻¹ = xx_b(s' t)`,
`ω z ω⁻¹ = z` with `z = tt_a(-1)`; the signs `s, s'` are computed by `decide`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core.Q3

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.TwistedD4 CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

variable {τ : Tag} {K : Type} [Field K]

/-- image of a root under the word -/
@[expose] def wImg (τ : Tag) (w : List (Fin τ.rank)) (v : Fin τ.rank → ℤ) : Fin τ.rank → ℤ :=
  w.foldr (reflect τ) v

/-- product of the Weyl elements -/
@[expose] def nW (τ : Tag) (K : Type) [Field K] (w : List (Fin τ.rank)) : ModGL τ K :=
  (w.map fun i => weylElt τ K i 1).prod

/-- the sign by which the word conjugation scales `pinnedX α` -/
@[expose] def wSg (τ : Tag) : List (Fin τ.rank) → (Fin τ.rank → ℤ) → ℤ
  | [], _ => 1
  | i :: w, α => allRootWeylSign τ i (wImg τ w α) * wSg τ w α

theorem isRoot_wImg (w : List (Fin τ.rank)) {α : Fin τ.rank → ℤ} (hα : IsRoot τ α) :
    IsRoot τ (wImg τ w α) := by
  induction w with
  | nil => exact hα
  | cons i w ih => exact IsRoot.reflect i ih

theorem nW_conj_pinnedX (w : List (Fin τ.rank)) {α : Fin τ.rank → ℤ}
    (hα : IsRoot τ α) (c : K) :
    nW τ K w * pinnedX τ K α c * (nW τ K w)⁻¹ =
      pinnedX τ K (wImg τ w α) ((wSg τ w α : K) * c) := by
  induction w with
  | nil => simp [nW, wImg, wSg]
  | cons i w ih =>
    have h1 : nW τ K (i :: w) = weylElt τ K i 1 * nW τ K w := by simp [nW]
    rw [h1, _root_.mul_inv_rev]
    calc weylElt τ K i 1 * nW τ K w * pinnedX τ K α c * ((nW τ K w)⁻¹ * (weylElt τ K i 1)⁻¹)
        = weylElt τ K i 1 * (nW τ K w * pinnedX τ K α c * (nW τ K w)⁻¹) *
            (weylElt τ K i 1)⁻¹ := by group
      _ = _ := by
        rw [ih, weylElt_one_mul_pinnedX_mul_inv K i (isRoot_wImg w hα)]
        refine congrArg (pinnedX τ K _) ?_
        simp only [wSg]
        push_cast
        ring

/-- the word `(s_{α2} s_{α1} s_{α3} s_{α4})³` (acts as `−1` on `D₄`) -/
@[expose] def w12 : List (Fin d4.rank) :=
  ([2, 0, 1, 3, 2, 0, 1, 3, 2, 0, 1, 3] : List (Fin 4))

theorem wimg_pos : ∀ i : Fin d4.rank, (i.val = 0 ∨ i.val = 1 ∨ i.val = 3) →
    wImg d4 w12 (Pi.single i 1) = -Pi.single i 1 := by decide +kernel

theorem wimg_neg : ∀ i : Fin d4.rank, (i.val = 0 ∨ i.val = 1 ∨ i.val = 3) →
    wImg d4 w12 (-Pi.single i 1) = Pi.single i 1 := by decide +kernel

theorem sign_pos : ∀ i : Fin d4.rank, (i.val = 0 ∨ i.val = 1 ∨ i.val = 3) →
    wSg d4 w12 (Pi.single i 1) = -1 := by decide +kernel

theorem sign_neg : ∀ i : Fin d4.rank, (i.val = 0 ∨ i.val = 1 ∨ i.val = 3) →
    wSg d4 w12 (-Pi.single i 1) = -1 := by decide +kernel

/-- `s_i` on torus parameters -/
@[expose] def torPhiQ (τ : Tag) {K : Type} [Field K] (i : Fin τ.rank) (a : Fin τ.rank → Kˣ) :
    Fin τ.rank → Kˣ := fun j => a j * a i ^ (-τ.cartan i j)

theorem weylElt_conj_rootDiagUnitQ (a : Fin τ.rank → Kˣ) (i : Fin τ.rank) :
    weylElt τ K i 1 * rootDiagUnit τ a * (weylElt τ K i 1)⁻¹ = rootDiagUnit τ (torPhiQ τ i a) := by
  have h := rootDiagUnit_conj_weylElt_one (K := K) a i
  have h2 : weylElt τ K i 1 * rootDiagUnit τ a * (weylElt τ K i 1)⁻¹ =
      (torusElt τ K i (a i))⁻¹ * rootDiagUnit τ a := by
    rw [eq_inv_mul_iff_mul_eq]
    calc torusElt τ K i (a i) * (weylElt τ K i 1 * rootDiagUnit τ a * (weylElt τ K i 1)⁻¹) =
        (rootDiagUnit τ a * weylElt τ K i 1 * (rootDiagUnit τ a)⁻¹) * rootDiagUnit τ a *
          (weylElt τ K i 1)⁻¹ := by rw [h]; group
      _ = rootDiagUnit τ a := by group
  rw [h2, torusElt_eq_rootDiagUnit, rootDiagUnit_inv, ← rootDiagUnit_mul]
  congr 1
  funext j
  simp [torPhiQ, mul_comm, zpow_neg]

/-- action of `nW w` on torus parameters -/
@[expose] def torActQ (τ : Tag) {K : Type} [Field K] :
    List (Fin τ.rank) → (Fin τ.rank → Kˣ) → (Fin τ.rank → Kˣ)
  | [], a => a
  | i :: w, a => torPhiQ τ i (torActQ τ w a)

theorem nW_conj_rootDiagUnit (w : List (Fin τ.rank)) (a : Fin τ.rank → Kˣ) :
    nW τ K w * rootDiagUnit τ a * (nW τ K w)⁻¹ = rootDiagUnit τ (torActQ τ w a) := by
  induction w with
  | nil => simp [nW, torActQ]
  | cons i w ih =>
    have h1 : nW τ K (i :: w) = weylElt τ K i 1 * nW τ K w := by simp [nW]
    rw [h1, _root_.mul_inv_rev]
    calc weylElt τ K i 1 * nW τ K w * rootDiagUnit τ a * ((nW τ K w)⁻¹ * (weylElt τ K i 1)⁻¹)
        = weylElt τ K i 1 * (nW τ K w * rootDiagUnit τ a * (nW τ K w)⁻¹) *
            (weylElt τ K i 1)⁻¹ := by group
      _ = _ := by rw [ih, weylElt_conj_rootDiagUnitQ]; rfl

/-- exponent-vector dynamics of `torPhiQ` on parameters `u ^ e` -/
@[expose] def ePhi (τ : Tag) (i : Fin τ.rank) (e : Fin τ.rank → ℤ) : Fin τ.rank → ℤ :=
  fun j => e j - τ.cartan i j * e i

@[expose] def eAct (τ : Tag) : List (Fin τ.rank) → (Fin τ.rank → ℤ) → (Fin τ.rank → ℤ)
  | [], e => e
  | i :: w, e => ePhi τ i (eAct τ w e)

theorem torActQ_zpow (u : Kˣ) (w : List (Fin τ.rank)) (e : Fin τ.rank → ℤ) :
    torActQ τ w (fun j => u ^ e j) = fun j => u ^ eAct τ w e j := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    funext j
    simp only [torActQ, torPhiQ, ih, eAct, ePhi]
    rw [← zpow_mul, ← zpow_add]
    congr 1
    ring

theorem eAct_parity : ∀ j : Fin d4.rank,
    Even (eAct d4 w12 (fun l => d4.cartan (nd 2) l) j - d4.cartan (nd 2) j) := by decide +kernel

theorem nW_conj_z :
    nW d4 K w12 * rootDiagUnit d4 (fun j => (-1 : Kˣ) ^ d4.cartan (nd 2) j) * (nW d4 K w12)⁻¹ =
      rootDiagUnit d4 (fun j => (-1 : Kˣ) ^ d4.cartan (nd 2) j) := by
  rw [nW_conj_rootDiagUnit, torActQ_zpow]
  congr 1
  funext j
  have h := eAct_parity j
  obtain ⟨k, hk⟩ := h
  have : eAct d4 w12 (fun l => d4.cartan (nd 2) l) j = d4.cartan (nd 2) j + (k + k) := by omega
  rw [this, zpow_add]
  have h2 : (-1 : Kˣ) ^ (k + k) = 1 := by
    rw [← two_mul, zpow_mul]; simp
  rw [h2, mul_one]

section Twisted

open CFSG.ClassicalInvolution.G2D4Models CFSG.ClassicalInvolution.Disconnected.AschTight.S19F

variable {σ : K →+* K} (hσ : ∀ c, σ (σ (σ c)) = c)

/-- `ω = (n_a n_b)³` -/
@[expose] def omegaT (σ : K →+* K) : twistedGroup σ :=
  (nHat σ (ng 0) * nHat σ (ng 1)) ^ 3

theorem twistedIncl_omegaT : twistedIncl σ (omegaT σ) = nW d4 K w12 := by
  have ha : twistedIncl σ (nHat σ (ng 0)) = weylElt d4 K (nd 2) 1 := rfl
  have hb : twistedIncl σ (nHat σ (ng 1)) =
      weylElt d4 K (nd 0) 1 * weylElt d4 K (nd 1) 1 * weylElt d4 K (nd 3) 1 := rfl
  rw [omegaT, map_pow, map_mul, ha, hb]
  simp only [nW, w12, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, pow_succ,
    pow_zero, one_mul, mul_assoc]
  rfl

theorem nW_conj_xUnit {i : Fin d4.rank} (hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 3) (c : K) :
    nW d4 K w12 * xUnit d4 K i c * (nW d4 K w12)⁻¹ = yUnit d4 K i (-c) := by
  have hr : IsRoot d4 (Pi.single i 1) := isRoot_single d4 i
  have h := nW_conj_pinnedX (K := K) w12 hr c
  rw [wimg_pos i hi, sign_pos i hi] at h
  rw [← pinnedX_single, h, ← pinnedX_neg_single]
  simp

theorem nW_conj_yUnit {i : Fin d4.rank} (hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 3) (c : K) :
    nW d4 K w12 * yUnit d4 K i c * (nW d4 K w12)⁻¹ = xUnit d4 K i (-c) := by
  have hr : IsRoot d4 (-Pi.single i 1) := IsRoot.neg (isRoot_single d4 i)
  have h := nW_conj_pinnedX (K := K) w12 hr c
  rw [wimg_neg i hi, sign_neg i hi] at h
  rw [← pinnedX_neg_single, h, ← pinnedX_single]
  simp

include hσ in
theorem omega_xx (t : K) :
    omegaT σ * xx hσ ⟨1, by decide⟩ t * (omegaT σ)⁻¹ = yy hσ ⟨1, by decide⟩ (-t) := by
  apply twistedIncl_injective σ
  have e1 : twistedIncl σ (xx hσ ⟨1, by decide⟩ t) =
      xUnit d4 K (nd 0) t * xUnit d4 K (nd 1) (σ t) * xUnit d4 K (nd 3) (σ (σ t)) := by
    show twistedIncl σ (slShort σ hσ (uSL t)) = _
    rw [twistedIncl_slShort_upper hσ, coe_xOuter_one]
  have e2 : twistedIncl σ (yy hσ ⟨1, by decide⟩ (-t)) =
      yUnit d4 K (nd 0) (-t) * yUnit d4 K (nd 1) (σ (-t)) * yUnit d4 K (nd 3) (σ (σ (-t))) := by
    show twistedIncl σ (slShort σ hσ (vSL (-t))) = _
    rw [twistedIncl_slShort_lower hσ, coe_xOuter_neg_one]
  rw [map_mul, map_mul, map_inv, twistedIncl_omegaT, e1, e2]
  have h0 := nW_conj_xUnit (K := K) (i := nd 0) (by decide) t
  have h1 := nW_conj_xUnit (K := K) (i := nd 1) (by decide) (σ t)
  have h3 := nW_conj_xUnit (K := K) (i := nd 3) (by decide) (σ (σ t))
  calc nW d4 K w12 * (xUnit d4 K (nd 0) t * xUnit d4 K (nd 1) (σ t) * xUnit d4 K (nd 3) (σ (σ t))) *
        (nW d4 K w12)⁻¹
      = (nW d4 K w12 * xUnit d4 K (nd 0) t * (nW d4 K w12)⁻¹) *
          (nW d4 K w12 * xUnit d4 K (nd 1) (σ t) * (nW d4 K w12)⁻¹) *
          (nW d4 K w12 * xUnit d4 K (nd 3) (σ (σ t)) * (nW d4 K w12)⁻¹) := by group
    _ = _ := by rw [h0, h1, h3]; simp only [map_neg]

include hσ in
theorem omega_yy (t : K) :
    omegaT σ * yy hσ ⟨1, by decide⟩ t * (omegaT σ)⁻¹ = xx hσ ⟨1, by decide⟩ (-t) := by
  apply twistedIncl_injective σ
  have e1 : twistedIncl σ (yy hσ ⟨1, by decide⟩ t) =
      yUnit d4 K (nd 0) t * yUnit d4 K (nd 1) (σ t) * yUnit d4 K (nd 3) (σ (σ t)) := by
    show twistedIncl σ (slShort σ hσ (vSL t)) = _
    rw [twistedIncl_slShort_lower hσ, coe_xOuter_neg_one]
  have e2 : twistedIncl σ (xx hσ ⟨1, by decide⟩ (-t)) =
      xUnit d4 K (nd 0) (-t) * xUnit d4 K (nd 1) (σ (-t)) * xUnit d4 K (nd 3) (σ (σ (-t))) := by
    show twistedIncl σ (slShort σ hσ (uSL (-t))) = _
    rw [twistedIncl_slShort_upper hσ, coe_xOuter_one]
  rw [map_mul, map_mul, map_inv, twistedIncl_omegaT, e1, e2]
  have h0 := nW_conj_yUnit (K := K) (i := nd 0) (by decide) t
  have h1 := nW_conj_yUnit (K := K) (i := nd 1) (by decide) (σ t)
  have h3 := nW_conj_yUnit (K := K) (i := nd 3) (by decide) (σ (σ t))
  calc nW d4 K w12 * (yUnit d4 K (nd 0) t * yUnit d4 K (nd 1) (σ t) * yUnit d4 K (nd 3) (σ (σ t))) *
        (nW d4 K w12)⁻¹
      = (nW d4 K w12 * yUnit d4 K (nd 0) t * (nW d4 K w12)⁻¹) *
          (nW d4 K w12 * yUnit d4 K (nd 1) (σ t) * (nW d4 K w12)⁻¹) *
          (nW d4 K w12 * yUnit d4 K (nd 3) (σ (σ t)) * (nW d4 K w12)⁻¹) := by group
    _ = _ := by rw [h0, h1, h3]; simp only [map_neg]

include hσ in
theorem omega_z :
    omegaT σ * tt hσ ⟨0, by decide⟩ (-1) * (omegaT σ)⁻¹ = tt hσ ⟨0, by decide⟩ (-1) := by
  apply twistedIncl_injective σ
  have e : twistedIncl σ (tt hσ ⟨0, by decide⟩ (-1)) =
      rootDiagUnit d4 (fun j => (-1 : Kˣ) ^ d4.cartan (nd 2) j) := by
    show twistedIncl σ (slLong σ hσ (HSL (-1))) = _
    rw [twistedIncl_slLong_HSL hσ]
    congr 1
  rw [map_mul, map_mul, map_inv, twistedIncl_omegaT, e]
  exact nW_conj_z

theorem omega_exists {σ : K →+* K} (hσ : ∀ c, σ (σ (σ c)) = c) [Finite K]
    (hq3 : Nat.card (fixedField σ) = 3) (hFr : ∀ c, σ c = c ^ 3) (hcard : Nat.card K = 27) :
    ∃ n : twistedGroup σ,
      n * tt hσ ⟨0, by decide⟩ (-1) * n⁻¹ = tt hσ ⟨0, by decide⟩ (-1) ∧
      (∀ t : K, n * xx hσ ⟨1, by decide⟩ t * n⁻¹ = yy hσ ⟨1, by decide⟩ (-t)) ∧
      (∀ t : K, n * yy hσ ⟨1, by decide⟩ t * n⁻¹ = xx hσ ⟨1, by decide⟩ (-t)) :=
  ⟨omegaT σ, omega_z hσ, omega_xx hσ, omega_yy hσ⟩

end Twisted


end CFSG.LeanEval.Ore.TrialityD4Core.Q3
