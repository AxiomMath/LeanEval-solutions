module

public import LeanEval.Ore.Lie.POmegaMinus.SmallField.Levi
public import LeanEval.Ore.Lie.POmegaMinus.SmallField.Split
public import LeanEval.Ore.Lie.POmegaMinus.SmallField.LevOmega
public import LeanEval.Ore.Lie.POmegaMinus.SmallField.Regular
public import LeanEval.Ore.Lie.GLFactor.WeakReg
public import LeanEval.Ore.Lie.POmegaMinus.SmallField.BigCell
public import LeanEval.Ore.Lie.POmegaMinus.SmallField.Escape
public import LeanEval.Ore.Lie.POmegaMinus.SmallField.Cert2
public import LeanEval.Ore.Lie.POmegaMinus.Frame.FinalAll
public import LeanEval.Ore.Lie.POmegaOdd.SmallCriterion

/-!
# Ω⁻_{2m+2}(K), m ≥ 3: every element is a commutator — maximal-parabolic route (no rank recursion)
See `POmegaOdd/SMALL_PROOF.md`; definitions in `Levi.lean`.
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open CFSG.Open Matrix

variable {m : ℕ} {K : Type} [Field K]

/-- **(B) Regularity.** -/
theorem regular_Qs [Finite K] (b c : K) (hbc : ∀ t : K, t ^ 2 + b * t + c ≠ 0) (s : Bool)
    {A : GL (Fin m) K} (hA : WeakReg (A : Matrix (Fin m) (Fin m) K)) :
    ∀ w ∈ Qs m K b c s, ∃ x ∈ Qs m K b c s, w = x * lev A * x⁻¹ * (lev A)⁻¹ :=
  regular_Qs_aux b c s hA

/-- **(C) Big cell with trivial pivot and determinant one.** Every non-scalar element of `Ω` is
`Iso`-conjugate into `Q⁻ · Lev(GL_m) · Q⁺` with pivot `1` on the anisotropic plane and Levi part `P`
with `det P = 1`, `P = 1` or `P` non-scalar.  NOTE: false for the scalar `g = -1` (pivot `-1`), and for
`g ∈ Iso \ Ω` (the determinants of the pivot-1 frames are then non-squares).  Checked by computer:
every class of `Ω⁻₆(2)`; random commutators in `SO⁻_{2m+2}(q)` for
`(q,m) ∈ {(3,2),(3,3),(5,2),(5,3),(7,2)}`, always with `det P = 1`. -/
theorem big_cell [Finite K] (b c : K) (hbc : ∀ t : K, t ^ 2 + b * t + c ≠ 0)
    (hm : 3 ≤ m) (h5 : Nat.card K = 2 → 5 ≤ m) (g : GL (Idx m) K) (hg : g ∈ OmegaM m K b c) (hgZ : g ∉ Scal m K) :
    ∃ k ∈ Iso m K b c, ∃ um ∈ Qs m K b c true, ∃ up ∈ Qs m K b c false, ∃ P : GL (Fin m) K,
      PGood P ∧ k * g * k⁻¹ = um * lev P * up := by
  have hgI : g ∈ Iso m K b c := by
    rw [omega_eq, Subgroup.commutator_def] at hg
    refine (Subgroup.closure_le _).2 ?_ hg
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hx hy) (Subgroup.inv_mem _ hx))
      (Subgroup.inv_mem _ hy)
  obtain ⟨k₁, hk₁, hF₁⟩ := frame_exists_all b c hbc (by omega) g hg hgZ
  obtain ⟨k, hk, hF⟩ := frame_escape b c hbc hm h5 g hg hgZ k₁ hk₁ hF₁.1 hF₁.2
  obtain ⟨um, hum, up, hup, P, hP, e⟩ := frame_to_cell b c g k hgI hk hF
  refine ⟨k⁻¹, Subgroup.inv_mem _ hk, um, hum, up, hup, P, hP, ?_⟩
  simpa using e

/-- **(D) GL_m factorisation** = `GLF.weak_factor` (Lie/GLFactor/WeakReg.lean on
`leaneval/ore_conjecture-c-omega-odd-small`); sorried locally until it lands. -/
theorem gl_factor' [Finite K] (hm : 3 ≤ m) (P : GL (Fin m) K) (hP : PGood P) :
    ∃ h s g₀ : GL (Fin m) K, WeakReg (s : Matrix (Fin m) (Fin m) K) ∧
      WeakReg ((g₀ * s * g₀⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) ∧
      IsSquare ((s : Matrix (Fin m) (Fin m) K).det) ∧ IsSquare ((g₀ : Matrix (Fin m) (Fin m) K).det) ∧
      h * P * h⁻¹ = s * (g₀ * s * g₀⁻¹)⁻¹ :=
  GLF.weak_factor m hm K P hP.1 hP.2.1 hP.2.2

theorem Qs_le_omega [Finite K] (b c : K) (hbc : ∀ t : K, t ^ 2 + b * t + c ≠ 0) (hm : 3 ≤ m) (sd' : Bool)
    {s : GL (Fin m) K} (hs : WeakReg (s : Matrix (Fin m) (Fin m) K)) :
    Qs m K b c sd' ≤ OmegaM m K b c := by
  intro u hu
  obtain ⟨x, hx, rfl⟩ := regular_Qs b c hbc sd' hs u hu
  rw [omega_eq]
  have hxO : x ∈ Iso m K b c := hx.1
  simpa [commutatorElement_def, mul_assoc] using
    Subgroup.commutator_mem_commutator hxO (lev_mem_iso b c s)

/-- Every non-scalar element of `Ω⁻_{2m+2}(K)`, `m ≥ 3`, is a commutator in `Ω`; no condition on `|K|`. -/
theorem ore_omegaMinus_parabolic (m : ℕ) (hm : 3 ≤ m) (K : Type) [Field K] [Finite K] (b c : K)
    (hbc : ∀ t : K, t ^ 2 + b * t + c ≠ 0) (h5 : Nat.card K = 2 → 5 ≤ m) :
    ∀ g ∈ OmegaM m K b c, g ∉ Scal m K → ∃ x ∈ OmegaM m K b c, ∃ y ∈ OmegaM m K b c,
      x * y * x⁻¹ * y⁻¹ = g := by
  intro g hg hgZ
  obtain ⟨k₀, hk₀, um₀, hum₀, up₀, hup₀, P, hPg, hkg₀⟩ := big_cell b c hbc (by omega) h5 g hg hgZ
  obtain ⟨h, s, g₀, hs, hs', hsq, hg₀sq, hhP⟩ := gl_factor' hm P hPg
  set r : GL (Fin m) K := (g₀ * s * g₀⁻¹)⁻¹ with hr
  have hrinv : WeakReg ((r⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) := by
    rw [hr, inv_inv]; exact hs'
  have hconj : ∀ {k w : GL (Idx m) K}, k ∈ Iso m K b c → w ∈ OmegaM m K b c →
      k * w * k⁻¹ ∈ OmegaM m K b c := fun hk hw => conj_mem_omega m K b c hk hw
  -- conjugate by Lev h
  set k : GL (Idx m) K := lev h * k₀ with hk
  have hkI : k ∈ Iso m K b c := Subgroup.mul_mem _ (lev_mem_iso b c h) hk₀
  set um : GL (Idx m) K := lev h * um₀ * (lev h)⁻¹ with hum
  set up : GL (Idx m) K := lev h * up₀ * (lev h)⁻¹ with hup
  have humQ : um ∈ Qs m K b c true := Qs_conj b c true h hum₀
  have hupQ : up ∈ Qs m K b c false := Qs_conj b c false h hup₀
  have hlevP : lev (h * P * h⁻¹) = lev h * lev P * (lev h)⁻¹ := by
    rw [lev_mul, lev_mul, lev_inv']
  have hkg : k * g * k⁻¹ = um * lev (s * r) * up := by
    have e0 : k * g * k⁻¹ = lev h * (k₀ * g * k₀⁻¹) * (lev h)⁻¹ := by rw [hk]; group
    have e1 : lev h * (um₀ * lev P * up₀) * (lev h)⁻¹ = um * (lev h * lev P * (lev h)⁻¹) * up := by
      rw [hum, hup]; group
    rw [e0, hkg₀, e1, ← hlevP, hhP]
  have hlev : lev (s * r) = lev s * lev r := levHom.map_mul s r
  have hlevinv : lev (r⁻¹) = (lev r)⁻¹ := levHom.map_inv r
  have hcc : lev g₀ * lev s * (lev g₀)⁻¹ = (lev r)⁻¹ := by
    rw [← hlevinv, hr, inv_inv, lev_mul, lev_mul, lev_inv']
  obtain ⟨a, ha, mm, hm', hame⟩ := commutator_of_levi_gauss (OmegaM m K b c)
    (Qs m K b c true) (Qs m K b c false) (Qs_le_omega b c hbc hm true hs)
    (Qs_le_omega b c hbc hm false hs) (lev s) (lev r) (lev g₀) (lev_mem_omega' b c hm s hsq)
    (lev_mem_omega' b c hm g₀ hg₀sq)
    (regular_Qs b c hbc true hs)
    (fun w hw => by
      obtain ⟨x, hx, hxe⟩ := regular_Qs b c hbc false hrinv w hw
      refine ⟨x, hx, ?_⟩
      rw [hxe, hlevinv, inv_inv])
    hcc humQ hupQ
  have hk' : k⁻¹ ∈ Iso m K b c := Subgroup.inv_mem _ hkI
  refine ⟨k⁻¹ * a * k⁻¹⁻¹, hconj hk' ha, k⁻¹ * mm * k⁻¹⁻¹, hconj hk' hm', ?_⟩
  have e : k * g * k⁻¹ = a * mm * a⁻¹ * mm⁻¹ := by rw [hkg, hlev, hame]
  calc k⁻¹ * a * k⁻¹⁻¹ * (k⁻¹ * mm * k⁻¹⁻¹) * (k⁻¹ * a * k⁻¹⁻¹)⁻¹ * (k⁻¹ * mm * k⁻¹⁻¹)⁻¹
      = k⁻¹ * (a * mm * a⁻¹ * mm⁻¹) * k := by group
    _ = g := by rw [← e]; group

/-- Consequence for `CommModScalar` (any `|K|`, but `m ≥ 5` when `|K| = 2`). -/
theorem commModScalar_of_parabolic (m : ℕ) (hm : 3 ≤ m) (K : Type) [Field K] [Finite K] (b c : K)
    (hbc : ∀ t : K, t ^ 2 + b * t + c ≠ 0) (h5 : Nat.card K = 2 → 5 ≤ m) : CommModScalar m K b c := by
  unfold CommModScalar
  intro g hg hgZ
  obtain ⟨x, hx, y, hy, h⟩ := ore_omegaMinus_parabolic m hm K b c hbc h5 g hg hgZ
  exact ⟨1, Subgroup.one_mem _, x, hx, y, hy, by simpa using h⟩

/-- Every case: the parabolic route, except `|K| = 2`, `m ∈ {3,4}`, which is certified directly. -/
theorem commModScalar_all (m : ℕ) (hm : 3 ≤ m) (K : Type) [Field K] [Finite K] (b c : K)
    (hbc : ∀ t : K, t ^ 2 + b * t + c ≠ 0) : CommModScalar m K b c := by
  by_cases h : Nat.card K = 2 ∧ m ≤ 4
  · exact ore_omegaMinus_two_cert m hm h.2 K b c hbc h.1
  · exact commModScalar_of_parabolic m hm K b c hbc (fun h2 => by
      by_contra h5; exact h ⟨h2, by omega⟩)

end CFSG.LeanEval.Ore.OmegaMinus
