module

public import LeanEval.Ore.Lie.POmegaOdd.Parabolic
public import LeanEval.Ore.Lie.POmegaOdd.SmallCriterion
public import LeanEval.Ore.Lie.POmegaOdd.LevOmega
public import LeanEval.Ore.Lie.POmegaOdd.LeviDecomp
public import LeanEval.Ore.Lie.POmegaOdd.Weak
public import LeanEval.Ore.Lie.POmegaOdd.RegularQs
public import LeanEval.Ore.Lie.GLFactor.WeakReg
public import LeanEval.Ore.Lie.GLFactor.WeakOdd
public import LeanEval.Ore.Lie.GLFactor.Split
public import LeanEval.Ore.Lie.GLFactor.SplitData
public import LeanEval.Ore.Lie.POmegaOdd.Pivot
public import LeanEval.Ore.Lie.POmegaOdd.SpinKer
public import LeanEval.Ore.Lie.POmegaOdd.Induction

/-!
# `Ω_{2n+1}(K)`, `n ≥ 3`, `K` finite of odd characteristic: every element is a commutator
(maximal-parabolic route, `SMALL_PROOF.md`).  Valid for every `K`; used for the small field.

Sorried inputs: `regular_Qs` (B), `big_cell` (C), `det_sq_of_cell` (spinor norm), `lev_mem_omega`,
`gl_factor` (D, the hard one).
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix

variable {n : ℕ} {K : Type} [Field K]

/-- `Lev(s) ∈ Ω` when `det s` is a square (`n ≥ 3`). -/
theorem lev_mem_omega [Finite K] (h2 : (2 : K) ≠ 0) (hn : 3 ≤ n) (s : GL (Fin n) K)
    (hs : IsSquare ((s : Matrix (Fin n) (Fin n) K).det)) :
    lev s ∈ StatedOmega (StatedQuadOdd n K) :=
  (Subgroup.mem_comap.1 (lev_mem_omega' h2 (by omega) s hs))

theorem UTn_det [Finite K] {U : GL (Fin n) K} (hU : U ∈ UTn n K) : (U : Matrix (Fin n) (Fin n) K).det = 1 := by
  rw [Matrix.det_of_upperTriangular]
  · exact Finset.prod_eq_one fun i _ => hU.1 i
  · intro i j hij
    exact hU.2 i j (by simpa using hij)

theorem LTn_det [Finite K] {L : GL (Fin n) K} (hL : L ∈ LTn n K) : (L : Matrix (Fin n) (Fin n) K).det = 1 := by
  rw [Matrix.det_of_lowerTriangular]
  · exact Finset.prod_eq_one fun i _ => hL.1 i
  · intro i j hij
    exact hL.2 i j (by simpa using hij)

/-- **(D) GL_n factorisation** (derived from the shared `GLF.weak_factor`). -/
theorem gl_factor [Finite K] (h2 : (2 : K) ≠ 0) (hn : 3 ≤ n) {L U : GL (Fin n) K}
    (hL : L ∈ LTn n K) (hU : U ∈ UTn n K) :
    ∃ h s g₀ : GL (Fin n) K, WeakReg (s : Matrix (Fin n) (Fin n) K) ∧
      WeakReg ((g₀ * s * g₀⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) ∧
      IsSquare ((s : Matrix (Fin n) (Fin n) K).det) ∧ IsSquare ((g₀ : Matrix (Fin n) (Fin n) K).det) ∧
      h * (L * U) * h⁻¹ = s * (g₀ * s * g₀⁻¹)⁻¹ := by
  by_cases hq : 2 * n + 3 ≤ Nat.card K
  · obtain ⟨d, hd0, hdi, hd1, hdd, hsq⟩ := exists_split_data (K := K) (by omega) hq
    obtain ⟨s, g₀, h1, h2, h3, h4, h5⟩ := split_factor (by omega) d hd0 hdi hd1 hdd hsq hL hU
    exact ⟨1, s, g₀, h1, h2, h3, h4, by rw [h5]; group⟩
  refine GLF.weak_factor_odd n hn K h2 (L * U) ?_ ?_
  · rw [Units.val_mul, Matrix.det_mul, LTn_det hL, UTn_det hU, one_mul]
  · by_cases hs : ∃ c : K, ((L * U : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = c • 1
    · left
      obtain ⟨c, hc⟩ := hs
      have hUe : (U : Matrix (Fin n) (Fin n) K) = c • ((L⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
        have h1 : ((L⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * ((L * U : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
            = (U : Matrix (Fin n) (Fin n) K) := by
          rw [Units.val_mul, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
        rw [← h1, hc, Matrix.mul_smul, Matrix.mul_one]
      have hn0 : 0 < n := by omega
      have e := congrFun (congrFun hUe ⟨0, hn0⟩) ⟨0, hn0⟩
      rw [hU.1 ⟨0, hn0⟩, Matrix.smul_apply, (Subgroup.inv_mem _ hL).1 ⟨0, hn0⟩, smul_eq_mul, mul_one] at e
      have hc1 : c = 1 := e.symm
      subst hc1
      apply Units.ext
      rw [hc]; simp
    · right
      intro c hc
      exact hs ⟨c, hc⟩

/-- Gauss decomposition for every finite field of odd characteristic (the pivot lemma has no field bound). -/
theorem gauss_all [Finite K] (h2 : (2 : K) ≠ 0) :
    ∀ (n : ℕ), ∀ g ∈ spinKer h2 n,
      ∃ k ∈ IsoGrp (StatedQuadOdd n K),
      ∃ u ∈ unipOdd (K := K) (fun a => - posOdd n a)
        (fun a b hab => posOdd_injective n (neg_injective hab)),
      ∃ v ∈ unipOdd (K := K) (posOdd n) (posOdd_injective n),
      k * g * k⁻¹ = u * v := by
  intro n
  induction n with
  | zero =>
    intro g hg
    rw [spinKer_zero h2 hg]
    exact ⟨1, Subgroup.one_mem _, 1, Subgroup.one_mem _, 1, Subgroup.one_mem _, by simp⟩
  | succ n ih =>
    intro g hg
    obtain ⟨k₀, hk₀, hpiv⟩ := exists_pivot_spinKer n h2 hg
    have hg₁ : k₀ * g * k₀⁻¹ ∈ spinKer h2 (n + 1) := spinKer_conj h2 _ hk₀ hg
    obtain ⟨a, ha, z, hz, g', hg', hdec⟩ :=
      levi_step n (spinKer_le_iso h2 _ hg₁) hpiv
    have hΩ' : g' ∈ spinKer h2 n := spinKer_of_levi h2 n hg' ha hz (hdec ▸ hg₁)
    obtain ⟨k', hk', u', hu', v', hv', hk'g⟩ := ih g' hΩ'
    refine ⟨embGL n k' * k₀, Subgroup.mul_mem _ (embGL_mem_iso n hk') hk₀,
      (embGL n k' * a * (embGL n k')⁻¹) * embGL n u', ?_,
      embGL n v' * (embGL n k' * z * (embGL n k')⁻¹), ?_, ?_⟩
    · exact Subgroup.mul_mem _ (by
        have := Zlow_unip n (embGL_conj_Zlow n hk' ha)
        exact this) (embGL_unip_neg n hu')
    · exact Subgroup.mul_mem _ (embGL_unip_pos n hv')
        (Zup_unip n (embGL_conj_Zup n hk' hz))
    · have e0 : k₀ * g * k₀⁻¹ = a * embGL n g' * z := hdec
      have e2 : embGL n k' * embGL n g' * (embGL n k')⁻¹ = embGL n (k' * g' * k'⁻¹) := by
        simp [map_mul, map_inv]
      calc embGL n k' * k₀ * g * (embGL n k' * k₀)⁻¹
          = embGL n k' * (k₀ * g * k₀⁻¹) * (embGL n k')⁻¹ := by group
        _ = (embGL n k' * a * (embGL n k')⁻¹) * (embGL n k' * embGL n g' * (embGL n k')⁻¹) *
            (embGL n k' * z * (embGL n k')⁻¹) := by rw [e0]; group
        _ = _ := by
          rw [e2, hk'g, map_mul]; group

theorem Qs_le_omega [Finite K] (h2 : (2 : K) ≠ 0) (hn : 3 ≤ n) (b : Bool) {s : GL (Fin n) K}
    (hs : WeakReg (s : Matrix (Fin n) (Fin n) K)) (hsq : IsSquare ((s : Matrix (Fin n) (Fin n) K).det)) :
    Qs n K b ≤ StatedOmega (StatedQuadOdd n K) := by
  intro u hu
  obtain ⟨x, hx, rfl⟩ := regular_Qs b hs u hu
  rw [statedOmega_eq_IsoGrp]
  have hxO : x ∈ IsoGrp (StatedQuadOdd n K) := hx.1
  have hlO : lev s ∈ IsoGrp (StatedQuadOdd n K) := lev_mem_iso s
  simpa [commutatorElement_def, mul_assoc] using Subgroup.commutator_mem_commutator hxO hlO

/-- Every element of `Ω_{2n+1}(K)`, `n ≥ 3`, `K` finite of odd characteristic, is a commutator in `Ω`. -/
theorem ore_omegaOdd_parabolic (n : ℕ) (K : Type) [Field K] [Finite K] (hn : 3 ≤ n)
    (h2 : (2 : K) ≠ 0) :
    ∀ g ∈ StatedOmega (StatedQuadOdd n K), ∃ x ∈ StatedOmega (StatedQuadOdd n K),
      ∃ y ∈ StatedOmega (StatedQuadOdd n K), x * y * x⁻¹ * y⁻¹ = g := by
  intro g hg
  obtain ⟨k₀, hk₀, um0, hum0, up0, hup0, hkg0⟩ := gauss_all h2 n g (omega_le_spinKer h2 n hg)
  obtain ⟨L, hL, um1, hum1, rfl⟩ := levi_decomp_low hum0
  obtain ⟨U, hU, up1, hup1, rfl⟩ := levi_decomp_up hup0
  obtain ⟨h, s, g₀, hs, hr, hsq, hg₀, hP⟩ := gl_factor h2 hn hL hU
  -- conjugate everything by `Lev(h)`
  set k : GL (Ix n) K := lev h * k₀ with hkdef
  have hk : k ∈ IsoGrp (StatedQuadOdd n K) := Subgroup.mul_mem _ (lev_mem_iso h) hk₀
  set um : GL (Ix n) K := lev h * um1 * (lev h)⁻¹ with humdef
  set up : GL (Ix n) K := lev h * up1 * (lev h)⁻¹ with hupdef
  have hum : um ∈ Qs n K true := lev_normalizes_Qs true h hum1
  have hup : up ∈ Qs n K false := lev_normalizes_Qs false h hup1
  set r : GL (Fin n) K := (g₀ * s * g₀⁻¹)⁻¹ with hrdef
  have hO := statedOmega_eq_IsoGrp (StatedQuadOdd n K)
  have hconj : ∀ {k w : GL (Ix n) K}, k ∈ IsoGrp (StatedQuadOdd n K) →
      w ∈ StatedOmega (StatedQuadOdd n K) → k * w * k⁻¹ ∈ StatedOmega (StatedQuadOdd n K) := by
    intro k w hk hw
    have hwO := omega_le_iso n hw
    rw [hO] at hw ⊢
    exact conj_mem_comm hk hw hwO
  have hkg : k * g * k⁻¹ = um * (lev s * lev r) * up := by
    have e1 : k * g * k⁻¹ = lev h * (k₀ * g * k₀⁻¹) * (lev h)⁻¹ := by
      rw [hkdef]; group
    have e2 : lev (h * (L * U) * h⁻¹) = lev h * lev (L * U) * (lev h)⁻¹ := by
      simp only [show ∀ x y : GL (Fin n) K, lev (x * y) = lev x * lev y from fun x y => levHom.map_mul x y,
        show ∀ x : GL (Fin n) K, lev x⁻¹ = (lev x)⁻¹ from fun x => levHom.map_inv x]
    have e3 : lev (L * U) = lev L * lev U := levHom.map_mul L U
    have e4 : lev (s * r) = lev s * lev r := levHom.map_mul s r
    have e5 : h * (L * U) * h⁻¹ = s * r := by rw [hP]
    rw [e1, hkg0, humdef, hupdef]
    have : lev (s * r) = lev h * (lev L * lev U) * (lev h)⁻¹ := by
      rw [← e3, ← e2, e5]
    rw [e4] at this
    rw [this]
    group
  have hlevinv : lev (r⁻¹) = (lev r)⁻¹ := levHom.map_inv r
  have hrinv : r⁻¹ = g₀ * s * g₀⁻¹ := by rw [hrdef, inv_inv]
  have hc : lev g₀ ∈ StatedOmega (StatedQuadOdd n K) := lev_mem_omega h2 hn g₀ hg₀
  have hcc : lev g₀ * lev s * (lev g₀)⁻¹ = (lev r)⁻¹ := by
    rw [← hlevinv, hrinv]
    have : lev (g₀ * s * g₀⁻¹) = lev g₀ * lev s * (lev g₀)⁻¹ := by
      have := levHom.map_mul (g₀ * s) g₀⁻¹
      rw [levHom.map_mul g₀ s, levHom.map_inv] at this
      exact this
    exact this.symm
  have hrw : WeakReg ((r⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by rw [hrinv]; exact hr
  obtain ⟨a, ha, m, hm, hame⟩ := commutator_of_levi_gauss (StatedOmega (StatedQuadOdd n K))
    (Qs n K true) (Qs n K false) (Qs_le_omega h2 hn true hs hsq) (Qs_le_omega h2 hn false hs hsq)
    (lev s) (lev r) (lev g₀) (lev_mem_omega h2 hn s hsq) hc (regular_Qs true hs)
    (fun w hw => by
      obtain ⟨x, hx, hxe⟩ := regular_Qs false hrw w hw
      refine ⟨x, hx, ?_⟩
      rw [hxe, hlevinv, inv_inv])
    hcc hum hup
  have hk' : k⁻¹ ∈ IsoGrp (StatedQuadOdd n K) := Subgroup.inv_mem _ hk
  refine ⟨k⁻¹ * a * k⁻¹⁻¹, ?_, k⁻¹ * m * k⁻¹⁻¹, ?_, ?_⟩
  · exact hconj hk' ha
  · exact hconj hk' hm
  · have e : k * g * k⁻¹ = a * m * a⁻¹ * m⁻¹ := by rw [hkg, hame]
    calc k⁻¹ * a * k⁻¹⁻¹ * (k⁻¹ * m * k⁻¹⁻¹) * (k⁻¹ * a * k⁻¹⁻¹)⁻¹ * (k⁻¹ * m * k⁻¹⁻¹)⁻¹
        = k⁻¹ * (a * m * a⁻¹ * m⁻¹) * k := by group
      _ = g := by rw [← e]; group

end CFSG.LeanEval.Ore
