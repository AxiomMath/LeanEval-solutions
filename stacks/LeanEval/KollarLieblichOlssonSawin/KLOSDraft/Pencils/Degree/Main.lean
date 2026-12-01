module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Nodes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Transport

set_option maxSynthPendingDepth 3

/-!
# Topological degree functions (book 6.4.8, 6.4.10, 6.4.11, 6.4.12)

`exists_pDeg_eq`: for an ample, complete, compatible family `P` of algebraic t-pencils there are an
ample `L` and a finite set `E` such that, for every selection `σ` of pencils from `P` (general
position for the relevant subvarieties and the centres `E`) and every normalising sequence `N`,
the topological function `pDeg σ N r` equals `deg_L(z) / deg_L(N r)`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

/-- A pencil in general position for a curve misses it in the base locus. -/
theorem disjoint_of_inGeneralPosition_curve {𝒟 : Set (Set (CodimOne X))} {B : Set X} {c : X}
    (hc : IsCurvePt c) (h : InGeneralPosition 𝒟 B c) : Disjoint (closure {c}) B := by
  rw [Set.disjoint_left]
  intro b hb hbB
  obtain ⟨w, hcw, hwb, hwc, hwb'⟩ := h.2 b ⟨hb, hbB⟩
  have h1 : w < c := lt_of_le_not_ge (show w ≤ c from hcw)
    (fun h => hwc ((hcw.antisymm (show w ⤳ c from h)).symm.eq))
  have h2 : b < w := lt_of_le_not_ge (show b ≤ w from hwb)
    (fun h => hwb' ((show w ⤳ b from hwb).antisymm (show b ⤳ w from h)).eq)
  have hc1 : height c = 1 := hc
  have hlt : height c < ⊤ := by rw [hc1]; exact ENat.coe_lt_top 1
  have hw : height w < ⊤ := lt_of_le_of_lt (Order.height_mono h1.le) hlt
  have e1 : height w < height c := Order.height_strictMono h1 hw
  have e2 : height b < height w := Order.height_strictMono h2
    (lt_of_le_of_lt (Order.height_mono h2.le) hw)
  rw [hc1] at e1
  have : height w = 0 := ENat.lt_one_iff_eq_zero.mp e1
  rw [this] at e2
  simp at e2

variable [IsIntegral X] [IsLocallyNoetherian X] [IsProper f]

/-- `tDeg` of a pencil proportional to `cycleDegree` on curves: the ratio of two curves. -/
theorem tDeg_ratio {𝒟 : Set (Set (CodimOne X))} {B : Set X} (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] {k : Type u} [Field k]
    {f : X ⟶ Spec (.of k)} [IsProper f] (hL : ∀ c : X, IsCurvePt c → 0 < cycleDegree k f L c)
    (p q : ℕ) (hp : 0 < p) (hq : 0 < q)
    (hpq : ∀ c : X, IsCurvePt c → Disjoint (closure {c}) B →
      (q : ℕ∞) * tDeg 𝒟 c = ((p * (cycleDegree k f L c).toNat : ℕ) : ℕ∞))
    (z w : X) (hz : IsCurvePt z) (hw : IsCurvePt w) (hzB : Disjoint (closure {z}) B)
    (hwB : Disjoint (closure {w}) B) :
    ((tDeg 𝒟 z).toNat : ℝ) / (tDeg 𝒟 w).toNat = (cycleDegree k f L z : ℝ) / cycleDegree k f L w := by
  have key : ∀ c, IsCurvePt c → Disjoint (closure {c}) B →
      (q : ℝ) * (tDeg 𝒟 c).toNat = p * (cycleDegree k f L c : ℝ) := by
    intro c hc hcB
    have h := hpq c hc hcB
    have hne : tDeg 𝒟 c ≠ ⊤ := by
      intro ht; rw [ht, ENat.mul_top (by exact_mod_cast hq.ne')] at h
      exact ENat.coe_ne_top _ h.symm
    obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.mp hne
    rw [← ht] at h ⊢
    have h' : q * t = p * (cycleDegree k f L c).toNat := by exact_mod_cast h
    have hpos := hL c hc
    have : ((cycleDegree k f L c).toNat : ℝ) = (cycleDegree k f L c : ℝ) := by
      have := Int.toNat_of_nonneg hpos.le
      exact_mod_cast this
    simp only [ENat.toNat_coe]
    rw [← this]; exact_mod_cast h'
  have hz' := key z hz hzB
  have hw' := key w hw hwB
  have hwpos : (0 : ℝ) < cycleDegree k f L w := by exact_mod_cast hL w hw
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hppos : (0 : ℝ) < p := by exact_mod_cast hp
  have htw : ((tDeg 𝒟 w).toNat : ℝ) = p * cycleDegree k f L w / q := by
    field_simp; linarith
  have htz : ((tDeg 𝒟 z).toNat : ℝ) = p * cycleDegree k f L z / q := by
    field_simp; linarith
  rw [htw, htz]
  field_simp

/-- **Book 6.4.8 + 6.4.10 + 6.4.11 + 6.4.12.** -/
theorem exists_pDeg_eq (hX : NPVar X k f) (d : ℕ) (hd1 : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (P : Set (Set (Set (CodimOne X))))
    (hcomp : IsCompatibleFamily P) (hcompl : IsCompleteFamily P)
    (hQ : ∀ 𝒟 ∈ P, IsQCartierPencilCof f 𝒟) :
    ∃ (L : X.Modules) (_ : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L),
      Scheme.Modules.IsAmple X L ∧
      ∀ (σ : Finset X → Set (Set (CodimOne X))) (N : ℕ → X), IsSelection P ∅ σ →
        (∀ r, 1 ≤ r → r ≤ d → height (N r) = r) →
        ∀ r, 1 ≤ r → r ≤ d → ∀ z : X, height z = r →
          pDeg σ N r z = (cycleDegree k f L z : ℝ) / cycleDegree k f L (N r) := by
  obtain ⟨L, hinv, hLE⟩ := exists_proportional_of_family hX d hd1 hdX P hcomp hcompl hQ
  have hL := isAmple_of_proportional hX d hd1 hdX P hcomp hcompl hQ L hLE
  refine ⟨L, hinv, hL, ?_⟩
  intro σ N hσ hN
  have pos : ∀ z : X, 1 ≤ height z → (0 : ℝ) < cycleDegree k f L z := fun z hz => by
    exact_mod_cast cycleDegree_pos hX L hL z hz
  -- data of the pencil selected for `{z, N r}`
  have data : ∀ z w : X, ∃ B, IsTPencilWith (σ {z, w}) B ∧
      InGeneralPosition (σ {z, w}) B z ∧
      InGeneralPosition (σ {z, w}) B w ∧ IsQCartierPencilCof f (σ {z, w}) ∧
      ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ ∀ c : X, IsCurvePt c → Disjoint (closure {c}) B →
        (q : ℕ∞) * tDeg (σ {z, w}) c = ((p * (cycleDegree k f L c).toNat : ℕ) : ℕ∞) := by
    intro z w
    obtain ⟨hmem, B, hB, hGP⟩ := hσ {z, w}
    exact ⟨B, hB, hGP z (by simp), hGP w (by simp), hQ _ hmem, hLE _ hmem B hB⟩
  have main : ∀ n : ℕ, ∀ z : X, height z = n + 1 → n + 1 ≤ d →
      pDeg σ N (n + 1) z = (cycleDegree k f L z : ℝ) / cycleDegree k f L (N (n + 1)) := by
    intro n
    induction n with
    | zero =>
      intro z hz _
      obtain ⟨B, hB, hz', hw', hQ', p, q, hp, hq, hpq⟩ := data z (N 1)
      have hNz : height (N 1) = 1 := hN 1 le_rfl hd1
      have hzc : IsCurvePt z := by simpa [IsCurvePt] using hz
      have hwc : IsCurvePt (N 1) := hNz
      have := tDeg_ratio L (fun c hc => by
          have := pos c (by rw [hc])
          exact_mod_cast this) p q hp hq hpq z (N 1) hzc hwc
        (disjoint_of_inGeneralPosition_curve hzc hz') (disjoint_of_inGeneralPosition_curve hwc hw')
      simpa [pDeg] using this
    | succ n ih =>
      intro z hz hnd
      obtain ⟨B, hB, hz', hw', hQ', p, q, hp, hq, hpq⟩ := data z (N (n + 2))
      have hNz : height (N (n + 2)) = n + 2 := hN (n + 2) (by omega) hnd
      obtain ⟨μ, hμ, hlift⟩ := liftDeg_cycleDegree hX d hd1 hdX L hL _ hQ' B hB p q hp hq hpq
        (n + 2) (by omega) hnd
      have hNn : height (N (n + 1)) = n + 1 := hN (n + 1) (by omega) (by omega)
      have hcpos := pos (N (n + 1)) (by rw [hNn]; exact_mod_cast Nat.succ_pos n)
      set c : ℝ := 1 / cycleDegree k f L (N (n + 1)) with hc
      have hcp : 0 < c := by positivity
      have hg : ∀ w, height w = ((n + 2 - 1 : ℕ) : ℕ∞) → pDeg σ N (n + 1) w = c * cycleDegree k f L w := by
        intro w hw
        have hw' : height w = n + 1 := hw
        rw [ih w hw' (by omega), hc]; ring
      have e1 := hlift c hcp _ hg z hz hz'
      have e2 := hlift c hcp _ hg (N (n + 2)) hNz hw'
      have hNpos := pos (N (n + 2)) (by rw [hNz]; exact_mod_cast Nat.succ_pos (n + 1))
      show liftDeg _ _ z / liftDeg _ _ (N (n + 2)) = _
      rw [e1, e2]
      field_simp
  intro r hr1 hrd z hz
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  exact main n z hz hrd

end KLOS

end
