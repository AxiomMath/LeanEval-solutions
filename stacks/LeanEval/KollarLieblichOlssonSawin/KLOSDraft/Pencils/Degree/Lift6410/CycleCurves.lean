module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.CycleStep

set_option maxSynthPendingDepth 3

/-!
# `cycle_curves` (book 6.4.10) from a one-step proved node

`cycle_step` (proved; intersection theory): if `z` has height `s + 1 ≥ 2`, `Z ∩ B` has
codimension `≥ 2` in `Z`, and `L` is ample, then for some `n > 0` there are finitely many points
`w_i` of height `s`, in general position for `𝒟`, and multiplicities `m_i` with
`n · (N · L^s · Z) = Σ m_i (N · L^{s-1} · W_i)` for all invertible `N`.

Intended proof: `n` large so that `nL` is very ample; take a section `σ` of `nL` not vanishing at
the generic point of `Z` nor at the generic points of the (finitely many) components of `Z ∩ B`
and not vanishing along any member of `𝒟` (for `d = 1`, `Z = X`); `div(σ|_Z) = Σ m_i [W_i]` is an
effective Cartier divisor on `Z`, `(N·(nL)·L^{s-1}·Z) = Σ m_i (N·L^{s-1}·W_i)` (restriction of an
effective Cartier divisor, Fulton 2.5 / Kleiman), and `W_i ∩ B` has codimension `≥ 2` in `W_i`
since `σ` avoids the components of `Z ∩ B` (each of codimension `≥ 2` in `Z`).

`cycle_curves_of_step` is the induction on `s` giving `cycle_curves`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Lift6410.CC

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsProper f]

/-- (CC-step, proved) one hyperplane section of `Z` by a general section of a multiple of `L`. -/
theorem cycle_step (hX : NPVar X k f) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hL : Scheme.Modules.IsAmple X L) (𝒟 : Set (Set (CodimOne X))) (hQ : IsQCartierPencilCof f 𝒟)
    (B : Set X)
    (hB : IsTPencilWith 𝒟 B) (s : ℕ) (hs : 1 ≤ s) (z : X) (hz : height z = ((s + 1 : ℕ) : ℕ∞))
    (hzD : ∀ D ∈ 𝒟, z ∉ tSupp D)
    (hzB : ∀ b ∈ closure {z} ∩ B, ∃ w : X, z ⤳ w ∧ w ⤳ b ∧ w ≠ z ∧ w ≠ b) :
    ∃ (n : ℕ) (ι : Type) (_ : Fintype ι) (w : ι → X) (m : ι → ℕ), 0 < n ∧
      (∀ i, height (w i) = (s : ℕ∞) ∧ InGeneralPosition 𝒟 B (w i)) ∧
      ∀ N : InvMod X, (n : ℤ) * mixedDeg k f N.M L z s =
        ∑ i, (m i : ℤ) * mixedDeg k f N.M L (w i) (s - 1) :=
  CS.cycle_step_of_parts hX L hL 𝒟 hQ B hB s hs z hz hzD hzB

/-- A point of height one in general position for a pencil misses the base locus. -/
theorem disjoint_of_gp_curve {𝒟 : Set (Set (CodimOne X))} {B : Set X} {c : X}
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

/-- Induction on `s`: `n^s (N · L^s · Z) = Σ m_i (N · C_i)` for curves `C_i`. -/
theorem cycle_curves_of_step (hX : NPVar X k f) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hL : Scheme.Modules.IsAmple X L) (𝒟 : Set (Set (CodimOne X))) (hQ : IsQCartierPencilCof f 𝒟)
    (B : Set X)
    (hB : IsTPencilWith 𝒟 B) : ∀ (s : ℕ), 1 ≤ s → ∀ (z : X),
    height z = ((s + 1 : ℕ) : ℕ∞) → (∀ D ∈ 𝒟, z ∉ tSupp D) →
    (∀ b ∈ closure {z} ∩ B, ∃ w : X, z ⤳ w ∧ w ⤳ b ∧ w ≠ z ∧ w ≠ b) →
    ∃ (n : ℕ) (ι : Type) (_ : Fintype ι) (c : ι → X) (m : ι → ℕ), 0 < n ∧
      (∀ i, IsCurvePt (c i) ∧ Disjoint (closure {c i}) B ∧ InGeneralPosition 𝒟 B (c i)) ∧
      ∀ N : InvMod X, (n : ℤ) ^ s * mixedDeg k f N.M L z s =
        ∑ i, (m i : ℤ) * mixedDeg k f N.M L (c i) 0 := by
  intro s
  induction s with
  | zero => intro h; omega
  | succ s ih =>
    intro _ z hz hzD hzB
    obtain ⟨n, ι, hι, w, m, hn, hw, hrel⟩ := cycle_step hX L hL 𝒟 hQ B hB (s + 1) le_add_self z hz hzD hzB
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · -- s + 1 = 1: the `w i` are curves
      refine ⟨n, ι, hι, w, m, hn, ?_, ?_⟩
      · intro i
        have hc : IsCurvePt (w i) := by simpa [IsCurvePt] using (hw i).1
        exact ⟨hc, disjoint_of_gp_curve hc (hw i).2, (hw i).2⟩
      · intro N
        simpa using hrel N
    · -- recursion on each `w i`
      have hrec : ∀ i, ∃ (n' : ℕ) (ι' : Type) (_ : Fintype ι') (c : ι' → X) (m' : ι' → ℕ),
          0 < n' ∧
          (∀ j, IsCurvePt (c j) ∧ Disjoint (closure {c j}) B ∧ InGeneralPosition 𝒟 B (c j)) ∧
          ∀ N : InvMod X, (n' : ℤ) ^ s * mixedDeg k f N.M L (w i) s =
            ∑ j, (m' j : ℤ) * mixedDeg k f N.M L (c j) 0 := fun i =>
        ih hs (w i) (by simpa using (hw i).1) (fun D hD => (hw i).2.1 (by
          rw [(hw i).1]; exact_mod_cast Nat.succ_pos s) D hD) (hw i).2.2
      choose n' ι' hι' c m' hn' hc hrel' using hrec
      -- common multiplier `P = ∏ n' i`
      let P : ℕ := ∏ i, n' i
      have hP : 0 < P := Finset.prod_pos fun i _ => hn' i
      have hdvd : ∀ i, n' i ∣ P := fun i => Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      have hA : 0 < n * P ^ s := Nat.mul_pos hn (pow_pos hP s)
      refine ⟨n * P ^ s, Σ i, ι' i, inferInstance, fun p => c p.1 p.2,
        fun p => (n * P ^ s) ^ s * (m p.1 * (P / n' p.1) ^ s * m' p.1 p.2), hA, ?_, ?_⟩
      · intro p; exact hc p.1 p.2
      · intro N
        have h1 : (n : ℤ) * mixedDeg k f N.M L z (s + 1) =
            ∑ i, (m i : ℤ) * mixedDeg k f N.M L (w i) s := by simpa using hrel N
        have h2 : ∀ i, (P : ℤ) ^ s * mixedDeg k f N.M L (w i) s =
            ((P / n' i : ℕ) : ℤ) ^ s * ∑ j, (m' i j : ℤ) * mixedDeg k f N.M L (c i j) 0 := by
          intro i
          rw [← hrel' i N, ← mul_assoc, ← mul_pow]
          congr 2
          exact_mod_cast (Nat.div_mul_cancel (hdvd i)).symm
        rw [Fintype.sum_sigma]
        push_cast
        calc ((n : ℤ) * (P : ℤ) ^ s) ^ (s + 1) * mixedDeg k f N.M L z (s + 1)
            = ((n : ℤ) * (P : ℤ) ^ s) ^ s * ((P : ℤ) ^ s * ((n : ℤ) * mixedDeg k f N.M L z (s + 1))) := by
              ring
          _ = ((n : ℤ) * (P : ℤ) ^ s) ^ s * ∑ i, (m i : ℤ) *
                ((P : ℤ) ^ s * mixedDeg k f N.M L (w i) s) := by
              rw [h1, Finset.mul_sum]
              refine congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
          _ = _ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [h2 i, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              push_cast
              ring

end KLOS.Lift6410.CC

end
