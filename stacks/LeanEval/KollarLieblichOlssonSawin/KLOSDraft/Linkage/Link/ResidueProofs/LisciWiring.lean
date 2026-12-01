module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.BertiniPoint
public import StacksFrontier.AlgebraicGeometry.AmpleBridge.Basic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.SimBridge

set_option maxSynthPendingDepth 3

/-!
# From general sections to `L`-iscis (wiring for `exists_lisci_transversal`, `exists_lisci_pair`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample
  KLOS.LeanEvalDefs KLOS.Bertini
  Stacks.SectionsVanishingOnSubscheme

universe u

namespace KLOS

namespace Link

namespace Res

/-- The two notions of ampleness agree (converse of `Stacks.Ample.isAmple_of_modulesIsAmple`). -/
theorem modulesIsAmple_of_isAmple {X : Scheme.{u}} (L : X.Modules) [IsInvertibleModule X L]
    (h : Stacks.Ample.IsAmple X L) : Scheme.Modules.IsAmple X L :=
  (Stacks.AmpleBridge.isAmple_iff_isAmple X L).1 h

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
  [IsLocallyNoetherian X] {f : X ⟶ Spec (.of k)}

/-- General complete intersections of `r' = n - c` ample divisors through `p`, satisfying an extra
property `Q` that holds generally for sections of every ample `L`, are `L`-iscis regular at `p`. -/
theorem exists_lisci_of_bertini [CharZero k] {n r : ℕ} (h : Hr X k f n r) {H₀ : CodimOne X}
    (h₀ : saOf X H₀ H₀) (p : X) (hp : IsClosed {p}) (hpns : p ∈ nonsingularLocus X)
    (r' : ℕ) (hr'0 : 0 < r') (hr'n : r' < n) (Q : Set X → Prop)
    (hQ : ∀ (L : X.Modules) [IsInvertibleModule X L], Scheme.Modules.IsAmple X L →
      ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → ∀ [FiniteDimensional k (VP f L {p} m)],
        IsGeneral (k := k) (V := Fin (n - r') → VP f L {p} m) (fun s => Q (tupleLocus f L s))) :
    ∃ W : Set X, IsLisci (saOf X) n r' H₀ W ∧ Q W ∧ p ∈ W ∧
      ∃ w : redSub W, redSubι W w = p ∧ IsRegularLocalRing ((redSub W).presheaf.stalk w) := by
  classical
  haveI : CharZero k := h.np.charZero
  haveI : IsProper f := isProper_of_isProjectiveHom h.np.proj
  obtain ⟨L, hLinv, hL, hQL⟩ := exists_ample_inQL h.np h₀
  have hc : n - r' < n := by omega
  obtain ⟨m₁, hm₁⟩ := bertini_points_ci f L h.np h.dim (modulesIsAmple_of_isAmple L hL) {p} (Set.finite_singleton p)
    (by simpa using hp) p rfl hpns (n - r') hc
  obtain ⟨m₂, hm₂⟩ := hQ L (modulesIsAmple_of_isAmple L hL)
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = max (max m₁ m₂) 1 :=
    ⟨(max (max m₁ m₂) 1).toNat, Int.toNat_of_nonneg (le_trans (by norm_num) (le_max_right _ _))⟩
  have ha1 : 1 ≤ (a : ℤ) := by rw [ha]; exact le_max_right _ _
  haveI := finiteDimensional_vanishingSections f L {p} (a : ℤ)
  have g1 := hm₁ (a : ℤ) (by rw [ha]; exact le_trans (le_max_left _ _) (le_max_left _ _))
  have g2 := hm₂ (a : ℤ) (by rw [ha]; exact le_trans (le_max_right _ _) (le_max_left _ _))
  obtain ⟨s, hs1, hs2⟩ := (g1.and g2).exists
  obtain ⟨⟨H, hH⟩, hP, hirr, hdim, w, hw, hwreg⟩ := hs1
  refine ⟨tupleLocus f L s, ⟨?_, hirr, ?_, H, fun i => ?_, ?_⟩, hs2, ?_, w, hw, hwreg⟩
  · -- closed
    have : tupleLocus f L s = ⋂ i, PD (H i) := by
      simp only [tupleLocus, hH]
    rw [this]
    exact isClosed_iInter fun i => isClosed_closure
  · rw [hdim, Nat.sub_sub_self hr'n.le]
  · -- `H i ~sa H₀`
    rw [sa_iff_inQL h.np L hL hQL]
    refine ⟨a, by omega, Bertini.sec (s i), ?_⟩
    rw [← zeroLocus_eq_compl_nonvanishing, hH]
  · have : tupleLocus f L s = ⋂ i, PD (H i) := by
      simp only [tupleLocus, hH]
    exact this
  · exact hP (Set.mem_singleton p)

end Res

end Link

end KLOS

end
