module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.Neron
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.Facts
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.Pencil
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Ci
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.External
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Curves.Generic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Curves.Step
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Serre.Gen
public import StacksFrontier.AlgebraicGeometry.EnriquesSeveriZariski.GlobalSections
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroCyclesBertiniCutStep
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.LayerAProofs.Base

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Proof skeleton for 8.5.12 and `exists_disjoint_curves_detect`

**Statement mismatch (reported).** `exists_generic_curves_detect` (Detect.lean) asserts that the
good curves form an `IsGeneric` set (contain a nonempty Zariski-open of the product of the section
spaces). The book (8.5.12) only claims a *dense subset* `U`, and the proof only gives that: the
good curves come from pencils, where Néron's theorem and `relations_of_base_points` (8.4.7) yield
an infinite set `N` of parameters `u`, not an open one. So the provable form is
`exists_dense_curves_detect` below (`IsZDense`). The disjointness statement follows from the dense
form together with the genuinely open condition `avoids`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

variable [IsIntegral X] [IsLocallyNoetherian X]

/-- **Leaf (8.5.12, dense form)**: the corrected conclusion of `exists_generic_curves_detect`.
Proof: reduce to a surface by `ci_generic_good`, pencils with prescribed base points (G5, G6),
`relations_of_base_points` (8.4.7), `detectsLinSim_of_rank_one` (8.5.11); the good set is dense
because for each *nonempty open* `U` of choices of the surface and the pencil's second generator,
the infinite set `N` of 8.4.7 meets `U`.
**Note:** `relations_of_base_points` has `hBcomp` over the members at *all* closed points of `𝔸¹_K`
(irreducible binary forms `g`, `pencilFormZero`), not just `K`-rational `u`; the eventual proof
must supply `J` with all components of reducible members at non-rational points as well. -/
theorem exists_dense_curves_detect (hX : NPVar X k f)
    (n : ℕ) (hn : topologicalKrullDim X = n) (hn3 : 3 ≤ n) (A : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A] (hA : Scheme.Modules.IsAmple X A)
    (c : ℕ) (hc : c + 2 = n) (xs : Finset (CodimOne X)) :
    ∃ a : ℕ, 0 < a ∧ ∃ M : ℕ, ∀ m' : Fin c → ℕ, (∀ i, M ≤ m' i ∧ a ∣ m' i) →
      ∃ M₁ : ℕ, ∀ m₁ : ℕ, M₁ ≤ m₁ → a ∣ m₁ →
      IsZDense f (curveFam A m₁ m')
        {s | IsIrreducible (ciSet (curveFam A m₁ m') s) ∧
          topologicalKrullDim (ciSet (curveFam A m₁ m') s) = 1 ∧
          ∀ x ∈ xs, DetectsLinSim (ciSet (curveFam A m₁ m') s) x} := by
  obtain ⟨a, ha, M, h⟩ := Dense.pencil_infinite_aux hX n hn hn3 A hA c hc xs
  refine ⟨a, ha, M, fun m' hm' => ?_⟩
  obtain ⟨M₁, h₁⟩ := h m' hm'
  refine ⟨M₁, fun m₁ h1 h2 => ?_⟩
  obtain ⟨T, hT, hpen⟩ := h₁ m₁ h1 h2
  exact Dense.zdense_of_pencil hX A m₁ m' xs T hT hpen

theorem topologicalKrullDim_empty_le {Y : Type*} [TopologicalSpace Y] :
    topologicalKrullDim (∅ : Set Y) ≤ 1 := by
  haveI : IsEmpty (TopologicalSpace.IrreducibleCloseds (∅ : Set Y)) :=
    ⟨fun s => s.isIrreducible.nonempty.some.2.elim⟩
  rw [topologicalKrullDim, Order.krullDim_eq_bot]
  exact bot_le

/-- Zero sets of sections are closed (`nonvanishingLocus` is open). -/
theorem isClosed_ciSet {ι : Type} (M : ι → X.Modules)
    [∀ i, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (M i)] (s : ∀ i, Γ(M i, ⊤)) :
    IsClosed (ciSet M s) := by
  refine isClosed_iInter fun i => ?_
  unfold zeroSetOf
  rw [isClosed_compl_iff]
  haveI : Stacks.Ample.IsInvertibleModule X (M i) := inferInstance
  exact Stacks.NonvanishingOpen.isOpen_nonvanishingLocus X (M i) (s i)

/-- A normal projective variety carries an ample invertible sheaf and has natural-number
dimension. -/
theorem exists_ample_invertible (hX : NPVar X k f) :
    ∃ (A : X.Modules) (_ : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A),
      Scheme.Modules.IsAmple X A :=
  haveI := hX.isIntegral
  haveI := hX.isLocallyNoetherian
  NPVar.exists_ample hX

theorem exists_natCast_krullDim (hX : NPVar X k f) : ∃ n : ℕ, topologicalKrullDim X = n :=
  hX.exists_dim

/-- Global sections of a power of an invertible sheaf on an `NPVar` are finite dimensional. -/
theorem finiteDimensional_sections' (hX : NPVar X k f) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (m : ℕ) :
    FiniteDimensional k (Stacks.Bertini.globalSections k f (tpow X L m)) := by
  haveI := hX.isProper
  have : (tpow X L m).IsCoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible X _
  have := AlgebraicGeometry.finiteDimensional_globalSectionsOverField (k := k) (f := f)
    (tpow X L m)
  exact LinearEquiv.finiteDimensional
    (Stacks.Chow.BertiniChain.globalSectionsLinearEquiv k f _).symm

/-- **Leaf (open avoidance condition)**: for `m ≫ 0` and `Z` closed of dimension `≤ 1`, a general
complete intersection of `c + 1 = dim X - 1` sections avoids `Z` (`dim X ≥ 3`; the sections of
`A^m` are base-point-free and separate, so each section cuts the dimension of the
`Z ∩ Z(s₁…sⱼ)` by one). -/
theorem exists_generic_avoids (hX : NPVar X k f) (n : ℕ) (hn : topologicalKrullDim X = n)
    (hn3 : 3 ≤ n) (A : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]
    (hA : Scheme.Modules.IsAmple X A) (c : ℕ) (hc : c + 2 = n) :
    ∃ M : ℕ, ∀ (m₁ : ℕ) (m' : Fin c → ℕ), M ≤ m₁ → (∀ i, M ≤ m' i) →
      ∀ Z : Set X, IsClosed Z → topologicalKrullDim Z ≤ 1 →
        IsGeneric f (curveFam A m₁ m') {s | Disjoint (ciSet (curveFam A m₁ m') s) Z} := by
  haveI := hX.isIntegral
  haveI := hX.isLocallyNoetherian
  haveI := hX.isProper
  haveI : Infinite k := by haveI := hX.charZero; infer_instance
  haveI : IsNoetherian X := isNoetherian_of_isProjectiveHom hX.proj
  haveI : TopologicalSpace.NoetherianSpace X := inferInstance
  obtain ⟨M₀, hM₀⟩ := KLOS.Serre.exists_nv_of_mem_sectionsVanishingOn f A hA ∅ isClosed_empty
  have hdim : topologicalKrullDim X ≠ ⊤ := by
    rw [hn]
    have h : ((n : ℕ∞) : WithBot ℕ∞) < ((⊤ : ℕ∞) : WithBot ℕ∞) :=
      WithBot.coe_lt_coe.2 (ENat.coe_lt_top n)
    exact ne_of_lt (lt_of_eq_of_lt (by norm_cast) h)
  have hc1 : 1 ≤ c := by omega
  refine ⟨M₀, fun m₁ m' h₁ h' Z hZ hZdim => ?_⟩
  have hbpf : ∀ i : Fin (c + 1), ∀ x : X, ∃ s : Γ(curveFam A m₁ m' i, ⊤),
      x ∉ zeroSetOf (curveFam A m₁ m' i) s := by
    intro i x
    obtain ⟨s, -, hs⟩ := hM₀ ((Fin.cons m₁ m' : Fin (c + 1) → ℕ) i) (by
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using h₁
      · simpa using h' j) x (by simp)
    exact ⟨s, fun h => h hs⟩
  obtain ⟨s, hs⟩ := Avoid.exists_tuple_cut f hdim (curveFam A m₁ m') hbpf hZ
  haveI : ∀ i, FiniteDimensional k (Stacks.Bertini.globalSections k f (curveFam A m₁ m' i)) :=
    fun i => finiteDimensional_sections' hX A _
  refine Avoid.isGeneric_disjoint f (curveFam A m₁ m') Z hZ ⟨s, ?_⟩
  rw [Set.disjoint_right]
  intro x hxZ hxci
  have hne : Nonempty (↥(Z ∩ ciSet (curveFam A m₁ m') s)) := ⟨⟨x, hxZ, hxci⟩⟩
  have h0 := topologicalKrullDim_nonneg (T := ↥(Z ∩ ciSet (curveFam A m₁ m') s))
  have h2 : (0 : WithBot ℕ∞) + (c + 1 : ℕ) ≤ 1 := le_trans (add_le_add_left h0 _ |> fun h => by simpa using h)
    (hs.trans hZdim)
  norm_cast at h2
  omega

/-- Two prime divisors are detected by disjoint closed irreducible curves. -/
theorem disjoint_curves (hX : NPVar X k f) (hn3 : 3 ≤ topologicalKrullDim X)
    (x₁ x₂ : CodimOne X) :
    ∃ Z₁ Z₂ : Set X, IsClosed Z₁ ∧ IsClosed Z₂ ∧ IsIrreducible Z₁ ∧ IsIrreducible Z₂ ∧
      Disjoint Z₁ Z₂ ∧ topologicalKrullDim Z₁ = 1 ∧ topologicalKrullDim Z₂ = 1 ∧
      DetectsLinSim Z₁ x₁ ∧ DetectsLinSim Z₂ x₂ := by
  obtain ⟨A, hAi, hA⟩ := exists_ample_invertible hX
  obtain ⟨n, hn⟩ := exists_natCast_krullDim hX
  have hn3' : 3 ≤ n := by
    rw [hn] at hn3
    exact_mod_cast hn3
  obtain ⟨c, hc⟩ : ∃ c, c + 2 = n := ⟨n - 2, by omega⟩
  obtain ⟨a₁, ha₁, M₁, h₁⟩ := exists_dense_curves_detect (f := f) hX n hn hn3' A hA c hc {x₁}
  obtain ⟨a₂, ha₂, M₂, h₂⟩ := exists_dense_curves_detect (f := f) hX n hn hn3' A hA c hc {x₂}
  obtain ⟨M₃, h₃⟩ := exists_generic_avoids (f := f) hX n hn hn3' A hA c hc
  set a : ℕ := a₁ * a₂ with ha
  have hapos : 0 < a := Nat.mul_pos ha₁ ha₂
  set m' : Fin c → ℕ := fun _ => a * max (max M₁ M₂) M₃ with hm'
  have hm'ge : ∀ B : ℕ, B ≤ max (max M₁ M₂) M₃ → ∀ i, B ≤ m' i := fun B hB i =>
    hB.trans (Nat.le_mul_of_pos_left _ hapos)
  obtain ⟨N₁, g₁⟩ := h₁ m' fun i => ⟨hm'ge _ (by simp [hm']) i,
    Dvd.dvd.mul_right (dvd_mul_right a₁ a₂) _⟩
  obtain ⟨N₂, g₂⟩ := h₂ m' fun i => ⟨hm'ge _ (by simp [hm']) i,
    Dvd.dvd.mul_right (dvd_mul_left a₂ a₁) _⟩
  set m₁ : ℕ := a * max (max N₁ N₂) M₃ with hm₁
  have hm₁ge : ∀ B : ℕ, B ≤ max (max N₁ N₂) M₃ → B ≤ m₁ := fun B hB =>
    hB.trans (Nat.le_mul_of_pos_left _ hapos)
  have hm₁M : M₃ ≤ m₁ := hm₁ge _ (by simp)
  have hm'M : ∀ i, M₃ ≤ m' i := hm'ge _ (by simp)
  have G₀ : IsGeneric f (curveFam A m₁ m') {s | Disjoint (ciSet (curveFam A m₁ m') s) ∅} := h₃ m₁ m' hm₁M hm'M ∅ isClosed_empty topologicalKrullDim_empty_le
  have U₁ := g₁ m₁ (hm₁ge _ (by simp)) (Dvd.dvd.mul_right (dvd_mul_right a₁ a₂) _)
  have U₂ := g₂ m₁ (hm₁ge _ (by simp)) (Dvd.dvd.mul_right (dvd_mul_left a₂ a₁) _)
  obtain ⟨s₁, -, hirr₁, hdim₁, hdet₁⟩ := IsGeneric.inter_zdense_nonempty G₀ U₁
  have G₁ : IsGeneric f (curveFam A m₁ m') {s | Disjoint (ciSet (curveFam A m₁ m') s) (ciSet (curveFam A m₁ m') s₁)} := h₃ m₁ m' hm₁M hm'M (ciSet (curveFam A m₁ m') s₁) (isClosed_ciSet _ _)
    (by rw [hdim₁])
  obtain ⟨s₂, hdisj, hirr₂, hdim₂, hdet₂⟩ := IsGeneric.inter_zdense_nonempty G₁ U₂
  exact ⟨_, _, isClosed_ciSet _ _, isClosed_ciSet _ _, hirr₁, hirr₂, hdisj.symm, hdim₁, hdim₂,
    hdet₁ x₁ (Finset.mem_singleton_self _), hdet₂ x₂ (Finset.mem_singleton_self _)⟩

end KLOS.Lsim

end
