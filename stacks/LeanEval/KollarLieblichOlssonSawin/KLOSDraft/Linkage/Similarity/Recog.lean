module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.Detect
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.SimProofs.Vanishing
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.Basic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.BridgeConv
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.BridgeDirect
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.AmpleCritSec
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.QCartierMain
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.AmpleOfCrit

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Recognition of ample `ℚ`-Cartier prime divisors and of `~sa` (book 8.5.15, 8.5.17)

* `isAmpleDiv_iff_ampleCrit` (8.5.15): for `NPVar X` of dimension `≥ 3`, a prime divisor is an
  ample `ℚ`-Cartier divisor iff the topological predicate `AmpleCrit` holds.
  (⇒) bridge `exists_ample_section_of_isAmpleDiv` + `ampleCrit_of_ample_section` (Serre vanishing);
  (⇐) `isQCartier_of_ampleCrit` (uses 8.5.10 via a detecting divisor avoiding two points) and
  `isAmpleDiv_of_ampleCrit_qcartier` (stable base locus argument, Gap G11).
* `linSimilar_iff_simCrit` (8.5.17): for ample `ℚ`-Cartier prime divisors, `H₁ ~s H₂` iff `SimCrit`.
  (⇒) `exists_ample_prime_with_prescribed_restriction` (Serre vanishing + Bertini II 10.1.15);
  (⇐) disjoint detecting curves (`exists_disjoint_curves_detect`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Classical

universe u

namespace KLOS

section Divisors

variable {X : Scheme.{u}}

theorem supp_primeDiv (x : CodimOne X) : Div.supp (primeDiv x) = closure {x.1} :=
  Lsim.supp_primeDiv x

theorem primeDiv_nonneg (x : CodimOne X) : 0 ≤ primeDiv x := by
  intro y
  by_cases h : y = x
  · subst h; simp [primeDiv]
  · simp [primeDiv, Pi.single_eq_of_ne h]

theorem primeDiv_isFin (x : CodimOne X) : (primeDiv x).IsFin :=
  (Set.finite_singleton x).subset fun y hy => by
    by_contra h
    exact hy (by simp [primeDiv, Pi.single_eq_of_ne (show y ≠ x from h)])

variable [IsIntegral X] [IsLocallyNoetherian X]

theorem LinSimilar.symm {D₁ D₂ : Div X} (h : LinSimilar D₁ D₂) : LinSimilar D₂ D₁ :=
  Lsim.linSimilar_symm h

theorem LinSimilar.trans {D₁ D₂ D₃ : Div X} (h : LinSimilar D₁ D₂) (h' : LinSimilar D₂ D₃) :
    LinSimilar D₁ D₃ :=
  Lsim.linSimilar_trans h h'

end Divisors

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X]

/-! ### Bridge: ample `ℚ`-Cartier prime divisors and ample line bundles -/

/-- An ample `ℚ`-Cartier prime divisor `H` is the zero set of a section of a positive power of an
ample invertible sheaf (`𝒪(mH)` with its canonical section). -/
theorem exists_ample_section_of_isAmpleDiv (hX : NPVar X k f) (x : CodimOne X)
    (h : IsAmpleDiv (primeDiv x)) :
    ∃ (L : X.Modules) (_ : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L),
      Scheme.Modules.IsAmple X L ∧ ∃ m : ℕ, 1 ≤ m ∧ ∃ s : Γ(tpow X L m, ⊤),
        zeroSetOf (tpow X L m) s = closure {x.1} :=
  Lsim.exists_ample_section_of_isAmpleDiv_aux hX x h

/-- Conversely, a prime divisor which is the zero set of a section of a positive tensor power of
an ample invertible sheaf is an ample `ℚ`-Cartier divisor. -/
theorem isAmpleDiv_of_ample_section (hX : NPVar X k f) (x : CodimOne X) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (hL : Scheme.Modules.IsAmple X L)
    (m : ℕ) (hm : 1 ≤ m) (s : Γ(tpow X L m, ⊤)) (hs : zeroSetOf (tpow X L m) s = closure {x.1}) :
    IsAmpleDiv (primeDiv x) :=
  Lsim.isAmpleDiv_of_ample_section_aux x L hL m hm s hs

/-! ### 8.5.15 -/

/-- 8.5.15 (⇒): Serre vanishing for `ℐ_{D ⊔ {p, q}} ⊗ 𝒪(mH)`, `m ≫ 0`, gives a section with
prescribed restriction to `D`, nonvanishing at `p` and vanishing at `q`. -/
theorem ampleCrit_of_ample_section (hX : NPVar X k f) (x : CodimOne X) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (hL : Scheme.Modules.IsAmple X L)
    (m : ℕ) (hm : 1 ≤ m) (s : Γ(tpow X L m, ⊤)) (hs : zeroSetOf (tpow X L m) s = closure {x.1}) :
    AmpleCrit X x :=
  Lsim.ampleCrit_of_section_prescribed hX x L hL m hm s hs

/-- 8.5.15 (⇐), first half: `AmpleCrit` makes `H` `ℚ`-Cartier. Take a divisor `D` avoiding `p, q`
that detects linear similarity to `H` (8.5.10 with `c = 1`; needs `dim X ≥ 3`), then the divisor
`H(p,q)` is `~s H` and does not contain `p`, so `H` is `ℚ`-Cartier at `p`. -/
theorem isQCartier_of_ampleCrit (hX : NPVar X k f) (hn3 : 3 ≤ topologicalKrullDim X)
    (x : CodimOne X) (h : AmpleCrit X x) : IsQCartier (primeDiv x) :=
  Lsim.isQCartier_of_ampleCrit_aux hX hn3 x h

/-- 8.5.15 (⇐), second half: a `ℚ`-Cartier prime divisor satisfying `AmpleCrit` is ample
(stable base locus of `|mNH|` is empty, `φ_{m m₀}` is injective on closed points, quasi-finite and
projective, hence finite; Gap G11). -/
theorem isAmpleDiv_of_ampleCrit_qcartier (hX : NPVar X k f) (hn3 : 3 ≤ topologicalKrullDim X)
    (x : CodimOne X)
    (hq : IsQCartier (primeDiv x)) (h : AmpleCrit X x) : IsAmpleDiv (primeDiv x) :=
  Lsim.isAmpleDiv_of_ampleCrit_qcartier_aux hX hn3 x hq h

/-- **Theorem 8.5.15** (recognition of ample `ℚ`-Cartier prime divisors). -/
theorem isAmpleDiv_iff_ampleCrit (hX : NPVar X k f) (hn3 : 3 ≤ topologicalKrullDim X)
    (x : CodimOne X) : IsAmpleDiv (primeDiv x) ↔ AmpleCrit X x := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨L, hinv, hL, m, hm, s, hs⟩ := exists_ample_section_of_isAmpleDiv hX x h
    exact ampleCrit_of_ample_section hX x L hL m hm s hs
  · exact isAmpleDiv_of_ampleCrit_qcartier hX hn3 x (isQCartier_of_ampleCrit hX hn3 x h) h

/-! ### 8.5.17 -/

/-- 8.5.17 (3) ⇒ (5), the core: if `H₁ ~s H₂` are ample `ℚ`-Cartier prime divisors and `Z₁, Z₂`
are disjoint closed irreducible subsets of dimension `≥ 1`, there is an ample `ℚ`-Cartier prime
divisor `H'` with `H' ∩ Zᵢ = Hᵢ ∩ Zᵢ`. (Serre vanishing for `ℐ_{Z₁ ⊔ Z₂}`, the sections vanishing
on `Z₁ ⊔ Z₂` separate points of the complement, Bertini II 10.1.15, reduction of the member.) -/
theorem exists_ample_prime_with_prescribed_restriction (hX : NPVar X k f)
    (hn3 : 3 ≤ topologicalKrullDim X) (x₁ x₂ : CodimOne X)
    (h₁ : IsAmpleDiv (primeDiv x₁)) (h₂ : IsAmpleDiv (primeDiv x₂))
    (hsim : LinSimilar (primeDiv x₁) (primeDiv x₂)) (Z₁ Z₂ : Set X) (hZ₁ : IsClosed Z₁)
    (hZ₂ : IsClosed Z₂) (hi₁ : IsIrreducible Z₁) (hi₂ : IsIrreducible Z₂) (hd : Disjoint Z₁ Z₂)
    (hdim₁ : 1 ≤ topologicalKrullDim Z₁) (hdim₂ : 1 ≤ topologicalKrullDim Z₂) :
    ∃ y : CodimOne X, IsAmpleDiv (primeDiv y) ∧ closure {y.1} ∩ Z₁ = closure {x₁.1} ∩ Z₁ ∧
      closure {y.1} ∩ Z₂ = closure {x₂.1} ∩ Z₂ := by
  haveI := hX.charZero
  haveI := hX.irreducible
  haveI := hX.isProper
  haveI : Infinite k := Infinite.of_injective ((↑) : ℕ → k) Nat.cast_injective
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f (Y := Spec (.of k))
  have hn2 : 2 ≤ topologicalKrullDim X := le_trans (by norm_num) hn3
  obtain ⟨L, hinv, hL, m₀, hm₀, hu⟩ := Lsim.exists_common_bundle hX x₁ x₂ h₁ h₂ hsim
  obtain ⟨M₀, hM⟩ := Lsim.exists_vanishing_system (f := f) hX hn2 L hL Z₁ Z₂ hZ₁ hZ₂ hi₁ hi₂ hd hdim₁ hdim₂ x₁ x₂
  have hj : 1 ≤ M₀ + 1 := by omega
  obtain ⟨u₁, u₂, hu₁, hu₂⟩ := hu (M₀ + 1) hj
  have hm : M₀ ≤ m₀ * (M₀ + 1) := by nlinarith
  obtain ⟨V, hfd, c, hc, hmob, himg, hcp⟩ := hM _ hm u₁ u₂ hu₁ hu₂
  have hB := Bertini.bertini_irreducible f V hmob himg
  have hG := hB.and (Lsim.isGeneral_linearForm_ne_zero c hc)
  obtain ⟨s, hirr, hcs⟩ := hG.exists
  have hs0 : Bertini.sec s ≠ 0 := fun h0 => hcs (by
    have : s = 0 := Subtype.ext h0
    rw [this, map_zero])
  have hirr' : IsIrreducible (zeroSetOf (tpow X L (m₀ * (M₀ + 1))) (Bertini.sec s)) := by
    rw [← Lsim.zeroLocus_eq_zeroSetOf]; exact hirr
  obtain ⟨y, hy⟩ := Lsim.exists_eq_closure_of_isDivSet_of_isIrreducible
    (isDivSet_zeroSetOf _ (Bertini.sec s) (Lsim.zeroSetOf_ne_univ_of_ne_zero _ _ hs0)) hirr'
  have hm1 : 1 ≤ m₀ * (M₀ + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  obtain ⟨e₁, e₂⟩ := hcp s hcs
  refine ⟨y, isAmpleDiv_of_ample_section hX y L hL _ hm1 (Bertini.sec s) hy, ?_, ?_⟩
  · rw [← hy]; exact e₁
  · rw [← hy]; exact e₂

/-- **Theorem 8.5.17** (recognition of `~sa`): for ample `ℚ`-Cartier prime divisors, `H₁ ~s H₂`
iff the topological predicate `SimCrit` holds. -/
theorem linSimilar_iff_simCrit (hX : NPVar X k f) (hn3 : 3 ≤ topologicalKrullDim X)
    (x₁ x₂ : CodimOne X) (h₁ : IsAmpleDiv (primeDiv x₁)) (h₂ : IsAmpleDiv (primeDiv x₂)) :
    LinSimilar (primeDiv x₁) (primeDiv x₂) ↔ SimCrit X x₁ x₂ := by
  refine ⟨fun hsim Z₁ Z₂ hZ₁ hZ₂ hi₁ hi₂ hd hdim₁ hdim₂ => ?_, fun hS => ?_⟩
  · obtain ⟨y, hy, e₁, e₂⟩ := exists_ample_prime_with_prescribed_restriction hX hn3 x₁ x₂ h₁ h₂
      hsim Z₁ Z₂ hZ₁ hZ₂ hi₁ hi₂ hd hdim₁ hdim₂
    exact ⟨y, (isAmpleDiv_iff_ampleCrit hX hn3 y).1 hy, e₁, e₂⟩
  · obtain ⟨Z₁, Z₂, hc₁, hc₂, hi₁, hi₂, hd, hd₁, hd₂, hdet₁, hdet₂⟩ :=
      exists_disjoint_curves_detect hX hn3 x₁ x₂
    obtain ⟨y, hy, e₁, e₂⟩ := hS Z₁ Z₂ hc₁ hc₂ hi₁ hi₂ hd (le_of_eq hd₁.symm) (le_of_eq hd₂.symm)
    have s₁ : LinSimilar (primeDiv y) (primeDiv x₁) :=
      hdet₁ _ (primeDiv_nonneg y) (primeDiv_isFin y) (by rw [supp_primeDiv]; exact e₁)
    have s₂ : LinSimilar (primeDiv y) (primeDiv x₂) :=
      hdet₂ _ (primeDiv_nonneg y) (primeDiv_isFin y) (by rw [supp_primeDiv]; exact e₂)
    exact s₁.symm.trans s₂

end KLOS

end
