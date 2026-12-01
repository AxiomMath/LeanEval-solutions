module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.QCartierMain
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.OD.Sim
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.SepAmple.Main
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.OD.Bridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Basics.HasDivClass

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# 8.5.15 (⇐), second half: `ℚ`-Cartier + `AmpleCrit` ⇒ ample (helpers for `Recog.lean`)

Decomposition of `isAmpleDiv_of_ampleCrit_qcartier` into two precise nodes (book 8.5.15, Gap G11):

* `exists_effective_separating` (**divisor-theoretic half**): for closed points `p ≠ q` there is an
  effective divisor `E ∼ m·(N H)` (`m ≥ 1`) with `p ∉ Supp E`, `q ∈ Supp E`.  Proof: choose with
  `exists_detecting_avoiding` a divisor `Z` detecting linear similarity to `H` and avoiding `p, q`;
  `AmpleCrit` gives `H'` with `H' ∩ Z = H ∩ Z`, `p ∉ H'`, `q ∈ H'`; detection gives
  `m₁ D'' ∼ m₂ H` for `D'' = Div.ofSet` of the components of `H'`; `m₁, m₂` have the same sign
  (otherwise an effective non-zero principal divisor on a proper integral `X`), so after replacing
  by `-` and multiplying by `N` we get `E = m₁ N D''`.  EXTERNAL pieces: sign argument (properness of
  `X`: a rational function with effective divisor on a normal proper variety is a constant).
* `isAmpleDiv_of_effective_separating` (**scheme-theoretic half**): if `N H` is Cartier and for
  all closed `p ≠ q` some member of some `|m N H|` contains `q` but not `p`, then `H` is ample.
  Proof (book + Gap G11): `Bs_∞ := ⋂ Bs|m N H|` is closed without closed points hence empty, so
  `φ := φ_{m₀ N H}` is a morphism; the separation property makes `φ_{m m₀}` injective on closed
  points for some `m`; quasi-finite + projective ⇒ finite; `𝒪(m m₀ N H) = φ^* 𝒪(1)` is ample
  (`isAmple_pullback_of_isFinite`).  EXTERNAL: requires the `𝒪(D)`-sheaf layer (`Picard/OD`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Classical

universe u

namespace KLOS.Lsim

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X]

theorem exists_effective_separating (hX : NPVar X k f) (hn3 : 3 ≤ topologicalKrullDim X)
    (x : CodimOne X) (h : AmpleCrit X x) (N : ℕ) (hN : 0 < N) (p q : X)
    (hp : IsClosed ({p} : Set X)) (hq : IsClosed ({q} : Set X)) (hpq : p ≠ q) :
    ∃ (m : ℕ) (E : Div X), 0 < m ∧ 0 ≤ E ∧ E.IsFin ∧ LinEquiv X (E) ((m * N) • primeDiv x) ∧
      p ∉ Div.supp E ∧ q ∈ Div.supp E := by
  haveI := hX.isProper
  obtain ⟨Z, hZd, hZdet, hpZ, hqZ⟩ := exists_detecting_avoiding hX hn3 x p q hp hq hpq
  obtain ⟨H', ⟨S, hSfin, hS⟩, hHZ, hpH, hqH⟩ := h Z hZd p q hp hq hpq hpZ hqZ
  have hsupp : Div.supp (Div.ofSet S) = H' := by rw [supp_ofSet, hS]
  have hsim := hZdet (Div.ofSet S) (ofSet_nonneg S) (ofSet_isFin hSfin)
    (by rw [hsupp]; exact hHZ.symm)
  have hne : Div.ofSet S ≠ 0 := by
    intro h0
    have : q ∈ Div.supp (Div.ofSet S) := by rw [hsupp]; exact hqH
    rw [h0] at this
    simp [Div.supp] at this
  obtain ⟨a, b, ha, hb, hab⟩ := ODB.exists_pos_of_linSimilar hX.normal f (ofSet_nonneg S)
    (ODB.primeDiv_nonneg' x) hne hsim
  have hN' := ODB.linEquiv_nsmul N hab
  have hsupp' : Div.supp ((N * a) • Div.ofSet S) = Div.supp (Div.ofSet S) := by
    have hsp : Function.support ((N * a) • Div.ofSet S) = Function.support (Div.ofSet S) := by
      ext y
      simp only [Function.mem_support, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, ne_eq]
      have : (N * a : ℤ) ≠ 0 := by positivity
      simp [this]
    simp only [Div.supp, hsp]
  refine ⟨b, (N * a) • Div.ofSet S, hb, ?_, ?_, ?_, ?_, ?_⟩
  · intro y; simpa using Int.mul_nonneg (by positivity) (ofSet_nonneg S y)
  · refine (ofSet_isFin hSfin).subset fun y hy => ?_
    simp only [Function.mem_support] at hy ⊢
    intro h0; apply hy; simp [h0]
  · rw [mul_smul, mul_comm b N, mul_smul]; exact hN'
  · rw [hsupp'] ; rw [hsupp]; exact hpH
  · rw [hsupp']; rw [hsupp]; exact hqH

/-- **Ampleness from separation by sections** (EXTERNAL; book 8.5.15 last paragraph, Gap G11):
on a proper variety, an invertible sheaf `L` such that for all closed points `p ≠ q` some power
`L^m` has a global section vanishing at `q` but not at `p` is ample.  Proof: the stable base locus
`⋂ Bs|L^m|` is closed without closed points, hence empty; `φ_{m m₀}` is then a morphism to a
projective space, injective on closed points (Noetherianity), quasi-finite and projective, hence
finite, and `L^{m m₀} = φ^* 𝒪(1)` is ample (`isAmple_pullback_of_isFinite`). -/
theorem isAmple_of_separating_sections (hX : NPVar X k f) (hn3 : 3 ≤ topologicalKrullDim X)
    (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hsep : ∀ p q : X, IsClosed ({p} : Set X) → IsClosed ({q} : Set X) → p ≠ q →
      ∃ (m : ℕ) (t : Γ(tpow X L m, ⊤)), 0 < m ∧ p ∉ zeroSetOf (tpow X L m) t ∧
        q ∈ zeroSetOf (tpow X L m) t) :
    Scheme.Modules.IsAmple X L := by
  haveI := hX.isProper
  haveI : Stacks.Ample.IsInvertibleModule X L :=
    inferInstanceAs (SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L)
  refine (Stacks.AmpleBridge.isAmple_iff_isAmple X L).1 ?_
  refine isAmple_of_separation f L (fun p hp => ?_) (fun a b ha hb hab => ?_)
  · obtain ⟨q, hqc, hqp⟩ := exists_closed_ne hX hn3 p hp
    exact ⟨q, hqc, hqp⟩
  · obtain ⟨m, t, hm, hat, hbt⟩ := hsep a b ha hb hab
    refine ⟨m, (Gen.tpowIso L m).hom.app ⊤ t, hm, ?_, ?_⟩
    all_goals rw [Stacks.Ample.nonvanishingLocus_congr (Gen.tpowIso L m) t]
    · exact not_not.1 hat
    · exact hbt

theorem isAmpleDiv_of_effective_separating (hX : NPVar X k f) (hn3 : 3 ≤ topologicalKrullDim X)
    (x : CodimOne X) (N : ℕ)
    (hN : 0 < N) (hcart : ∀ z : X, IsCartierAt (N • primeDiv x) z)
    (hsep : ∀ p q : X, IsClosed ({p} : Set X) → IsClosed ({q} : Set X) → p ≠ q →
      ∃ (m : ℕ) (E : Div X), 0 < m ∧ 0 ≤ E ∧ E.IsFin ∧ LinEquiv X E ((m * N) • primeDiv x) ∧
        p ∉ Div.supp E ∧ q ∈ Div.supp E) :
    IsAmpleDiv (primeDiv x) := by
  haveI := hX.isProper
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  obtain ⟨L, hLinv, hLc⟩ := exists_invertible_multPrime x N (fun z => by
    obtain ⟨g, hg0, hg⟩ := hcart z
    exact ⟨g, hg0, fun y hy => by rw [hg y hy]; simp⟩)
  have hL : Scheme.Modules.IsAmple X L := by
    refine isAmple_of_separating_sections hX hn3 L fun p q hp hq hpq => ?_
    obtain ⟨m, E, hm, hE0, hEfin, hEl, hpE, hqE⟩ := hsep p q hp hq hpq
    have hcls := hLc.tpow m
    obtain ⟨t, ht0, ht⟩ := ODB.exists_section_of_effective_linEquiv hcls hE0
      (by rw [smul_smul]; exact hEl)
    refine ⟨m, t, hm, ?_, ?_⟩
    all_goals rw [ODB.zeroSetOf_eq_supp ht0 ht]
    · exact hpE
    · exact hqE
  exact ODB.isAmpleDiv_of_hasDivClass_isAmple hL hN hLc

theorem isAmpleDiv_of_ampleCrit_qcartier_aux (hX : NPVar X k f) (hn3 : 3 ≤ topologicalKrullDim X)
    (x : CodimOne X) (hq : IsQCartier (primeDiv x)) (h : AmpleCrit X x) :
    IsAmpleDiv (primeDiv x) := by
  obtain ⟨N, hN, hcart⟩ := hq
  exact isAmpleDiv_of_effective_separating hX hn3 x N hN hcart fun p q hp hq' hpq =>
    exists_effective_separating hX hn3 x h N hN p q hp hq' hpq

end KLOS.Lsim

end
