module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.IsPair.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.IsPair.Bertini
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.IsPair.NonComposite
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.IsPair.ZariskiLI
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.GammaGlue
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.SectionRingCharts
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.ZariskiTuple

set_option maxSynthPendingDepth 3

/-!
# `open_isPair` from its inputs

For `m ≫ 0` and `(s, t)` in the nonempty Zariski-open set
`{independent pairs} ∩ (O × V) ∩ (V × O)`, where `O ⊂ V` is the open set of sections cutting a
geometrically integral prime divisor (`exists_open_geomIntegral`), `s, t` is a pair:

* independence: the first open set (`ZariskiLI`, needs `dim V ≥ 2`: `exists_two_independent`);
* no common component: the divisors `div s + mA = [Y_s]`, `div t + mA = [Y_t]` would coincide, so
  `s/t` is constant, contradicting independence;
* `k(t/s)` algebraically closed in `K(X)`: `relClosed_of_geomIntegral_member`
  (`div t + mA = [Y_t]` with `Y_t` geometrically integral).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.NicePencil.IsPairProof

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X]

/-- Two nonzero functions with the same `div + E` are proportional (constant field `k`). -/
theorem exists_smul_of_divisor_eq [Algebra k X.functionField] [IsNormal X]
    (hκ : IsConstantField X k) {E : Div X} {s t : X.functionField} (hs : s ≠ 0) (ht : t ≠ 0)
    (h : divisorOf s + E = divisorOf t + E) :
    ∃ c : k, algebraMap k X.functionField c * t = s := by
  have h1 : divisorOf s = divisorOf t := add_right_cancel h
  have h2 : divisorOf (s * t⁻¹) = 0 := by
    rw [divisorOf_mul hs (inv_ne_zero ht), divisorOf_inv ht, h1]; simp
  have h3 : (Div.IsEffective (divisorOf (s * t⁻¹)) ∨ s * t⁻¹ = 0) := by
    left; rw [h2]; intro y; exact le_refl _
  obtain ⟨c, hc⟩ := (hκ (s * t⁻¹)).1 h3
  exact ⟨c, by rw [hc]; field_simp⟩

theorem eq_of_pos_ofSet {Y y : CodimOne X} {D : Div X} (h : D = Div.ofSet {Y}) (hy : 0 < D y) :
    y = Y := by
  rw [h] at hy
  by_contra hne
  simp [Div.ofSet, hne] at hy

theorem open_isPair' [IsProper f] (hX : NPVar X k f) (d : ℕ) (hd1 : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (A : Div X) (hA : IsBasisAmple X A) (x₀ : X)
    (hcl : IsClosed ({x₀} : Set X)) (hreg : IsRegularLocalRing (X.presheaf.stalk x₀)) :
    letI := functionFieldAlgebra f
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ V : Submodule k X.functionField,
      IsVan k (m • A) x₀ V → ∃ U : Set (V × V), IsZariskiOpen (k := k) U ∧ U.Nonempty ∧
        ∀ p ∈ U, HP647.IsPair k (m • A) (p.1 : X.functionField) (p.2 : X.functionField) := by
  letI := functionFieldAlgebra f
  haveI := hX.isIntegral
  haveI := hX.isLocallyNoetherian
  haveI := hX.charZero
  haveI : Infinite k := CharZero.infinite k
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  have hκ : IsConstantField X k := Pdeg.isConstantField_of_npVar' hX
  obtain ⟨a, ha1, ha⟩ := exists_two_independent hX d hd1 hdX A hA x₀ hcl hreg
  obtain ⟨b, hb1, hb⟩ := exists_open_geomIntegral hX d hd1 hdX A hA x₀ hcl hreg
  refine ⟨max a b, le_trans ha1 (le_max_left _ _), fun m hm V hV => ?_⟩
  have hma : a ≤ m := le_trans (le_max_left _ _) hm
  have hmb : b ≤ m := le_trans (le_max_right _ _) hm
  have hm1 : 1 ≤ m := le_trans ha1 hma
  have hAm : IsBasisAmple X (m • A) := hA.smul hm1
  haveI : FiniteDimensional k (L k (m • A)) := finiteDimensional_L hX.normal f hX.proj k hκ hAm
  haveI : FiniteDimensional k V :=
    Submodule.finiteDimensional_of_le (fun g hg => ((hV g).1 hg).1)
  obtain ⟨s₀, hs₀, t₀, ht₀, hli₀⟩ := ha m hma V hV
  obtain ⟨O, hO, hOne, hOp⟩ := hb m hmb V hV
  obtain ⟨W, hW, hWne, hWli⟩ := exists_open_linearIndependent_pair (k := k) (V := V)
    ⟨⟨s₀, hs₀⟩, ⟨t₀, ht₀⟩, by
      refine LinearIndependent.of_comp V.subtype ?_
      convert hli₀ using 1
      funext i; fin_cases i <;> rfl⟩
  have hO1 : IsZariskiOpen (k := k) ((LinearMap.fst k V V) ⁻¹' O) :=
    IsZariskiOpen.preimage_linear _ hO
  have hO2 : IsZariskiOpen (k := k) ((LinearMap.snd k V V) ⁻¹' O) :=
    IsZariskiOpen.preimage_linear _ hO
  have hO1ne : ((LinearMap.fst k V V) ⁻¹' O).Nonempty := by
    obtain ⟨g, hg⟩ := hOne; exact ⟨(g, 0), hg⟩
  have hO2ne : ((LinearMap.snd k V V) ⁻¹' O).Nonempty := by
    obtain ⟨g, hg⟩ := hOne; exact ⟨(0, g), hg⟩
  have h12 := IsZariskiOpen.nonempty_inter hO1 hO2 hO1ne hO2ne
  refine ⟨W ∩ (((LinearMap.fst k V V) ⁻¹' O) ∩ ((LinearMap.snd k V V) ⁻¹' O)),
    hW.inter (hO1.inter hO2), IsZariskiOpen.nonempty_inter hW (hO1.inter hO2) hWne h12, ?_⟩
  rintro p ⟨hpW, hp1, hp2⟩
  obtain ⟨hs0, Ys, hYs, hdivs⟩ := hOp p.1 hp1
  obtain ⟨ht0, Yt, hYt, hdivt⟩ := hOp p.2 hp2
  have hli : LinearIndependent k ![(p.1 : X.functionField), (p.2 : X.functionField)] := by
    have := (hWli p hpW).map' V.subtype (Submodule.ker_subtype V)
    have e : (![(p.1 : X.functionField), (p.2 : X.functionField)]) =
        V.subtype ∘ ![p.1, p.2] := by
      funext i; fin_cases i <;> rfl
    rw [e]; exact this
  have hmob : ∀ y : CodimOne X, ¬ (0 < divisorOf (p.1 : X.functionField) y + (m • A) y ∧
      0 < divisorOf (p.2 : X.functionField) y + (m • A) y) := by
    rintro y ⟨h1, h2⟩
    have e1 := eq_of_pos_ofSet hdivs h1
    have e2 := eq_of_pos_ofSet hdivt h2
    have : divisorOf (p.1 : X.functionField) + m • A = divisorOf (p.2 : X.functionField) + m • A := by
      rw [hdivs, hdivt, ← e1, ← e2]
    obtain ⟨c, hc⟩ := exists_smul_of_divisor_eq hκ hs0 ht0 this
    have := LinearIndependent.pair_iff.1 hli 1 (-c) (by
      simp only [Algebra.smul_def, map_neg, map_one, one_mul]
      rw [← hc]; ring)
    simp at this
  exact ⟨((hV _).1 p.1.2).1, ((hV _).1 p.2.2).1, hli, hmob,
    relClosed_of_geomIntegral_member hX hli ((hV _).1 p.1.2).1 hmob Yt hYt hdivt⟩

end KLOS.NicePencil.IsPairProof

end
