module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.Pair
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.TrueMembers.Genmin
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Defs

set_option maxSynthPendingDepth 3

/-!
# Members of the pencil spanned by `s, t ∈ L(E)` (for `exists_nice_pencil`)

If all members `div(t - c s) + E` (`c ∈ k` outside a finite set) are geometrically integral prime
divisors, then all but finitely many members of `algTPencil k(t/s)` having a `k`-rational component
are true members, reduced to a single geometrically integral prime divisor.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.NicePencil

open KLOS.HP647 KLOS.Plin KLOS.TrueMembers

variable {X : Scheme.{u}} {k : Type u} [Field k] [IsIntegral X] [IsLocallyNoetherian X]
  [Algebra k X.functionField] {E : Div X} {s t : X.functionField}

theorem adjoin_sub_alg_eq (g : X.functionField) (a : k) :
    IntermediateField.adjoin k {g - algebraMap k X.functionField a} =
      IntermediateField.adjoin k {g} := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact sub_mem (IntermediateField.mem_adjoin_simple_self k g)
      (IntermediateField.algebraMap_mem _ a)
  · rw [IntermediateField.adjoin_simple_le_iff]
    have := add_mem (IntermediateField.mem_adjoin_simple_self k (g - algebraMap k X.functionField a))
      (IntermediateField.algebraMap_mem (IntermediateField.adjoin k
        {g - algebraMap k X.functionField a}) a)
    simpa using this

theorem trans_ne_zero {g : X.functionField} (h : Transcendental k g) : g ≠ 0 := by
  intro h0; apply h; rw [h0]; exact isAlgebraic_zero

theorem transcendental_sub_alg {g : X.functionField} (hg : Transcendental k g) (a : k) :
    Transcendental k (g - algebraMap k X.functionField a) := by
  intro h
  apply hg
  have := h.add (isAlgebraic_algebraMap (R := k) a)
  simpa using this

/-- `g - c = (t - c s) / s`. -/
theorem div_sub_alg (hs : s ≠ 0) (c : k) :
    t / s - algebraMap k X.functionField c = (t - algebraMap k X.functionField c * s) * s⁻¹ := by
  field_simp

variable [IsNormal X]

/-- The order of `t/s - c` in terms of the divisors of `t - c s` and `s`. -/
theorem ord_div_sub_alg (hs : s ≠ 0) (c : k) (hu : t - algebraMap k X.functionField c * s ≠ 0)
    (y : X) :
    X.ord (t / s - algebraMap k X.functionField c) y =
      X.ord (t - algebraMap k X.functionField c * s) y - X.ord s y := by
  rw [div_sub_alg hs c, Scheme.ord_mul hu (inv_ne_zero hs), ord_inv hs]
  ring

theorem pair_effective (hκ : IsConstantField X k) (hst : IsPair k E s t) (y : CodimOne X) :
    0 ≤ X.ord s y.1 + E y := by
  have := (mem_L k hκ).1 hst.mem_s
  rcases this with h | h
  · exact absurd h (pair_ne_zero_left hst)
  · exact h y

theorem place_facts (hc : ConstOrd X k) (hκ : IsConstantField X k) (hst : IsPair k E s t)
    (Y : CodimOne X) (c : k)
    (hY : divisorOf (t - algebraMap k X.functionField c * s) + E = Div.ofSet {Y}) :
    (∀ y : CodimOne X, 0 < X.ord (t / s - algebraMap k X.functionField c) y.1 → y = Y) ∧
      X.ord (t / s - algebraMap k X.functionField c) Y.1 = 1 := by
  have hs := pair_ne_zero_left hst
  have hu := pair_sub_ne_zero hst c
  have hY' : ∀ y : CodimOne X, X.ord (t - algebraMap k X.functionField c * s) y.1 + E y =
      Div.ofSet {Y} y := fun y => congrFun hY y
  have hY1 : Div.ofSet ({Y} : Set (CodimOne X)) Y = 1 := by simp [Div.ofSet]
  refine ⟨fun y hy => ?_, ?_⟩
  · rw [ord_div_sub_alg hs c hu] at hy
    have h1 := pair_effective hκ hst y
    have h2 := hY' y
    by_contra hne
    have : Div.ofSet ({Y} : Set (CodimOne X)) y = 0 := by simp [Div.ofSet, hne]
    omega
  · rw [ord_div_sub_alg hs c hu]
    have h1 := pair_effective hκ hst Y
    have h2 := hY' Y
    have hts : X.ord s Y.1 + E Y ≤ 0 := by
      by_contra hpos
      push Not at hpos
      apply hst.mobile Y
      refine ⟨hpos, ?_⟩
      have hts' : X.ord t Y.1 ≥ min (X.ord (t - algebraMap k X.functionField c * s) Y.1)
          (X.ord (algebraMap k X.functionField c * s) Y.1) := by
        have := Scheme.ord_add_ge (x := Y.1) (f := t - algebraMap k X.functionField c * s)
          (g := algebraMap k X.functionField c * s) (by simpa using pair_ne_zero_right hst)
        simpa using this
      by_cases hc0 : c = 0
      · subst hc0
        simp only [map_zero, zero_mul, sub_zero] at hu h2
        show 0 < X.ord t Y.1 + E Y
        omega
      · have hcs : X.ord (algebraMap k X.functionField c * s) Y.1 = X.ord s Y.1 := by
          have hne : algebraMap k X.functionField c ≠ 0 :=
            (map_ne_zero_iff _ (algebraMap k X.functionField).injective).2 hc0
          rw [Scheme.ord_mul hne hs, hc c hc0 Y.1]; simp
        show 0 < X.ord t Y.1 + E Y
        omega
    omega

end KLOS.NicePencil

end
