module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.Avoid
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.LineFubiniDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.LineFubiniConverse
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.FibreDim
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.LineAvoid
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.PolyFn
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import Mathlib.RingTheory.KrullDimension.Polynomial

set_option maxSynthPendingDepth 3

/-!
# Fubini for "avoided by a general line" (Ji Cor 2.15, dimension counts)

Over an algebraically closed field `k`, a *constructible* subset `S` of a finite dimensional
`k`-space `T` (a Boolean combination of zero sets of polynomial functions, `IsZConstr`) has a
well-behaved dimension `closureDim S` (Krull dimension of the coordinate ring of its Zariski
closure).  We prove the abstract Fubini principle `avoided_of_fibres`:

if `T ≃ W × U`, `S ⊆ T` is a constructible cone, and the closure of the image of `S` in `W` has
codimension `≥ b` while every fibre `S_σ ⊆ U` has closure of codimension `≥ c`, with `b + c ≥ 2`,
then `S` is avoided by a general line of `T`.

Inputs: `closureDim_add_two_le_of_avoided` (converse of `LineAvoid.isGeneral_line_avoid`, proved in
`LineFubiniConverse`) and
* `closureDim_le_add_of_fibres` — the fibre dimension theorem for constructible sets.
-/

@[expose] public noncomputable section

open KLOS.Bertini KLOS.Bertini.Tuple MvPolynomial

namespace KLOS.Ji

section Fubini

variable {k : Type*} [Field k] [IsAlgClosed k]
  {T : Type*} [AddCommGroup T] [Module k T] [FiniteDimensional k T]

/-- **Fibre dimension theorem for constructible sets** (EGA IV 9.7.7 / Chevalley, `k = k̄`).
Let `e : W × U ≃ₗ T` and `S ⊆ T` constructible.  If the closure of the image
`π(S) = {σ | ∃ u, e (σ,u) ∈ S}` has codimension `≥ b` in `W` and every fibre
`S_σ = {u | e (σ,u) ∈ S}` has closure of codimension `≥ c` in `U`, then `cl S` has
codimension `≥ b + c` in `T`.

Proof sketch: for an irreducible component `C` of `cl S`, `S ∩ C` contains a dense open `C₀ ⊆ C`
(constructibility); put `D = cl π(C₀)` (irreducible, `dim D ≤ N_W - b`).  The dominant morphism
`C₀ → D` of varieties has generic fibre dimension `dim C - dim D`, so over a dense open of `D` (which
contains `k`-points, `k = k̄`) each fibre `(C₀)_σ ⊆ S_σ` has dimension `dim C - dim D`; thus
`dim C - dim D ≤ N_U - c`.  Size estimate: 1–2 days (Stacks fibre dimension machinery:
`Scheme.Hom.fiberDimension`, `upperSemicontinuous_fiberDimension`; or algebraically via
transcendence degree as in `LineAvoid.not_injective_of_ringKrullDim_lt`). -/
theorem closureDim_add_le_of_fibres {W U : Type*} [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] [AddCommGroup U] [Module k U] [FiniteDimensional k U]
    (e : (W × U) ≃ₗ[k] T) (S : Set T) (hS : IsZConstr (k := k) S) (b c : ℕ)
    (hbase : closureDim (k := k) {σ : W | ∃ u, e (σ, u) ∈ S} + b ≤ (Module.finrank k W : WithBot ℕ∞))
    (hfib : ∀ σ : W, closureDim (k := k) {u : U | e (σ, u) ∈ S} + c ≤
      (Module.finrank k U : WithBot ℕ∞)) :
    closureDim (k := k) S + ((b + c : ℕ) : WithBot ℕ∞) ≤ (Module.finrank k T : WithBot ℕ∞) :=
  closureDim_add_le_of_fibres_aux e S hS b c hbase hfib

/-- **Generic fibre dimension for constructible sets** (the "upper" direction of the fibre dimension
theorem, `k = k̄`).  Let `e : W × U ≃ₗ T` and `S ⊆ T` constructible.  For `w` in a nonempty Zariski open
subset of `W`, the fibre `S_w = {u | e (w,u) ∈ S}` satisfies `dim cl S_w + dim W ≤ dim cl S`.

Proof sketch: let `Q_1,…,Q_r` be the minimal primes over the vanishing ideal of `S`, so `cl S = ⋃ V(Q_i)`
and `S_w ⊆ ⋃ (V(Q_i))_w`.  For each `i` put `P_i = Q_i ∩ k[W]`.  If `P_i ≠ 0` pick `0 ≠ g_i ∈ P_i`: over
`D(g_i)` the fibre of `V(Q_i)` is empty.  If `P_i = 0`, apply `exists_generic_fibre`-style normalization
(Noether normalization of `k[T]/Q_i` over `k[W]_{g}`: it is finite over `k[W]_g[y₁..y_d]` with
`d = dim k[T]/Q_i - dim W`): over `D(g)` every fibre `(V(Q_i))_w` is integral over `k[y₁..y_d]`, so has
dimension `≤ d` (`Algebra.IsIntegral.ringKrullDim_eq`).  Take `F = ∏ g_i`; `closureDim` of a finite
union is the max. -/
theorem isGeneral_closureDim_fibre_add_le {W U : Type*} [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] [AddCommGroup U] [Module k U] [FiniteDimensional k U]
    (e : (W × U) ≃ₗ[k] T) (S : Set T) (hS : IsZConstr (k := k) S) :
    IsGeneral (k := k) (V := W) (fun w =>
      closureDim (k := k) {u : U | e (w, u) ∈ S} + (Module.finrank k W : WithBot ℕ∞) ≤
        closureDim (k := k) S) := by
  classical
  set I := MvPolynomial.vanishingIdeal k (coords (k := k) '' S) with hI
  by_cases hIt : I = ⊤
  · refine isGeneral_true _ fun w => ?_
    have hS0 : S = ∅ := by
      ext t
      simp only [Set.mem_empty_iff_false, iff_false]
      intro ht
      have h1 : (1 : MvPolynomial (Fin (Module.finrank k T)) k) ∈ I := hIt ▸ Submodule.mem_top
      have := (MvPolynomial.mem_vanishingIdeal_iff.1 h1) _ ⟨t, ht, rfl⟩
      simp at this
    have : {u : U | e (w, u) ∈ S} = ∅ := by simp [hS0]
    rw [this, closureDim_empty, WithBot.bot_add]
    exact bot_le
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing _ I
  have hgen : ∀ Q : hfin.toFinset, IsGeneral (k := k) (V := W) (fun w =>
      closureDim (k := k) {u : U | e (w, u) ∈ zlocus Q.1} +
        (Module.finrank k W : WithBot ℕ∞) ≤
        ringKrullDim (MvPolynomial (Fin (Module.finrank k T)) k ⧸ Q.1)) := by
    intro Q
    have hQ : Q.1 ∈ I.minimalPrimes := hfin.mem_toFinset.1 Q.2
    haveI : Q.1.IsPrime := hQ.1.1
    by_cases hP : Q.1.comap (projHom e) = ⊥
    · obtain ⟨F, hF, h⟩ := exists_fibre_upper_dominant e Q.1 hP
      exact ⟨F, hF, h⟩
    · obtain ⟨F, hF, h⟩ := exists_fibre_upper_nondominant e Q.1 hP
      refine ⟨F, hF, fun w hw => ?_⟩
      show closureDim (k := k) {u : U | e (w, u) ∈ zlocus Q.1} + _ ≤ _
      rw [h w hw, closureDim_empty, WithBot.bot_add]
      exact bot_le
  refine (IsGeneral.forall_finite hgen).mono fun w hw => ?_
  have hne : hfin.toFinset.Nonempty := by
    obtain ⟨Q, hQ⟩ := Ideal.nonempty_minimalPrimes hIt
    exact ⟨Q, hfin.mem_toFinset.2 hQ⟩
  let Jf : Ideal (MvPolynomial (Fin (Module.finrank k T)) k) →
      Ideal (MvPolynomial (Fin (Module.finrank k U)) k) := fun Q =>
    MvPolynomial.vanishingIdeal k (coords (k := k) '' {u : U | e (w, u) ∈ zlocus Q})
  obtain ⟨Q, hQs, hle⟩ := exists_ringKrullDim_quotient_le_of_inf_le hfin.toFinset hne Jf
    (MvPolynomial.vanishingIdeal k (coords (k := k) '' {u : U | e (w, u) ∈ S})) (by
      intro p hp
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      rintro _ ⟨u, hu, rfl⟩
      have hu' : e (w, u) ∈ S := hu
      obtain ⟨Q, hQ, hmem⟩ := exists_minimalPrime_mem_zlocus (k := k) hu'
      have hpQ : p ∈ Jf Q := (show hfin.toFinset.inf Jf ≤ Jf Q from
        Finset.inf_le (hfin.mem_toFinset.2 hQ)) hp
      exact (MvPolynomial.mem_vanishingIdeal_iff.1 hpQ) _ ⟨u, hmem, rfl⟩)
  have hQm : Q ∈ I.minimalPrimes := hfin.mem_toFinset.1 hQs
  have h1 := hw ⟨Q, hQs⟩
  have hIQ : I ≤ Q := hQm.1.2
  have h2 : ringKrullDim (MvPolynomial (Fin (Module.finrank k T)) k ⧸ Q) ≤ closureDim (k := k) S :=
    ringKrullDim_le_of_surjective (Ideal.Quotient.factor hIQ) (Ideal.Quotient.factor_surjective hIQ)
  refine le_trans (add_le_add hle le_rfl) (h1.trans h2)

/-- **Abstract Fubini lemma for `AvoidedByGeneralLine`.**  Let `k` be algebraically closed,
`e : W × U ≃ₗ T`, `S ⊆ T` a constructible cone.  Suppose the closure of the image of `S` in `W` has
codimension `≥ b`, and the closure of every fibre `S_σ ⊆ U` has codimension `≥ c`, where
`b + c ≥ 2`.  Then a general line of `T` misses `S`. -/
theorem avoided_of_fibres {W U : Type*} [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] [AddCommGroup U] [Module k U] [FiniteDimensional k U]
    (e : (W × U) ≃ₗ[k] T) (S : Set T) (hS : IsZConstr (k := k) S)
    (hcone : ∀ t ∈ S, ∀ c : k, c ≠ 0 → c • t ∈ S) (b c : ℕ) (hbc : 2 ≤ b + c)
    (hbase : closureDim (k := k) {σ : W | ∃ u, e (σ, u) ∈ S} + b ≤ (Module.finrank k W : WithBot ℕ∞))
    (hfib : ∀ σ : W, closureDim (k := k) {u : U | e (σ, u) ∈ S} + c ≤
      (Module.finrank k U : WithBot ℕ∞)) :
    AvoidedByGeneralLine (k := k) S := by
  have h := closureDim_add_le_of_fibres e S hS b c hbase hfib
  refine LineAvoid.isGeneral_line_avoid S hcone ?_
  refine le_trans ?_ h
  exact add_le_add le_rfl (by exact_mod_cast hbc)

end Fubini

end KLOS.Ji

end
