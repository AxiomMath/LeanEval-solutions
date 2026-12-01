module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Section16
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Geom
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Setup
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Family.Main
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Step.Main

set_option maxSynthPendingDepth 3

/-!
# External inputs for the tuple form of Bertini's theorem

`bertini_tuple_irreducible` (`Bertini/Tuple.lean`) is assembled in `Tuple/Induction.lean` from the
following two statements, which are *not* proved here (precise true statements); the other inputs
(`dim_inter_zeroLocus_ge`, `mem_zeroLocus_of_mem_VS`, `isGeometricallyIrreducible_of_npvar`,
`exists_codimOne_closure_eq`) are proved in `Tuple/Proved/*` and `Tuple/CodimOne.lean`.

* `bertini_step_uniform` — **uniform** one-step Bertini (book 10.1.16(1) / Jouanolou 6.3(4)) in
  its *geometric* form: `m₀` depends only on `(X, L, P)`, not on the subvariety `D`.
* `isGeneral_tuple_of_dense` — spreading out for tuples: a Zariski dense set of tuples with
  geometrically irreducible intersection of dimension `≤ d` contains a dense open (constructibility
  of the geometrically irreducible fibres + upper semicontinuity of fibre dimension for the proper
  family `⋂ᵢ Z(sᵢ) → 𝔸^{N c}`); the tuple version of `isGeneral_irreducible_of_dense`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample
  Stacks.SectionsVanishingOnSubscheme KLOS.Bertini

universe u

namespace KLOS.Bertini.Tuple

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  (L : X.Modules) [IsInvertibleModule X L]

/-- `V_m(P)`: sections of `L^m` vanishing on the (reduced) closed set `closure P`. -/
abbrev VS (P : Set X) (m : ℤ) : Submodule k (Stacks.Bertini.globalSections k f (tensorPowModule X L m)) :=
  vanishingSections k f (Scheme.IdealSheafData.vanishingIdeal ⟨closure P, isClosed_closure⟩) L m

/-- **Uniform one-step Bertini, geometric form** (book 10.1.16(1), Jouanolou 6.3(4)).  `X` proper
over `k`, `L` ample, `P` a finite set of closed points.  There is `m₀` (depending only on
`X, L, P`) such that for every `m ≥ m₀` and every geometrically irreducible closed subscheme
`D ⊆ X` with `dim D ≥ 2` containing `P`, for a general `s ∈ V_m(P)` the section `s` does not vanish
identically on `D` and `D ∩ Z(s)` is geometrically irreducible.

EXTERNAL (Bertini cluster).  Proof: take `m₀` so that `V_m(P)` is base point free off `P` and
defines an immersion of `X ∖ P` for `m ≥ m₀` (`exists_bound_generatesOffSupport_and_isImmersion`,
Stacks 0FD5); then for any such `D` the system `V_m(P)|_D` is mobile with `ImageDimGE 2` (the map is
an immersion on `D ∖ P` of dimension `≥ 2`).  Over `k̄` apply `bertini_irreducible_algClosed` to the
components of `D_{k̄}` (here `D_{k̄}` is irreducible), so `D_{k̄} ∩ Z(s)∖P` is irreducible for
general `s`; the points of `P` lie on components of dimension `≥ 1` of `D ∩ Z(s)`, hence in the
closure of `D ∩ Z(s) ∖ P`.  (The existing `bertini_irreducible` is the descent-to-`k` version of the
irreducibility part; the polynomial `F` over `k̄` is made `k`-rational by
`exists_mvPolynomial_descent`.) -/
theorem bertini_step_uniform [CharZero k] [IsProper f] (hL : Scheme.Modules.IsAmple X L)
    (P : Set X) (hPf : P.Finite) (hPc : ∀ x ∈ P, IsClosed {x}) :
    ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → ∀ [FiniteDimensional k (VS f L P m)]
      (D : X.IdealSheafData), GI f D → (2 : WithBot ℕ∞) ≤ topologicalKrullDim (D.support : Set X) →
        P ⊆ D.support →
        IsGeneral (k := k) (V := VS f L P m)
          (fun s => GI f (D ⊔ zeroSchemeOfSection X (tensorPowModule X L m) (sec s)) ∧
            ¬ (D.support : Set X) ⊆ zeroLocus (tensorPowModule X L m) (sec s)) := by
  have hL' : Stacks.Ample.IsAmple X L := (Stacks.AmpleBridge.isAmple_iff_isAmple X L).2 hL
  obtain ⟨n₀, hn⟩ := Step.exists_goodDeg f L hL' P
  exact ⟨n₀, fun m hm _ D hD hdim hP => Step.isGeneral_step f L hL' P hPf hPc m (hn m hm) D hD hdim hP⟩

/-- **Spreading out for tuples** (tuple version of `isGeneral_irreducible_of_dense`).  Let `V ⊆
Γ(X, L)` be a finite-dimensional linear system on a proper `k`-scheme and `c, d ∈ ℕ`.  If the
set of tuples `(s₁,…,s_c) ∈ V^c` for which `⋂ Z(sᵢ)` is geometrically irreducible of dimension
`≤ d` is Zariski dense (meets the nonvanishing locus of every nonzero polynomial function), then it
contains a nonempty Zariski open set (is `IsGeneral`).

EXTERNAL.  Proof: the universal family `𝒵 = {(s,x) : sᵢ(x) = 0 ∀ i} ⊆ 𝔸^{N c} × X → 𝔸^{N c}`
(an iterated fibre product of `univMember f V → X`, or the zero scheme of the universal tuple) is of
finite presentation and proper; the geometrically irreducible fibres form a locally constructible
set (`isLocallyConstructible_geometricallyIrreducible_fiber`), the fibres of dimension `≤ d` an open
set (upper semicontinuity of fibre dimension, EGA IV 13.1.5); a constructible dense subset of an
irreducible Noetherian space contains a nonempty open, which contains the nonvanishing locus of a
nonzero polynomial (`exists_poly_param_mem`).  Fibres over `k`-points are `⋂ Z(sᵢ)`
(`ParamDict`, as in `isGeneral_irreducible_of_dense`). -/
theorem isGeneral_tuple_of_dense [Infinite k] [IsProper f] (V : LinSys f L) [FiniteDimensional k V]
    (c d : ℕ)
    (hdense : ∀ φ : (Fin c → V) → k, IsPolyFn φ → (∃ s, φ s ≠ 0) →
      ∃ s : Fin c → V, φ s ≠ 0 ∧ GI f (tupleIdeal L (fun i => sec (s i))) ∧
        topologicalKrullDim (⋂ i, zeroLocus L (sec (s i)) : Set X) ≤ (d : WithBot ℕ∞)) :
    IsGeneral (k := k) (V := Fin c → V) (fun s =>
      GI f (tupleIdeal L (fun i => sec (s i))) ∧
        topologicalKrullDim (⋂ i, zeroLocus L (sec (s i)) : Set X) ≤ (d : WithBot ℕ∞)) :=
  Family.isGeneral_tuple_of_dense' f L V c d hdense

end KLOS.Bertini.Tuple

end
