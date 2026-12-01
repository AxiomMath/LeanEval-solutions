module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.Graph
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Fubini
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.BDaFamily
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.GFD3Y

set_option maxSynthPendingDepth 3

/-!
# Openness of the good locus (`GFD.general_of_exists_good`): assembly

The family `π : Y ⟶ S → T = 𝔸(V^{m+1})` (`GFamily`) records the geometric input (the proper family
`{(τ, x, b) : τ(x) ∝ b}` over `(tuple space) × ℙᵐ`); from it, openness of the good locus and
the polynomial `F` follow by upper semicontinuity of fibre dimension and properness of `S → T`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Stacks.Ample KLOS.Bertini KLOS.Ji CategoryTheory.Limits
  KLOS.Lsim.Avoid KLOS.Bertini.Tuple.Family

universe u

namespace KLOS.Ji.GFD3

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  {L : X.Modules} [IsInvertibleModule X L] {m : ℕ}

/-- **The proper family of graph fibres.**  `π : Y ⟶ S` is proper, `q : S ⟶ 𝔸(V^{m+1})` is
universally closed (`S = 𝔸(V^{m+1}) × ℙᵐ`), `pt τ b` is the point of `S` over the `k`-point of `τ`
and the scheme point `b` of `ℙᵐ`; the fibre of `π` over it contains `gfib τ b` and is no bigger
than `gfib τ b ∪ B(τ)_{κ(b)}`. -/
structure GFamily (f : X ⟶ Spec (.of k)) (L : X.Modules) [IsInvertibleModule X L]
    (V : KLOS.Bertini.LinSys f L) [FiniteDimensional k V] (m : ℕ) : Prop where
  exists_family : ∃ (S Y : Scheme.{u}) (π : Y ⟶ S)
    (q : S ⟶ ParamSpace f (Lc L (m + 1)) (Vc f L V (m + 1)))
    (pt : (Fin (m + 1) → V) → projectiveSpaceOver m (Spec (.of k)) → S),
    UniversallyClosed π ∧ LocallyOfFiniteType π ∧ UniversallyClosed q ∧
    (∀ τ b p, q (pt τ b) = tuplePoint f (Lc L (m + 1)) (Vc f L V (m + 1)) τ p) ∧
    (∀ τ s p, q s = tuplePoint f (Lc L (m + 1)) (Vc f L V (m + 1)) τ p → ∃ b, pt τ b = s) ∧
    (∀ τ b, topologicalKrullDim (gfib (f := f) (fun i => sec (τ i)) b) ≤ π.fiberDimension (pt τ b)) ∧
    (∀ τ b, (baseLocus (fun i => sec (τ i))).Finite →
      topologicalKrullDim (gfib (f := f) (fun i => sec (τ i)) b) ≤ ((1 : ℕ) : WithBot ℕ∞) →
      π.fiberDimension (pt τ b) ≤ ((1 : ℕ) : WithBot ℕ∞))

/-- **Construction of the graph family (sub-lemma, geometric heart).**  `Y` is the closed subscheme
of `X ×ₖ BaseS` cut out by the `2×2` minors `τᵢ(x) bⱼ − τⱼ(x) bᵢ` (`τ` the universal tuple of
sections on `𝔸(V^{m+1}) ×ₖ X`, `b` homogeneous coordinates on `ℙᵐ`), and `π : Y ⟶ BaseS` the
projection.  It is universally closed (closed in `X ×ₖ BaseS` with `X` proper) and of finite type.
The fibre of `π` over `baseJ τ b = (τ, b)` is the closed subscheme `{x ∈ X_{κ(b)} : τ(x) ∝ b}` of
`X_{κ(b)}`; over `U = X ∖ B(τ)` it is the fibre of the graph map `φ_τ` over `b` (homeomorphic to
`gfib τ b`, as `Spec κ(b) → ℙᵐ` is a monomorphism), which gives the first inequality; over `B(τ)`
the minors vanish identically, so the part of the fibre over the finite set `B(τ)` is
`Spec(κ(x) ⊗ₖ κ(b))` for the finitely many closed points `x ∈ B(τ)` (finite, dimension `0`), and
the fibre is `(open part ≃ gfib) ∪ (finite closed set)`, which gives the second one (Stacks 0055 /
dimension of a union of a locally closed piece with a finite set: every irreducible component of
the fibre either meets the open part, then has the same dimension as the intersection, or is a point).
Size estimate: 1–2 days (definition of the minors ideal sheaf on `X ×ₖ 𝔸 ×ₖ ℙᵐ`, fibre iso). -/
theorem exists_graphY_aux [IsProper f] [Infinite k] (V : KLOS.Bertini.LinSys f L) [FiniteDimensional k V] (m : ℕ) :
    ∃ (Y : Scheme.{u}) (π : Y ⟶ BaseS f L m V), UniversallyClosed π ∧ LocallyOfFiniteType π ∧
    (∀ τ b, topologicalKrullDim (gfib (f := f) (fun i => sec (τ i)) b) ≤
      π.fiberDimension (baseJ f L m V τ b)) ∧
    (∀ τ b, (baseLocus (fun i => sec (τ i))).Finite →
      π.fiberDimension (baseJ f L m V τ b) ≤
        max (topologicalKrullDim (gfib (f := f) (fun i => sec (τ i)) b)) ((0 : ℕ) : WithBot ℕ∞)) :=
  ⟨graphY f L m V, graphπ f L m V, universallyClosed_graphπ f L m V, locallyOfFiniteType_graphπ f L m V,
    gfib_dim_le_fiberDimension f L m V, fun τ b hB => fiberDimension_le_max f L m V τ hB b⟩

/-- **The proper family of graph fibres.**  See `exists_graphY_aux` for the construction. -/
theorem exists_graphY [IsProper f] [Infinite k] (V : KLOS.Bertini.LinSys f L) [FiniteDimensional k V] (m : ℕ) :
    ∃ (Y : Scheme.{u}) (π : Y ⟶ BaseS f L m V), UniversallyClosed π ∧ LocallyOfFiniteType π ∧
    (∀ τ b, topologicalKrullDim (gfib (f := f) (fun i => sec (τ i)) b) ≤
      π.fiberDimension (baseJ f L m V τ b)) ∧
    (∀ τ b, (baseLocus (fun i => sec (τ i))).Finite →
      topologicalKrullDim (gfib (f := f) (fun i => sec (τ i)) b) ≤ ((1 : ℕ) : WithBot ℕ∞) →
      π.fiberDimension (baseJ f L m V τ b) ≤ ((1 : ℕ) : WithBot ℕ∞)) := by
  obtain ⟨Y, π, h1, h2, h3, h4⟩ := exists_graphY_aux (f := f) (L := L) V m
  refine ⟨Y, π, h1, h2, h3, fun τ b hfin hd => (h4 τ b hfin).trans (max_le hd ?_)⟩
  exact_mod_cast Nat.zero_le 1

theorem gfamily [IsProper f] [Infinite k] (V : KLOS.Bertini.LinSys f L) [FiniteDimensional k V] (m : ℕ) :
    GFamily f L V m := by
  obtain ⟨Y, π, h1, h2, h3, h4⟩ := exists_graphY (f := f) (L := L) V m
  refine ⟨⟨BaseS f L m V, Y, π, baseQ f L m V, fun τ b => baseJ f L m V τ b, h1, h2, inferInstance, ?_, ?_, h3, h4⟩⟩
  · intro τ b p
    have := congrArg (fun φ => φ b) (baseJ_fst f L m V τ)
    simp only [Scheme.Hom.comp_apply] at this
    rw [this, Subsingleton.elim ((PS (k := k) m ↘ Spec (.of k)) b) p]
  · intro τ s p hs
    exact baseJ_surj f L m V τ s p hs

theorem general_of_family [Infinite k] [IsProper f] {V : KLOS.Bertini.LinSys f L} [FiniteDimensional k V]
    (hF : GFamily f L V m)
    (h0 : ∃ τ : Fin (m + 1) → V, (baseLocus (fun i => sec (τ i))).Finite ∧
      ∀ b, topologicalKrullDim (gfib (f := f) (fun i => sec (τ i)) b) ≤ 1) :
    IsGeneral (k := k) (V := Fin (m + 1) → V)
      (fun τ => ∀ b, topologicalKrullDim (gfib (f := f) (fun i => sec (τ i)) b) ≤ 1) := by
  classical
  obtain ⟨S, Y, π, q, pt, hπ, hπ', hq, hqpt, hsurj, hD1, hD2⟩ := hF.exists_family
  obtain ⟨τ₀, hfin, hgood⟩ := h0
  haveI := hπ
  haveI := hπ'
  haveI := hq
  have hopen : IsOpen {s : S | π.fiberDimension s < ((2 : ℕ) : WithBot ℕ∞)} :=
    upperSemicontinuous_iff_isOpen_preimage.1 (upperSemicontinuous_fiberDimension π) _
  have hclosed : IsClosed (q '' {s : S | π.fiberDimension s < ((2 : ℕ) : WithBot ℕ∞)}ᶜ) :=
    (q.isClosedMap) _ hopen.isClosed_compl
  obtain ⟨p⟩ : Nonempty (Spec (.of k)) := ⟨⟨⊥, inferInstance⟩⟩
  have hne : (q '' {s : S | π.fiberDimension s < ((2 : ℕ) : WithBot ℕ∞)}ᶜ)ᶜ.Nonempty := by
    refine ⟨tuplePoint f (Lc L (m + 1)) (Vc f L V (m + 1)) τ₀ p, fun ⟨s, hs, hsq⟩ => hs ?_⟩
    obtain ⟨b, rfl⟩ := hsurj τ₀ s p hsq
    exact lt_of_le_of_lt (hD2 τ₀ b hfin (hgood b)) (by exact_mod_cast Nat.one_lt_two)
  obtain ⟨P, hP0, hP⟩ := exists_poly_of_isOpen ⟨_, hclosed.isOpen_compl⟩ hne
  obtain ⟨G, hG0, hG⟩ := exists_poly_of_basis (Module.finBasis k (Fin (m + 1) → V))
    (tupleBasis f L V (m + 1)) P hP0
  refine ⟨G, hG0, fun τ hτ b => ?_⟩
  have h1 : MvPolynomial.eval (tupleCoords f (Lc L (m + 1)) (Vc f L V (m + 1)) τ) P ≠ 0 := by
    have := hG τ
    rw [tupleBasis_repr_fun] at this
    rw [← this]
    exact hτ
  have h2 := hP _ h1 p
  have h3 : pt τ b ∉ {s : S | π.fiberDimension s < ((2 : ℕ) : WithBot ℕ∞)}ᶜ := by
    intro hb
    exact h2 ⟨_, hb, (hqpt τ b p)⟩
  have h4 : π.fiberDimension (pt τ b) < ((2 : ℕ) : WithBot ℕ∞) := by simpa using h3
  exact (hD1 τ b).trans ((KLOS.Ji.BDa.Fam.le_iff_lt_add_one' (d := 1)).2 h4)

end KLOS.Ji.GFD3

end
