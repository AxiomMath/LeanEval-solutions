module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.Graph
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Fubini
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.GFD3
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.GFDFibre
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.GFDLin

set_option maxSynthPendingDepth 3

/-!
# Fibres of the rational map `X ⇢ ℙᵐ` given by a general tuple: building blocks

Route for `general_graphFibre_dim` (see its docstring): the set of good tuples is open
(`general_of_exists_good`: upper semicontinuity of fibre dimension for the proper family of
graph fibres over `(tuple space) × ℙᵐ`, at *all* scheme points `b` of `ℙᵐ`), so one good tuple
suffices; a good tuple is the first `m+1` entries of a base point free `(m+2)`-tuple `σ`
(`good_of_bpf`), because `ψ_σ : X ⟶ ℙ^{m+1}` is quasi-finite (`finite_fibres_of_bpf`:
`ψ^*𝒪(1) = L` is ample).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Stacks.Ample KLOS.Bertini KLOS.Ji

universe u

namespace KLOS.Ji.GFD

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  {L : X.Modules} [IsInvertibleModule X L] {m : ℕ}

/-- The fibre over `b` of `φ_U : X ∖ B ⟶ ℙᵐ` defined by sections `σ` (as a subset of `X`). -/
def gfib (σ : Fin (m + 1) → Γ(L, ⊤)) (b : projectiveSpaceOver m (Spec (.of k))) : Set X :=
  {x | ∃ hx : x ∈ baseFreeOpen σ, graphMap σ f ⟨x, hx⟩ = b}

/-- **Openness of the good locus** (EXTERNAL; standard).  Let `Y ⊆ 𝔸(V^{m+1}) × X × ℙᵐ` be the
closed subscheme `{(τ, x, b) : τ(x) ∝ b}` (2×2 minors `τᵢ(x) bⱼ - τⱼ(x) bᵢ`; it is proper over
`P = 𝔸(V^{m+1}) × ℙᵐ` since `X` is).  The fibre of `Y` over a point `(τ, b)` (`τ` a `k`-point,
`b` any scheme point of `ℙᵐ`, i.e. the `κ(b)`-point `τ` of `P_b`) is `gfib τ b ∪ B(τ)_{κ(b)}`.  By
upper semicontinuity of fibre dimension of the proper finitely presented `Y → P`
(`upperSemicontinuous_fiberDimension`) the set of points of `P` with fibre dimension `≥ 2` is
closed; its image `Z` in the tuple space under the proper (hence closed) projection is closed.
If one `k`-tuple `τ₀` has `B(τ₀)` finite and all `gfib τ₀ b ≤ 1`-dimensional, `τ₀ ∉ Z`, so
`𝔸 ∖ Z` is a nonempty open, hence (`exists_poly_of_isOpen`, as in
`BDa.Fam.exists_poly_of_dense_lt`) cut out by a nonzero polynomial `F`, and for every tuple with
`F ≠ 0` the same bounds hold (dimension of the finite-type `κ(b)`-scheme `B_{κ(b)}` equals `dim B = 0`,
and `dim gfib = dim (fibre of Y) ` as it is the open part of the fibre). -/
theorem general_of_exists_good [IsProper f] [Infinite k] {V : KLOS.Bertini.LinSys f L} [FiniteDimensional k V]
    (h0 : ∃ τ : Fin (m + 1) → V, (baseLocus (fun i => sec (τ i))).Finite ∧
      ∀ b, topologicalKrullDim (gfib (f := f) (fun i => sec (τ i)) b) ≤ 1) :
    IsGeneral (k := k) (V := Fin (m + 1) → V)
      (fun τ => ∀ b, topologicalKrullDim (gfib (f := f) (fun i => sec (τ i)) b) ≤ 1) :=
  GFD3.general_of_family (GFD3.gfamily V m) h0

/-- **Quasi-finiteness of a base point free `n`-dimensional-ample map** (EXTERNAL; standard).
If `L` is ample on the proper `k`-scheme `X`, and `σ₀..σ_{m'}` have empty base locus, then
`ψ_σ : X ⟶ ℙ^{m'}` has finite fibres over every scheme point `b`.  Proof: `ψ^*𝒪(1) = L`;
the fibre `X_b` is proper over `κ(b)` and `L|_{X_b} = ψ^*𝒪(1)|_{X_b}` is trivial yet ample (ampleness
is stable under the base change `X_{κ(b)}`), so `X_b` is a proper scheme with ample `𝒪`, i.e.
finite over `κ(b)`. -/
theorem finite_fibres_of_bpf [IsProper f] (hL : Scheme.Modules.IsAmple X L)
    {m' : ℕ} (σ : Fin (m' + 1) → Γ(L, ⊤)) (hB : baseLocus σ = ∅)
    (b : projectiveSpaceOver m' (Spec (.of k))) : (gfib (f := f) σ b).Finite := by
  set U := baseFreeOpen σ with hU
  have hUtop : U = ⊤ := by
    ext x
    simp [hU, baseFreeOpen, hB]
  haveI : IsIso U.ι := by
    rw [hUtop]; exact inferInstanceAs (IsIso X.topIso.hom)
  haveI : IsProper (U.ι ≫ f) := inferInstance
  haveI : IsProper (graphMap σ f) := by
    have h : graphMap σ f ≫ (projectiveSpaceOver m' (Spec (.of k)) ↘ Spec (.of k)) = U.ι ≫ f :=
      Stacks.ProjectiveFromSections.toProjectiveSpaceOver_fst _ _ _
    haveI : IsProper (projectiveSpaceOver m' (Spec (.of k)) ↘ Spec (.of k)) := inferInstance
    haveI : IsProper (graphMap σ f ≫ (projectiveSpaceOver m' (Spec (.of k)) ↘ Spec (.of k))) := by
      rw [h]; infer_instance
    exact MorphismProperty.of_postcomp (W := @IsProper) (W' := @IsSeparated) _
      (projectiveSpaceOver m' (Spec (.of k)) ↘ Spec (.of k)) inferInstance this
  haveI : (projectiveSpaceOver m' (Spec (.of k))).IsSeparated := by
    constructor
    rw [← Limits.terminal.comp_from (projectiveSpaceOver m' (Spec (.of k)) ↘ Spec (.of k))]
    infer_instance
  haveI : IsInvertibleModule U ((Scheme.Modules.pullback U.ι).obj L) :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback U.ι L
  have hamp : IsAmple U ((Scheme.Modules.pullback U.ι).obj L) :=
    Stacks.AmpleBridge.isAmple_pullbackModule_of_isIso U.ι L
      ((Stacks.AmpleBridge.isAmple_iff_isAmple X L).mpr hL)
  obtain ⟨θ, -⟩ := exists_iso_projectiveSpaceTwistingSheaf_toProjectiveSpaceOver
    (L := (Scheme.Modules.pullback U.ι).obj L) _ (generatesStalks_baseFreeOpen σ)
    (U.ι ≫ f)
  have hfin := finite_preimage_singleton_of_ample (graphMap σ f) b
    (Stacks.AmpleProjectiveImmersion.projectiveSpaceTwistingSheaf m' (Spec (.of k))) ((Scheme.Modules.pullback U.ι).obj L) hamp θ
  refine (hfin.image U.ι).subset ?_
  rintro x ⟨hx, hxb⟩
  exact ⟨⟨x, hx⟩, hxb, rfl⟩

/-- **Linear projection step** (EXTERNAL; standard).  If `σ₀..σ_{m+1}` have empty base locus and
all fibres of `ψ_σ : X ⟶ ℙ^{m+1}` are finite (and `X` is proper over `k`), then for
`τ = (σ₀..σ_m)` the base locus is finite (= fibre of `ψ` over the centre `e_{m+1}`) and every
`gfib τ b` has dimension `≤ 1`.  Proof: `gfib τ b = ψ⁻¹(π⁻¹ b)` for the linear projection
`π : ℙ^{m+1} ∖ {e_{m+1}} ⟶ ℙᵐ`, whose fibre `π⁻¹ b` is `𝔸¹_{κ(b)}`.  For `g ∈ gfib τ b`,
`κ(g)` is finite over `κ(ψ g)` (quasi-finite) and `κ(ψ g) = κ(b)(t)`, so
`dim closure {g} = trdeg κ(g)/k ≤ dim closure {b} + 1`; conclude with `BDa.dim_fibre_le`. -/
theorem good_of_quasifinite [IsProper f] (σ : Fin (m + 2) → Γ(L, ⊤)) (hB : baseLocus σ = ∅)
    (hfin : ∀ b : projectiveSpaceOver (m + 1) (Spec (.of k)), (gfib (f := f) σ b).Finite) :
    (baseLocus (fun i : Fin (m + 1) => σ i.castSucc)).Finite ∧
      ∀ b, topologicalKrullDim (gfib (f := f) (fun i : Fin (m + 1) => σ i.castSucc) b) ≤ 1 :=
  ⟨finite_baseLocus_tau σ hB hfin, fun b => dim_graphFibre_tau_le_one σ hB hfin b⟩

end KLOS.Ji.GFD

end
