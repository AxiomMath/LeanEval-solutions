module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.Members

set_option maxSynthPendingDepth 3

/-!
# Members of a pair pencil (for `exists_nice_pencil`): the main identification

If `s, t ∈ L(E)` form a pair (`HP647.IsPair`) and, for all `c ∈ k` outside a finite set, `div(t - c s) + E`
is a geometrically integral prime divisor, then all but finitely many members of
`algTPencil k(t/s)` with a `k`-rational component are true members equal to a single geometrically
integral prime divisor.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.NicePencil

open KLOS.HP647 KLOS.Plin KLOS.TrueMembers

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsProper f]

theorem memberOf_eq_of_mem [Algebra k X.functionField] {F : IntermediateField k X.functionField}
    {y₀ y : CodimOne X} (h : y ∈ memberOf F y₀) : memberOf F y = memberOf F y₀ := by
  obtain ⟨-, hr, hcc⟩ := h
  have hfib : pencilFibre F y = pencilFibre F y₀ := by
    ext x
    simp only [pencilFibre, Set.mem_setOf_eq, hr]
  ext y'
  simp only [memberOf, Set.mem_setOf_eq, hr, hfib, hcc]

theorem members_of_pair (hX : NPVar X k f) (E : Div X) (s t : X.functionField)
    (hst : letI := functionFieldAlgebra f; IsPair k E s t) (Bad : Set k) (hBad : Bad.Finite)
    (hgi : letI := functionFieldAlgebra f; ∀ c : k, c ∉ Bad → ∃ Y : CodimOne X,
      IsGeomIntegralDiv f Y ∧
        divisorOf (t - algebraMap k X.functionField c * s) + E = Div.ofSet {Y}) :
    letI := functionFieldAlgebra f
    ∃ Es : Set (Set (CodimOne X)), Es.Finite ∧
      ∀ D ∈ algTPencil (pairField (k := k) s t), D ∉ Es →
        (∃ y ∈ D, IsKRational (pairField (k := k) s t) y) →
          IsTrueMember (pairField (k := k) s t) D ∧ ∃ y, D = {y} ∧ IsGeomIntegralDiv f y := by
  letI := functionFieldAlgebra f
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  have hκ : IsConstantField X k := Pdeg.isConstantField_of_npVar' hX
  have hc := constOrd_functionFieldAlgebra f
  have hconst := TrueMembers.algebraMap_mem_range_stalk (f := f)
  have hs := pair_ne_zero_left hst
  have hg : Transcendental k (t / s) := pair_transcendental hX.algClosed hst
  have hg0 : t / s ≠ 0 := trans_ne_zero hg
  haveI : CompactSpace X := by
    haveI := hX.isProper
    exact QuasiCompact.compactSpace_of_compactSpace f
  set g := t / s with hgdef
  set F : IntermediateField k X.functionField := pairField (k := k) s t with hFdef
  have hFg : F = IntermediateField.adjoin k {g} := rfl
  have hfinOrd : ∀ h : X.functionField, h ≠ 0 → {y : CodimOne X | X.ord h y.1 ≠ 0}.Finite :=
    fun h hh => IsPrincipal.finite_support (D := divisorOf h) ⟨h, hh, fun _ => rfl⟩
  have hfin1 : {y : CodimOne X | X.ord g y.1 < 0}.Finite :=
    (hfinOrd g hg0).subset fun y hy => ne_of_lt hy
  have hfin2 : (⋃ c ∈ Bad, {y : CodimOne X | 0 < X.ord (g - algebraMap k X.functionField c) y.1}).Finite :=
    hBad.biUnion fun c _ =>
      (hfinOrd _ (trans_ne_zero (transcendental_sub_alg hg c))).subset
        fun y hy => ne_of_gt hy
  refine ⟨memberOf F '' ({y : CodimOne X | X.ord g y.1 < 0} ∪
    ⋃ c ∈ Bad, {y : CodimOne X | 0 < X.ord (g - algebraMap k X.functionField c) y.1}),
    (hfin1.union hfin2).image _, ?_⟩
  intro D hD hDE ⟨y, hyD, hkr⟩
  obtain ⟨y₀, hv₀, hD₀⟩ := (mem_algTPencil_iff F D).1 hD
  have hyD' : y ∈ memberOf F y₀ := hD₀ ▸ hyD
  have hyv : IsVertical F y := hyD'.1
  have hDy : D = memberOf F y := by rw [hD₀, memberOf_eq_of_mem hyD']
  have hyS : y ∉ ({y : CodimOne X | X.ord g y.1 < 0} ∪
      ⋃ c ∈ Bad, {y : CodimOne X | 0 < X.ord (g - algebraMap k X.functionField c) y.1}) :=
    fun h => hDE ⟨y, h, hDy.symm⟩
  have hnn : 0 ≤ X.ord g y.1 := by
    by_contra hneg
    exact hyS (Or.inl (not_le.1 hneg))
  obtain ⟨a, ha⟩ := kRational_aux hconst y hkr g (IntermediateField.mem_adjoin_simple_self k g)
    hg0 hnn
  have hg' := transcendental_sub_alg hg a
  have hga : g - algebraMap k X.functionField a ≠ 0 := trans_ne_zero hg'
  have hpos : 0 < X.ord (g - algebraMap k X.functionField a) y.1 := ha.resolve_left hga
  have haBad : a ∉ Bad := fun h =>
    hyS (Or.inr (Set.mem_biUnion h hpos))
  obtain ⟨Y, hYg, hYdiv⟩ := hgi a haBad
  obtain ⟨hYpos, hYone⟩ := place_facts hc hκ hst Y a hYdiv
  have hyY : y = Y := hYpos y hpos
  subst hyY
  have hFg' : F = IntermediateField.adjoin k {g - algebraMap k X.functionField a} := by
    rw [adjoin_sub_alg_eq]; rfl
  have hv : IsVertical F y := hyv
  have hcomp : {y' : CodimOne X | IsVertical F y' ∧ pencilRing F y'.1 = pencilRing F y.1} =
      {y' | 0 < X.ord (g - algebraMap k X.functionField a) y'.1} := by
    rw [hFg']
    exact components_eq_of_pos hc hg' y hpos
  have hsing : {y' : CodimOne X | IsVertical F y' ∧ pencilRing F y'.1 = pencilRing F y.1} =
      {y} := by
    ext y'
    constructor
    · intro h
      have : y' ∈ {y' : CodimOne X | 0 < X.ord (g - algebraMap k X.functionField a) y'.1} :=
        hcomp ▸ h
      exact hYpos y' this
    · intro h
      rw [Set.mem_singleton_iff] at h
      subst h
      exact ⟨hv, rfl⟩
  have hDY : D = {y} := by
    rw [hDy, ← hsing]
    ext y'
    constructor
    · intro h; exact ⟨h.1, h.2.1⟩
    · intro h
      have := hsing ▸ h
      rw [Set.mem_singleton_iff] at this
      subst this
      exact self_mem_memberOf hv
  refine ⟨⟨y, hv, ?_, ?_, ?_⟩, y, hDY, hYg⟩
  · rw [hFg']; exact isKRational_of_pos hc hg' y hpos
  · rw [hDY, ← hsing]
  · intro y' hy'
    rw [hDY, Set.mem_singleton_iff] at hy'
    subst hy'
    refine ⟨g - algebraMap k X.functionField a, ?_, hga, hYone⟩
    rw [hFg']; exact IntermediateField.mem_adjoin_simple_self k _

end KLOS.NicePencil

end
