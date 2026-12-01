module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Defs
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.AssemblyProofs.UncountableAssembly
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.AssemblyProofs.UncountableGeom

set_option maxSynthPendingDepth 3

/-!
# Uncountable fields (book 6.3.5)

Over an uncountable field a t-pencil has uncountably many members. (The book then uses that the
Chow variety has countably many components; here the same conclusion is obtained from the
countability of `ℤ`: uncountably many members have the *same* degree, see
`Pencils/Interfaces.lean`.)

* `exists_dim_of_isTPencil`: a t-pencil forces `dim X ≥ 1` (a member contains a codim-one point).
* `exists_curve_through`: through a closed point `x` of an irreducible variety of dimension `≥ 1`
  there is an irreducible curve (generic point `c`, `height c = 1`) not contained in a given proper
  closed set `Z`. (Any two closed points of an irreducible variety lie on an irreducible curve.)
* `uncountable_closedPoints` (E11): an irreducible curve over an uncountable field has uncountably
  many closed points (finite map to `𝔸¹`).
* `not_countable_of_isTPencil`: take `D₀ ∈ 𝒟`, a closed point `x ∈ tSupp D₀ ∖ B` (a non-empty
  locally closed subset of a Jacobson scheme has a closed point), a curve `c` through `x` not in
  `tSupp D₀`; then `c ∉ tSupp D` for all `D ∈ 𝒟` (else `x ∈ tSupp D ∩ tSupp D₀ ⊆ B`), so each
  `closure{c} ∩ tSupp D` is finite; the cover axiom gives a map from the closed points of
  `closure{c}` to `𝒟` with finite fibres.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

/-- **N-U1.** A t-pencil forces `dim X = d + 1` for some `d : ℕ`. -/
theorem exists_dim_of_isTPencil (hX : NPVar X k f) {𝒟 : Set (Set (CodimOne X))}
    (h𝒟 : IsTPencil 𝒟) : ∃ d : ℕ, topologicalKrullDim X = (d + 1 : ℕ) := by
  obtain ⟨n, hn⟩ := hX.exists_dim
  have h1 := Pcore.one_le_dim_of_isTPencil hX h𝒟
  rw [hn] at h1
  have : 1 ≤ n := by exact_mod_cast h1
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  exact ⟨d, hn⟩

/-- **N-U2.** Irreducible curves through a closed point outside a proper closed set. -/
theorem exists_curve_through (hX : NPVar X k f) (hdim : 1 ≤ topologicalKrullDim X) {x : X}
    (hx : IsClosed ({x} : Set X)) {Z : Set X} (hZ : IsClosed Z) (hZ' : Z ≠ Set.univ) :
    ∃ c : X, height c = 1 ∧ x ∈ closure {c} ∧ c ∉ Z :=
  Pcore.exists_curve_through hX hdim hx hZ hZ'

/-- **N-U3 (book E11).** -/
theorem uncountable_closedPoints [Uncountable k] (hX : NPVar X k f) {c : X} (hc : height c = 1) :
    ¬ Set.Countable {p : X | IsClosed ({p} : Set X) ∧ p ∈ closure {c}} :=
  haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_isProjectiveHom hX.proj
  Pcore.uncountable_closedPoints_aux f hc

/-- **N-U4 (the uncountability part of book 6.3.5).** -/
theorem not_countable_of_isTPencil [Uncountable k] (hX : NPVar X k f)
    (𝒟 : Set (Set (CodimOne X))) (h𝒟 : IsTPencil 𝒟) : ¬ 𝒟.Countable :=
  Pcore.not_countable_of_isTPencil_aux hX (fun _ hc => uncountable_closedPoints hX hc) 𝒟 h𝒟

end KLOS

end
