module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Conn.BaseChange
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.ConnProofs.Main
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.ConnProofs.Gfh

set_option maxSynthPendingDepth 3

/-!
# Connectedness of positive-dimensional ample set-theoretic complete intersections (book 10.2.3)

`X` normal, proper, geometrically irreducible over `k` (char `0`); `Z = Z(s₁) ∩ ⋯ ∩ Z(s_r)` for
sections `s_i` of ample invertible sheaves `L_i`, positive dimensional. Then `Z` is geometrically
connected. (Connectedness depends only on `|Z|`, book 10.2.2, so any scheme structure on `Z`
will do; we use the scheme-theoretic intersection `cut ⊥ L s`.)

Book proof: repeated use of the connectedness of an ample divisor on a normal projective variety of
dimension `≥ 2` (Hartshorne II.7.8 / Zariski), over `k̄` where `X_{k̄}` is normal (char 0).
StacksDraft has `Stacks.AmpleSectionConnected.connectedSpace_zeroScheme_of_isAmple` (0FD9),
which needs `depth ≥ 2` at closed points (a normal scheme has this in dim `≥ 2`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample

universe u

namespace KLOS.Bertini

variable {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/- STATEMENT PROBLEM (klos-B-bert5): as stated (no codimension hypothesis) this is FALSE for `r = 2`.
Counterexample: `X = ℙ²_k`, `L₁ = L₂ = 𝒪(2)`, `s₁ = ℓ_C ℓ₁`, `s₂ = ℓ_C ℓ₂` with `ℓ_C, ℓ₁, ℓ₂` linear
forms such that `p = {ℓ₁ = ℓ₂ = 0}` is not on the line `C = {ℓ_C = 0}`. Then
`|Z(s₁) ∩ Z(s₂)| = C ∪ {p}` is disconnected of dimension `1 > 0`.
A correct statement needs the codimension condition `(r : WithBot ℕ∞) + topologicalKrullDim Z =
topologicalKrullDim X` (set-theoretic complete intersection) besides `0 < dim Z`. For `r ≤ 1` the
statement as given is true (and `r = 1` is `geometricallyConnected_zeroScheme_of_ample` below). -/
/-- **Book 10.2.3.** -/
theorem geometricallyConnected_of_ample_sci [IsProper f] [IsNormal X]
    (hX : GeometricallyIrreducible f) {r : ℕ} (L : Fin r → X.Modules)
    [∀ i, IsInvertibleModule X (L i)] (hL : ∀ i, Scheme.Modules.IsAmple X (L i))
    (s : ∀ i, Γ(L i, ⊤))
    (hdim : 0 < topologicalKrullDim (cut ⊥ L s).subscheme)
    (hcodim : (r : WithBot ℕ∞) + topologicalKrullDim (cut ⊥ L s).subscheme =
      topologicalKrullDim X) :
    GeometricallyConnected ((cut ⊥ L s).subschemeι ≫ f) :=
  Conn.geometricallyConnected_of_ample_sci' f hX L hL s hdim hcodim

/-- **Book 10.2.3, Grothendieck–Fulton–Hansen form** (SGA 2 XIII 2.1; Lazarsfeld, *Positivity I*,
Thm 3.3.3): no Cohen–Macaulay, normality or codimension-exactness hypothesis is needed, excess
components are allowed.  If `X` is proper and geometrically irreducible with `dim X ≥ r + 1` and
`sᵢ` are sections of ample invertible sheaves, then `Z(s₁) ∩ ⋯ ∩ Z(s_r)` is geometrically connected.
(`dim X ≥ r + 1` is sharp: `X = ℙ²`, `r = 2`, `Z = C ∪ {p}` above.)  This implies
`geometricallyConnected_of_ample_sci` (there `dim X = r + dim Z ≥ r + 1`). -/
theorem geometricallyConnected_of_ample_sci_gfh [IsProper f]
    (hX : GeometricallyIrreducible f) {r : ℕ} (L : Fin r → X.Modules)
    [∀ i, IsInvertibleModule X (L i)] (hL : ∀ i, Scheme.Modules.IsAmple X (L i))
    (s : ∀ i, Γ(L i, ⊤))
    (hr : (r : WithBot ℕ∞) + 1 ≤ topologicalKrullDim X) :
    GeometricallyConnected ((cut ⊥ L s).subschemeι ≫ f) :=
  Conn.geometricallyConnected_of_ample_sci_gfh' f hX L hL s hr

/-- **Book 10.2.3, the case `r = 1`** (connectedness of an ample divisor on a normal projective
variety of dimension `≥ 2`; Hartshorne II.7.8): a section of an ample invertible sheaf on a
normal, proper, geometrically irreducible `k`-scheme of dimension `≥ 2` has geometrically
connected zero scheme. -/
theorem geometricallyConnected_zeroScheme_of_ample [IsProper f] [IsNormal X]
    (hX : GeometricallyIrreducible f) {L : X.Modules} [IsInvertibleModule X L]
    (hL : Scheme.Modules.IsAmple X L) (s : Γ(L, ⊤)) (hdim : (2 : WithBot ℕ∞) ≤ topologicalKrullDim X) :
    GeometricallyConnected ((zeroSchemeOfSection X L s).subschemeι ≫ f) :=
  Conn.geometricallyConnected_zeroScheme_of_ample' f hX hL s hdim

end KLOS.Bertini

end
