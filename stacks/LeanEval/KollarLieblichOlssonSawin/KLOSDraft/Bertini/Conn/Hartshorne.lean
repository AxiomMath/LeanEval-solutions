module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.Glue

set_option maxSynthPendingDepth 3

/-!
# Hartshorne's connectedness dimension (for book 10.2.3 with `r ≥ 2`)

`IsConnectedInDim Y c` : `Y` is *connected in dimension `c`* (Hartshorne, *Complete intersections and
connectedness*, Amer. J. Math. 84 (1962)): `Y ∖ T` is connected for every closed `T ⊆ Y` with
`dim T < c` (so `c(Y) ≥ c` for the connectedness dimension `c(Y)`; `c = 0` means `Y` connected,
`c ≥ 1` implies that `Y` is nonempty, ...).  An irreducible `Y` of dimension `n` is connected in
dimension `n`.

`hartshorne_ample_section` is the (EXTERNAL) global form of [Har62, Prop. 2.1 / Cor. 2.4] (Grothendieck,
SGA 2 XIII 2.1 for the Lefschetz-type statement; the local statement `c(A/f) ≥ min(c(A) − 1, dim A/f − 1)`
for the cone over `Y` with the section ring):  an ample Cartier divisor on a proper equidimensional scheme
over an algebraically closed field which is connected in dimension `c` is connected in dimension
`min (c − 1) (dim Z)` hmm — precisely `min (c - 1) (m - 2)` where `m = dim Y`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample

universe u

namespace KLOS.Bertini

/-- **Hartshorne's connectedness theorem for ample sections** (EXTERNAL; [Har62, Prop 2.1, Cor 2.4],
SGA 2 XIII; proof via the section ring / cone and `c(A/f) ≥ min(c(A) - 1, dim A/f - 1)`).
`Y` proper over an algebraically closed field, equidimensional of dimension `m ≥ 2`, `L` ample, `s` a
section whose zero scheme has dimension `m - 1`.  If `Y` is connected in dimension `c ≥ 1`, then
`Z(s)` is connected in dimension `min (c - 1) (m - 2)`.

The proof (in `KLOSDraft/Bertini/HartshorneProofs/`) embeds `Y` in projective space with `Z(s)` a
hyperplane section (`Embed`), passes to the completed affine cone `Ŝ/JŜ` (`PN`), applies the local
connectedness theorem (`Local`, from Varbaro's Stacks 0ECR) and descends (`Assembly`, `Glue`). -/
theorem hartshorne_ample_section {K : Type u} [Field K] [IsAlgClosed K] {Y : Scheme.{u}}
    (g : Y ⟶ Spec (.of K)) [IsProper g] {L : Y.Modules} [IsInvertibleModule Y L]
    (hL : Scheme.Modules.IsAmple Y L) (s : Γ(L, ⊤)) {m c : ℕ} (hm : 2 ≤ m) (hc : 1 ≤ c)
    (hequi : ∀ C ∈ irreducibleComponents Y, topologicalKrullDim C = m)
    (hZ : topologicalKrullDim (zeroSchemeOfSection Y L s).subscheme + 1 = m)
    (hY : IsConnectedInDim Y c) :
    IsConnectedInDim (zeroSchemeOfSection Y L s).subscheme (min (c - 1) (m - 2)) :=
  Hartshorne.Glue.hartshorne_ample_section_of_embedding g hL s hm hc hequi hZ hY

end KLOS.Bertini

end
