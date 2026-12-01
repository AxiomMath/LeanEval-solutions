module

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import LeanEval.NikolovSegal.Inputs.MS.Defs
public import LeanEval.NikolovSegal.Inputs.KeyThm.Interface

/-!
# Quasirandom groups have no proper subgroups of small index

If every complex representation of `G` of dimension `< m` is trivial (`KeyThm.IsQuasirandom G m`),
then every proper subgroup has index `≥ m`: the permutation representation on `G ⧸ K` (dimension
`[G : K]`, via `Fin [G:K] ≃ G ⧸ K` and permutation matrices) is non-trivial.  Combined with
the weak Landazuri–Seitz bound (`MS.minIndex_lie_pow`) this gives a polynomial lower bound on the
index of proper subgroups of groups of Lie type.
-/

@[expose] public section

namespace NikolovSegal.MS.LieC

universe u

/-- The permutation representation `Perm (Fin n) →* GL (Fin n) ℂ` by permutation matrices. -/
noncomputable def permGL (n : ℕ) : Equiv.Perm (Fin n) →* Matrix.GeneralLinearGroup (Fin n) ℂ :=
  (Matrix.permMatrixHom (n := Fin n) (R := ℂ)).toHomUnits

theorem permGL_injective (n : ℕ) : Function.Injective (permGL n) := by
  rw [injective_iff_map_eq_one]
  intro σ h
  have h1 : (σ⁻¹.permMatrix ℂ) = 1 := by
    have := congrArg Units.val h
    simpa [permGL] using this
  ext i
  have h2 := (Matrix.ext_iff.2 h1) (σ i) i
  by_contra hne
  simp [PEquiv.toMatrix_apply, Matrix.one_apply] at h2
  exact hne (by rw [h2]; rfl)

/-- **Min index.** -/
theorem le_index_of_isQuasirandom {G : Type u} [Group G] [Finite G] {m : ℕ}
    (hG : NikolovSegal.KeyThm.IsQuasirandom G m) {K : Subgroup G} (hK : K ≠ ⊤) : m ≤ K.index := by
  by_contra hlt
  rw [not_le] at hlt
  have hfin : K.FiniteIndex := ⟨Subgroup.index_ne_zero_of_finite⟩
  haveI : Finite (G ⧸ K) := Subgroup.finite_quotient_of_finiteIndex
  have e : (G ⧸ K) ≃ Fin K.index := by
    exact (Finite.equivFin (G ⧸ K)).trans (finCongr rfl)
  let φ : G →* Equiv.Perm (Fin K.index) :=
    (Equiv.permCongrHom e).toMonoidHom.comp (MulAction.toPermHom G (G ⧸ K))
  have h1 := hG K.index hlt ((permGL K.index).comp φ)
  have h2 : φ = 1 := by
    apply (injective_iff_map_eq_one _).1 (permGL_injective K.index) |> fun _ => ?_
    ext g : 1
    exact permGL_injective K.index (by simpa using congrArg (fun f => f g) h1)
  obtain ⟨g, hg⟩ : ∃ g : G, g ∉ K := by
    by_contra hc; simp only [not_exists, not_not] at hc; exact hK (eq_top_iff.2 fun g _ => hc g)
  have h3 : g • ((1 : G) : G ⧸ K) = ((1 : G) : G ⧸ K) := by
    have := congrArg (fun f => e.symm (f (e ((1 : G) : G ⧸ K)))) (congrArg (fun f => f g) h2)
    simpa [φ, Equiv.permCongrHom] using this
  apply hg
  have h4 : ((g : G) : G ⧸ K) = ((1 : G) : G ⧸ K) := by simpa using h3
  simpa using (QuotientGroup.eq.1 h4)

end NikolovSegal.MS.LieC

namespace NikolovSegal.MS.LieC

/-- **Min index via a subgroup.**  If `S` is simple and `Y ≤ S` is non-trivial with every proper
subgroup of `Y` of index `≥ m`, then every proper subgroup of `S` has index `≥ m`.  Proof: if
`[S : H] < m` then `[Y^g : Y^g ∩ H] ≤ [S : H] < m` forces `Y^g ≤ H` for all `g`, so `H` contains
the normal closure of `Y`, which is `S`.  (Use with a root `SL_2(q)` and Galois' bound
`q + 1` for `PSL_2(q)` as an alternative to Landazuri–Seitz.) -/
theorem le_index_of_le_index_subgroup {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    {Y : Subgroup S} (hY : Y ≠ ⊥) {m : ℕ}
    (hm : ∀ H : Subgroup Y, H ≠ ⊤ → m ≤ H.index) {H : Subgroup S} (hH : H ≠ ⊤) :
    m ≤ H.index := by
  by_contra hlt
  rw [not_le] at hlt
  have key : ∀ (g : S) (y : S), y ∈ Y → g * y * g⁻¹ ∈ H := by
    intro g y hy
    let f : Y →* S := (MulAut.conj g).toMonoidHom.comp Y.subtype
    have hle : (H.comap f).index ≤ H.index := by
      rw [Subgroup.index, Subgroup.index]
      haveI : Finite (S ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
      refine Nat.card_le_card_of_injective
        (Quotient.map' f (fun a b hab => ?_) : Y ⧸ H.comap f → S ⧸ H) ?_
      · rw [QuotientGroup.leftRel_apply] at hab ⊢
        simpa [map_mul, map_inv] using hab
      · intro a b
        induction a using Quotient.inductionOn'
        induction b using Quotient.inductionOn'
        intro hab
        apply Quotient.sound'
        have := Quotient.exact' hab
        rw [QuotientGroup.leftRel_apply] at this ⊢
        simpa [map_mul, map_inv] using this
    have htop : H.comap f = ⊤ := by
      by_contra hne
      exact absurd (lt_of_le_of_lt hle hlt) (not_lt.2 (hm _ hne))
    have : (⟨y, hy⟩ : Y) ∈ H.comap f := by rw [htop]; trivial
    simpa [f] using this
  have hN : Subgroup.normalClosure (Y : Set S) ≤ H := by
    rw [Subgroup.normalClosure, Subgroup.closure_le]
    show Group.conjugatesOfSet (Y : Set S) ⊆ H
    intro x hx
    rw [Group.mem_conjugatesOfSet_iff] at hx
    obtain ⟨y, hy, hc⟩ := hx
    obtain ⟨c, hc⟩ := isConj_iff.1 hc
    rw [← hc]
    exact key c y hy
  have hbot : Subgroup.normalClosure (Y : Set S) ≠ ⊥ := by
    intro h
    apply hY
    rw [eq_bot_iff, ← h]
    exact fun y hy => Subgroup.subset_normalClosure hy
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.normalClosure (Y : Set S)) with h | h
  · exact hbot h
  · exact hH (eq_top_iff.2 (h ▸ hN))

end NikolovSegal.MS.LieC
