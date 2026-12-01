module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Nodes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Hilbertian
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Main
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Main

set_option maxSynthPendingDepth 3

/-!
# Néron's specialization theorem (book 8.4.5)

Let `k` be a field finitely generated over `ℚ`, `U ⊊ ℙ¹_k` a nonempty open subscheme and
`π : T ⟶ U` smooth projective of relative dimension one with geometrically connected fibres.
Then for infinitely many (equivalently, a Zariski dense set of) rational points `u ∈ U(k)` the
kernel of the specialization map `Pic(T) ⟶ Pic(T_u)` is torsion; i.e.
`Pic(T) ⊗ ℚ ⟶ Pic(T_u) ⊗ ℚ` is injective. This is the form in which the theorem is used in
book 8.4.7 / 8.5.12.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.SheafOfModules

universe u

namespace KLOS.Neron

variable {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U}

/-- A group homomorphism with torsion kernel and finitely generated target has source of finite
rank. -/
theorem hasFiniteRank_of_torsion_ker {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (φ : G →+ H) (hker : ∀ x, φ x = 0 → IsOfFinAddOrder x) (hH : AddGroup.FG H) :
    HasFiniteRank G := by
  classical
  haveI : Module.Finite ℤ H := Module.Finite.iff_addGroup_fg.mpr hH
  have hrange : (φ.range).FG := by
    have h := (Submodule.fg_iff_addSubgroup_fg (φ.range.toIntSubmodule)).mp
      (IsNoetherian.noetherian _)
    simpa using h
  obtain ⟨T, hT⟩ := AddSubgroup.isAddFG_iff.1 hrange
  choose s hs using fun t : T => (show (t : H) ∈ φ.range from hT ▸ AddSubgroup.subset_closure t.2)
  refine ⟨AddSubgroup.closure (Set.range s), AddSubgroup.isAddFG_iff.2 ⟨Set.finite_range s |>.toFinset, by simp⟩, ?_⟩
  intro x
  have hx : φ x ∈ AddSubgroup.map φ (AddSubgroup.closure (Set.range s)) := by
    rw [AddMonoidHom.map_closure]
    have : (T : Set H) ⊆ φ '' Set.range s := by
      intro t ht
      exact ⟨s ⟨t, ht⟩, ⟨_, rfl⟩, hs ⟨t, ht⟩⟩
    have h2 : φ x ∈ AddSubgroup.closure (T : Set H) := hT ▸ ⟨x, rfl⟩
    exact AddSubgroup.closure_mono this h2
  obtain ⟨f, hf, hfx⟩ := hx
  obtain ⟨n, hn, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (hker (x - f) (by simp [hfx]))
  refine ⟨n, hn, ?_⟩
  have : n • x = n • f := by
    rw [smul_sub, sub_eq_zero] at hnx
    exact hnx
  rw [this]
  exact AddSubgroup.nsmul_mem _ hf n

/-- **Néron's specialization theorem** (book 8.4.5, in the torsion form used in 8.4.7). -/
theorem neron_specialization [CharZero k] (hk : Algebra.EssFiniteType ℚ k)
    (h : Setting k U T j π) :
    {u : RatPt (j ≫ P1.toSpec k) | SpecKerTorsion π u.1}.Infinite :=
  -- Kummer/Hilbert route (`Specialization/`): relative Jacobian datum (JD), Lang–Néron for
  -- sections (LN, which uses `MordellWeil.pic_fg_of_curve` for the fibre curves) and the Kummer
  -- rings (KR), combined with Hilbert irreducibility over `k`.
  Spec.neron_specialization_hilbert hk h

end KLOS.Neron

end
