module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.FibreSectionBridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.TDeg.Facts
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.LeafProofs.IntercompsHeight

set_option maxSynthPendingDepth 3

/-!
# `exists_fibre_sections` (book 6.4.12, node RB)

For every member `D = {y}` of an algebraic `ℚ`-Cartier pencil lying over an irreducible fibre,
`fibreDiv F y = e [y]` with `e = fibreMult F y`; a multiple `m' · e [y]` is locally principal, so it
is the divisor of a section `σ_D` of an invertible sheaf `N_D` (`FSB.exists_section_of_locPrincipal`),
and `m_D = m' e`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Lift6410.FS

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsProper f]

theorem exists_fibre_sections_aux (hX : NPVar X k f) (𝒟 : Set (Set (CodimOne X)))
    (hQ : IsQCartierPencilCof f 𝒟) (B : Set X) (hB : IsTPencilWith 𝒟 B) :
    ∃ (N : 𝒟 → InvMod X) (σ : ∀ D : 𝒟, Γ((N D).M, ⊤)) (m : 𝒟 → ℕ), (∀ D, 0 < m D) ∧
      ∃ Ex : Set 𝒟, Ex.Finite ∧ ∀ D : 𝒟, D ∉ Ex →
        ((Stacks.Chow.zeroSchemeOfSection X (N D).M (σ D)).support : Set X) = tSupp D.1 ∧
        ∀ y ∈ D.1, Module.length (X.presheaf.stalk y.1) (X.presheaf.stalk y.1 ⧸
          IdealSheafData.stalk (Stacks.Chow.zeroSchemeOfSection X (N D).M (σ D)) y.1) =
            (m D : ℕ∞) := by
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  letI := functionFieldAlgebra f
  obtain ⟨F, hF1, hFrc, rfl, hfib⟩ := hQ
  have hfin := KLOS.finite_reducible hX F hF1 hFrc
  set M : CodimOne X → Set (CodimOne X) := fun y =>
    {y' | IsVertical F y' ∧ pencilRing F y'.1 = pencilRing F y.1 ∧
      connectedComponentIn (pencilFibre F y \ pencilBase F) y'.1 =
        connectedComponentIn (pencilFibre F y \ pencilBase F) y.1} with hM
  set bad : Set (CodimOne X) := {y | pVertical f F y ∧ ¬ (pComponents f F y).Subsingleton} ∪
    {y | IsVertical F y ∧ ¬ IsQCartier (fibreDiv F y)} with hbad
  set Ex : Set (algTPencil F) := {D | D.1 ∈ M '' bad} with hEx
  have hExfin : Ex.Finite := ((hfin.union hfib).image M).preimage Subtype.val_injective.injOn
  have key : ∀ D : algTPencil F, ∃ (N : InvMod X) (t : Γ(N.M, ⊤)) (mm : ℕ), 0 < mm ∧ (D ∉ Ex →
      ((Stacks.Chow.zeroSchemeOfSection X N.M t).support : Set X) = tSupp D.1 ∧
        ∀ y ∈ D.1, Module.length (X.presheaf.stalk y.1) (X.presheaf.stalk y.1 ⧸
          IdealSheafData.stalk (Stacks.Chow.zeroSchemeOfSection X N.M t) y.1) = (mm : ℕ∞)) := by
    intro D0
    obtain ⟨y, hyv, hDy0⟩ := D0.2
    have hDy : D0.1 = M y := hDy0
    by_cases hqc : IsQCartier (fibreDiv F y)
    swap
    · have hloc0 : (0 : Div X).IsLocPrincipal := fun x =>
        ⟨⊤, trivial, 1, one_ne_zero, fun Z _ => by simp [Scheme.ord_one]⟩
      obtain ⟨N, t, -, -⟩ := KLOS.Lift6410.FSB.exists_section_of_locPrincipal hloc0 le_rfl
      refine ⟨N, t, 1, one_pos, fun hD => ?_⟩
      exact absurd ⟨y, Or.inr ⟨hyv, hqc⟩, hDy.symm⟩ hD
    obtain ⟨m', hm', hloc⟩ := KLOS.P648.TDeg.exists_isLocPrincipal_multiple hX F hF1 hyv hqc
    have hepos := KLOS.Pdeg.fibreMult_pos F hyv
    have hy_mem : y ∈ M y := ⟨hyv, rfl, rfl⟩
    have hE0 : 0 ≤ m' • fibreDiv F y := by
      intro y'
      simp only [Pi.smul_apply, nsmul_eq_mul, Pi.zero_apply]
      unfold fibreDiv
      split_ifs <;> positivity
    obtain ⟨N, t, hsupp, hlen⟩ := KLOS.Lift6410.FSB.exists_section_of_locPrincipal hloc hE0
    refine ⟨N, t, m' * fibreMult F y, Nat.mul_pos hm' hepos, fun hD => ?_⟩
    have hDex : D0.1 ∉ M '' bad := hD
    have hsub : (pComponents f F y).Subsingleton := by
      by_contra h
      exact hDex ⟨y, Or.inl ⟨hyv, h⟩, hDy.symm⟩
    have hMeq : M y = {y} := by
      ext y'
      constructor
      · intro hy'
        exact hsub ⟨hy'.1, hy'.2.1⟩ ⟨hyv, rfl⟩
      · intro hy'
        rw [Set.mem_singleton_iff] at hy'
        rw [hy']; exact hy_mem
    have hfd : ∀ y' : CodimOne X, fibreDiv F y y' = if y' = y then (fibreMult F y : ℤ) else 0 := by
      intro y'
      unfold fibreDiv
      by_cases h : y' = y
      · subst h; simp [hyv]
      · have : ¬ (IsVertical F y' ∧ pencilRing F y'.1 = pencilRing F y.1) := by
          rintro ⟨h1, h2⟩
          exact h (hsub ⟨h1, h2⟩ ⟨hyv, rfl⟩)
        simp [this, h]
    have hEy : (m' • fibreDiv F y) y = ((m' * fibreMult F y : ℕ) : ℤ) := by
      simp [hfd]
    refine ⟨?_, fun y' hy' => ?_⟩
    · rw [hsupp, hDy, hMeq]
      have : Function.support (m' • fibreDiv F y) = {y} := by
        ext y'
        simp only [Function.mem_support, Pi.smul_apply, hfd, Set.mem_singleton_iff]
        by_cases h : y' = y
        · subst h; simp; omega
        · simp [h]
      change Div.supp (m' • fibreDiv F y) = tSupp {y}
      unfold Div.supp
      rw [this]
      simp [tSupp]
    · change y' ∈ D0.1 at hy'
      rw [hDy, hMeq, Set.mem_singleton_iff] at hy'
      subst hy'
      rw [hlen, hEy, Int.toNat_natCast]
  choose N t mm hmm hkey using key
  exact ⟨N, t, mm, hmm, Ex, hExfin, hkey⟩

end KLOS.Lift6410.FS

end
