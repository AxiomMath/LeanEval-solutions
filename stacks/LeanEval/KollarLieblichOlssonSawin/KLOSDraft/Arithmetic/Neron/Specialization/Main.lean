module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Criterion
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Hilbert
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Geometry
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Kummer.Asm
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Hilbertian

set_option maxSynthPendingDepth 3

/-!
# Néron's specialization theorem via Hilbert irreducibility (assembly of node N3)

`neron_specialization_hilbert` proves, from the nodes of this directory (now all proved)
(`exists_jacobianDatum`, `lang_neron_sections`, `exists_kummerRing`, the criterion `CR1–CR4`,
`hilbert_finite_etale`), the conclusion of N3 for `k`
finitely generated over `ℚ` — **without** the hypothesis `HasFiniteRank (Pic T)` (finite generation
of `J(A)` replaces it: Lang–Néron, node LN).  See `blueprint/B-neronSpec.md`, "Statement problems".
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial Stacks.SheafOfModules

universe u

namespace KLOS.Neron.Spec

variable {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U}

theorem evalAway_surjective (f : k[X]) (a : k) (h : f.eval a ≠ 0) :
    Function.Surjective (evalAway f a h).toRingHom := fun c =>
  ⟨algebraMap k _ c, (evalAway f a h).commutes c⟩

theorem evalAway_algebraMap_X (f : k[X]) (a : k) (h : f.eval a ≠ 0) :
    evalAway f a h (algebraMap k[X] (Localization.Away f) X) = a := by
  simp [evalAway]

/-- Distinct `a` give distinct rational points of the chart. -/
theorem Chart.pt_injective {U : Scheme.{u}} {p : U ⟶ Spec (.of k)} {f : k[X]} (c : Chart p f)
    {a a' : k} {h : f.eval a ≠ 0} {h' : f.eval a' ≠ 0} (e : c.pt a h = c.pt a' h') : a = a' := by
  have e1 : Spec.map (CommRingCat.ofHom (evalAway f a h).toRingHom) ≫ c.ι =
      Spec.map (CommRingCat.ofHom (evalAway f a' h').toRingHom) ≫ c.ι :=
    congrArg Subtype.val e
  haveI := c.isOpenImmersion
  have e2 := cancel_mono c.ι |>.mp e1
  have e3 : CommRingCat.ofHom (evalAway f a h).toRingHom =
      CommRingCat.ofHom (evalAway f a' h').toRingHom := Spec.map_injective e2
  have e4 : (evalAway f a h).toRingHom = (evalAway f a' h').toRingHom := congrArg CommRingCat.Hom.hom e3
  have e5 := congrArg (fun g : Localization.Away f →+* k => g (algebraMap k[X] _ X)) e4
  simpa [evalAway_algebraMap_X] using e5

/-- If the fibre of the Kummer ring at `a` is a field, the specialization kernel at `a` is torsion. -/
theorem specKerTorsion_of_fibre_field (D : JacobianDatum j π) (hJ : Group.FG (Sections D.J))
    (KR : KummerRing 2 D.J) (a : k) (h : D.f.eval a ≠ 0)
    (hfield : FibreIsField (A := Localization.Away D.f) (B := KR.B) (evalAway D.f a h).toRingHom) :
    SpecKerTorsion π (D.chart.pt a h).1 := by
  intro x hx
  set y : D.P0 := ⟨x, D.mem_of_trivial a h x hx⟩ with hy
  obtain ⟨n, hn, hpow⟩ := (KR.isOfFinOrder_of_vanishes D.J (by norm_num) hJ _
    (evalAway_surjective D.f a h) hfield _ (D.vanishes a h y hx)).exists_pow_eq_one
  have h1 : D.Φ (Multiplicative.ofAdd (n • y)) = 1 := by
    rw [ofAdd_nsmul, map_pow]; exact hpow
  obtain ⟨m, hm, hmx⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).mp (D.ker_torsion _ h1)
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m * n, Nat.mul_pos hm hn, by
    have : m • (n • (y : T.picardGroup)) = 0 := hmx
    rw [mul_nsmul']; simpa [hy] using this⟩

/-- **N3 (Néron's specialization theorem, Hilbert–Kummer route)**: for `k` finitely generated over `ℚ`
there are infinitely many rational points `u` of `U` at which the specialization kernel of
`Pic T → Pic T_u` is torsion. -/
theorem neron_specialization_hilbert [CharZero k] (hk : Algebra.EssFiniteType ℚ k)
    (h : Setting k U T j π) :
    {u : RatPt (j ≫ P1.toSpec k) | SpecKerTorsion π u.1}.Infinite := by
  classical
  haveI : Infinite k := Infinite.of_injective ((↑) : ℕ → k) Nat.cast_injective
  obtain ⟨D⟩ := exists_jacobianDatum h
  have hJ := lang_neron_sections_of_datum hk h D
  obtain ⟨KR⟩ := exists_kummerRing D.f D.f_ne_zero D.J hJ
  have hH := isHilbertian_of_essFiniteType k hk
  set S := {a : k | ∃ h : D.f.eval a ≠ 0,
    FibreIsField (A := Localization.Away D.f) (B := KR.B) (evalAway D.f a h).toRingHom} with hS
  have hinf : S.Infinite := hilbert_finite_etale hH D.f D.f_ne_zero KR.B
  haveI : Infinite S := hinf.to_subtype
  have key : ∀ a : S, ∃ h : D.f.eval a.1 ≠ 0, SpecKerTorsion π (D.chart.pt a.1 h).1 := by
    rintro ⟨a, ha, h0⟩
    exact ⟨ha, specKerTorsion_of_fibre_field D hJ KR a ha h0⟩
  choose hne hker using key
  refine Set.infinite_of_injective_forall_mem (f := fun a : S => D.chart.pt a.1 (hne a)) ?_ hker
  intro a a' e
  exact Subtype.ext (D.chart.pt_injective e)

end KLOS.Neron.Spec

end
