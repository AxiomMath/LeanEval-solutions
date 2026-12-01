module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2a.Reduce
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2a.StableQuad
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2a.FormInv
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2a.FormInvIsom

/-!
# O2a: isometry orbits of the `GL`-conjugates of a fixed centre `Z₀`

Blueprint node: O2a of `BLUEPRINT-MSForms.md` §3 (`ctr2a_class_sesq`, `ctr2a_class_quad`, feeding
`ctr2a_orbits_sesq`, `ctr2a_orbits_quad` in `Orbit2a.lean`).  Fix a commutative reduced
`Z₀ = ∏ F_i`, `V ≅ ⊕ F_i^{m_i}`.  A conjugate
`C = h Z₀ h⁻¹` that is the centre of the commutant of a semisimple group of isometries of `B` is
stable under the adjoint involution `*` of `B` (`B(Xu,v) = B(u,X*v)`, which preserves the
commutant of an isometry group and its centre; `commCenter_isStarStable`).  Transporting `B` by `h`,
`G`-orbits of such `C` correspond to orbits of `N_GL(Z₀)` on forms `B'` for which `Z₀` is
`*`-stable.  `*` is an involutive algebra automorphism of `Z₀` (permuting the `F_i`; trivial or the
order-2 automorphism on a fixed `F_i`); for a pair `i ≠ π i` the pieces `V_i, V_{πi}` are totally
isotropic and `B` is a perfect pairing between them (unique up to `C_GL(Z₀)`); for a fixed `i`,
`B|V_i = Tr∘h_i` with `h_i` an `F_i`-form (hermitian, or alternating/symmetric) — at most 2
classes (`FormsWitt.hermitian_equiv, alternating_equiv, quadratic_two_classes`; in the quadratic
kind with `char = 2`, `witt_extension_quad_char_two`).  Altogether `≤ 8^n` orbits
(`exists_formClassReps`, `ctr2a_class_sesq`).

## References

* M. Aschbacher, *On the maximal subgroups of the finite classical groups*, Invent. Math. 76
  (1984); P. Kleidman, M. Liebeck, *The subgroup structure of the finite classical groups*,
  Chapter 4.
* N. Nikolov, D. Segal, *On finitely generated profinite groups, I*, Ann. of Math. 165 (2007).
* Classification of forms over finite fields: C. T. C. Wall (1963); Witt's extension theorem
  (team 27 `FormsWitt.lean`).
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K] [Fintype K]

/-- Centres of commutants of semisimple groups of isometries are stable under the adjoint
involution.  Via `exists_adjoint_commCenter`: the adjoint exists by nondegeneracy; `X*` commutes with `H` (isometries)
and, using `X**=X` (reflexivity of `B`), with `commutant H`, so lies in the centre. -/
theorem commCenter_isStarStable {σ : K →+* K} {B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K}
    (hB : IsAltOrHerm σ B) (hnd : KeyThm.T1.ClassNum.NondegOn B ⊤)
    {H : Subgroup (GL ι K)} (hH : H ≤ isomGL B) : IsStarStable B (commCenter H) := by
  obtain ⟨ε, hs⟩ := hB.symmData
  have hσ : Function.Bijective σ := Finite.injective_iff_bijective.1 σ.injective
  intro X hX
  exact exists_adjoint_commCenter hs hnd hσ hH hX

/-- **Form classes for a fixed centre type.**  Given a fixed commutative reduced `Z₀`, there is a set
`P` of at most `8^n` elements of `GL ι K` such that every `h` for which `h Z₀ h⁻¹` is
adjoint-stable can be written `h = g * k * m` with `g` an isometry of `B`, `k ∈ P` and `m ∈
N_GL(Z₀)`.  The proof assigns to `h` the type invariant `formInv B (h Z₀ h⁻¹)`
(`exists_formInvSet`: `≤ 8^n` values) and uses that equal invariants give isometry-conjugate
algebras (`exists_isom_of_formInv_eq`). -/
theorem exists_formClassReps {σ : K →+* K} {B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K}
    (hB : IsAltOrHerm σ B) (hnd : KeyThm.T1.ClassNum.NondegOn B ⊤)
    {Z₀ : Subalgebra K (Matrix ι ι K)} (hZ₀ : IsRedComm Z₀) :
    ∃ P : Set (GL ι K), Nat.card P ≤ 8 ^ Fintype.card ι ∧
      ∀ (h : GL ι K) (C : Subalgebra K (Matrix ι ι K)),
        (C : Set (Matrix ι ι K)) = conjSet h Z₀ → IsStarStable B C →
        ∃ k ∈ P, ∃ g ∈ isomGL B, ∃ m : GL ι K,
          (Z₀ : Set (Matrix ι ι K)) = conjSet m Z₀ ∧ h = g * k * m := by
  classical
  choose Cof hCof using fun h : GL ι K => exists_subalgebra_conjSet h Z₀
  obtain ⟨T, hT, hTmem⟩ := exists_formInvSet B hZ₀
  let S : Set (GL ι K) := {h | IsStarStable B (Cof h)}
  let rep : Multiset (ℕ × ℕ × ℕ) → GL ι K := fun t =>
    if ht : ∃ h ∈ S, formInv B (Cof h) = t then ht.choose else 1
  refine ⟨rep '' (T : Set _), ?_, ?_⟩
  · refine le_trans ?_ hT
    rw [Nat.card_coe_set_eq]
    exact (Set.ncard_image_le (Finset.finite_toSet T)).trans (by rw [Set.ncard_coe_finset])
  · intro h C hC hs
    have hCe : C = Cof h := SetLike.coe_injective (hC.trans (hCof h).symm)
    rw [hCe] at hs
    have hex : ∃ h' ∈ S, formInv B (Cof h') = formInv B (Cof h) := ⟨h, hs, rfl⟩
    have hrep : rep (formInv B (Cof h)) ∈ S ∧
        formInv B (Cof (rep (formInv B (Cof h)))) = formInv B (Cof h) := by
      simp only [rep, dif_pos hex]; exact hex.choose_spec
    refine ⟨rep (formInv B (Cof h)), ⟨_, hTmem h _ (hCof h), rfl⟩, ?_⟩
    obtain ⟨hk, hkinv⟩ := hrep
    set k := rep (formInv B (Cof h))
    have hR1 : IsRedComm (Cof k) := IsRedComm.of_conj hZ₀ (hCof k)
    have hR2 : IsRedComm (Cof h) := IsRedComm.of_conj hZ₀ (hCof h)
    obtain ⟨g, hg, hgC⟩ := exists_isom_of_formInv_eq hB hnd hR1 hR2 hk hs hkinv
    refine ⟨g, hg, (g * k)⁻¹ * h, ?_, by simp [mul_assoc]⟩
    have h1 : conjSet (g * k) (Z₀ : Set (Matrix ι ι K)) = conjSet h Z₀ := by
      rw [conjSet_mul, ← hCof k, hgC, hCof h]
    calc (Z₀ : Set (Matrix ι ι K)) = conjSet ((g * k)⁻¹ * (g * k)) Z₀ := by
          rw [inv_mul_cancel, conjSet_one]
      _ = conjSet ((g * k)⁻¹ * h) Z₀ := by
          rw [conjSet_mul, h1, ← conjSet_mul]
/-- **O2a for a fixed `GL`-class, sesquilinear kind.** -/
theorem ctr2a_class_sesq {σ : K →+* K} {B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K}
    (hB : IsAltOrHerm σ B) (hnd : KeyThm.T1.ClassNum.NondegOn B ⊤)
    {Z₀ : Subalgebra K (Matrix ι ι K)} (hZ₀ : IsRedComm Z₀) :
    AlgOrbitBound (isomGL B) {C ∈ ctr2a (isomGL B) | GLConj Z₀ C} (8 ^ Fintype.card ι) := by
  classical
  obtain ⟨P, hP, hcl⟩ := exists_formClassReps hB hnd hZ₀
  let f : P → Subalgebra K (Matrix ι ι K) := fun k =>
    if hk : ∃ C' : Subalgebra K (Matrix ι ι K), (C' : Set (Matrix ι ι K)) = conjSet k.1 Z₀
    then hk.choose else ⊥
  refine ⟨Set.range f, ?_, ?_⟩
  · refine le_trans ?_ hP
    rw [Nat.card_coe_set_eq]
    haveI : Finite P := Finite.of_injective (fun k : P => k.1) Subtype.val_injective
    have := Set.ncard_image_le (f := f) (Set.toFinite (Set.univ : Set P))
    rw [← Set.image_univ] 
    refine this.trans ?_
    rw [Set.ncard_univ]
  · rintro C ⟨⟨H, hH, -, -, rfl⟩, h, hh⟩
    obtain ⟨k, hk, g, hg, m, hm, hgkm⟩ :=
      hcl h _ hh (commCenter_isStarStable hB hnd hH)
    refine ⟨f ⟨k, hk⟩, ⟨_, rfl⟩, g, hg, ?_⟩
    have hex := exists_subalgebra_conjSet k Z₀
    have hfk : (f ⟨k, hk⟩ : Set (Matrix ι ι K)) = conjSet k Z₀ := by
      simp only [f, dif_pos hex]; exact hex.choose_spec
    rw [hfk, hh, hgkm, conjSet_mul, conjSet_mul, ← hm]
    rfl

/-- **O2a for a fixed `GL`-class, quadratic kind.** -/
theorem ctr2a_class_quad (Q : QuadraticForm K (ι → K))
    (hnd : (QuadraticMap.polarBilin Q).Nondegenerate)
    {Z₀ : Subalgebra K (Matrix ι ι K)} (hZ₀ : IsRedComm Z₀) :
    AlgOrbitBound (isomQ Q) {C ∈ ctr2a (isomQ Q) | GLConj Z₀ C} (8 ^ Fintype.card ι) :=
  quad_stable_orbits Q hnd hZ₀

end NikolovSegal.MS.Forms
