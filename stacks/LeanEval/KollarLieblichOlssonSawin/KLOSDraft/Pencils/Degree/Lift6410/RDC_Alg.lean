module

public import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Jacobson.Ring

set_option maxSynthPendingDepth 3

/-!
# Infinitely many maximal ideals of bounded residue degree

A finitely generated `k`-domain `A` over an infinite field `k` which is not a field has infinitely
many maximal ideals `m` with `[A/m : k]` bounded (Noether normalization and lying over).
-/

@[expose] public noncomputable section

namespace KLOS.Lift6410.RDG

theorem exists_bounded_maximal_ideals (k : Type*) [Field k] [Infinite k] (A : Type*)
    [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] (hA : ¬ IsField A) :
    ∃ E : ℕ, {m : Ideal A | m.IsMaximal ∧ Module.finrank k (A ⧸ m) ≤ E}.Infinite := by
  classical
  obtain ⟨s, g, hginj, hgfin⟩ := exists_finite_inj_algHom_of_fg k A
  letI : Algebra (MvPolynomial (Fin s) k) A := g.toRingHom.toAlgebra
  haveI : IsScalarTower k (MvPolynomial (Fin s) k) A :=
    IsScalarTower.of_algebraMap_eq fun c => by
      change algebraMap k A c = g (MvPolynomial.C c)
      simp
  haveI : Module.Finite (MvPolynomial (Fin s) k) A := hgfin
  haveI : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := Algebra.IsIntegral.of_finite _ _
  have hs : 0 < s := by
    by_contra h
    have hs0 : s = 0 := by omega
    subst hs0
    haveI : Module.Finite k (MvPolynomial (Fin 0) k) :=
      Module.Finite.equiv (MvPolynomial.isEmptyAlgEquiv k (Fin 0)).symm.toLinearEquiv
    haveI : Module.Finite k A := Module.Finite.trans (MvPolynomial (Fin 0) k) A
    haveI : Algebra.IsIntegral k A := Algebra.IsIntegral.of_finite k A
    exact hA (isField_of_isIntegral_of_isField' (R := k) (S := A) (Field.toIsField k))
  obtain i0 : Fin s := ⟨0, hs⟩
  let ev : k → MvPolynomial (Fin s) k →ₐ[k] k := fun a => MvPolynomial.aeval (fun i => if i = i0 then a else 0)
  have hev : ∀ a (c : k), ev a (MvPolynomial.C c) = c := fun a c => (MvPolynomial.aeval_C _ _).trans (Algebra.algebraMap_self_apply c)
  have hevsurj : ∀ a, Function.Surjective (ev a) := fun a c => ⟨MvPolynomial.C c, hev a c⟩
  have hmax : ∀ a, (RingHom.ker (ev a)).IsMaximal := fun a =>
    RingHom.ker_isMaximal_of_surjective _ (hevsurj a)
  have hover : ∀ a, ∃ m : Ideal A, m.IsMaximal ∧ m.comap g.toRingHom = RingHom.ker (ev a) := by
    intro a
    haveI := hmax a
    refine Ideal.exists_ideal_over_maximal_of_isIntegral (RingHom.ker (ev a)) ?_
    intro p hp
    have h0 : g p = 0 := hp
    have : p = 0 := hginj (h0.trans (map_zero g).symm)
    simp [this]
  choose m hm hcomap using hover
  have hinj : Function.Injective m := by
    intro a b hab
    have h1 : (MvPolynomial.X i0 - MvPolynomial.C a : MvPolynomial (Fin s) k) ∈
        RingHom.ker (ev a) := by
      simp [ev, RingHom.mem_ker, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
    rw [← hcomap a, hab, hcomap b] at h1
    have h2 : ev b (MvPolynomial.X i0 - MvPolynomial.C a) = 0 := h1
    simp [ev, MvPolynomial.aeval_X, MvPolynomial.aeval_C] at h2
    exact (sub_eq_zero.mp h2).symm
  obtain ⟨S, hS⟩ := (Module.Finite.fg_top (R := MvPolynomial (Fin s) k) (M := A))
  refine ⟨S.card, Set.infinite_of_injective_forall_mem hinj fun a => ⟨hm a, ?_⟩⟩
  let q : A →ₐ[k] A ⧸ m a := Ideal.Quotient.mkₐ k (m a)
  have hqg : ∀ p : MvPolynomial (Fin s) k, q (g p) = algebraMap k (A ⧸ m a) (ev a p) := by
    intro p
    have hp : p - MvPolynomial.C (ev a p) ∈ RingHom.ker (ev a) := by
      simp [RingHom.mem_ker, hev]
    rw [← hcomap a] at hp
    have : g (p - MvPolynomial.C (ev a p)) ∈ m a := hp
    have hgC : g (MvPolynomial.C (ev a p)) = algebraMap k A (ev a p) := by
      rw [← MvPolynomial.algebraMap_eq]; exact g.commutes _
    rw [map_sub, hgC] at this
    have h3 : q (g p) = q (algebraMap k A (ev a p)) := Ideal.Quotient.eq.mpr this
    rw [h3, AlgHom.commutes]
  have hspan : Submodule.span k ((S.image q : Finset (A ⧸ m a)) : Set (A ⧸ m a)) = ⊤ := by
    rw [eq_top_iff]
    rintro y -
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hx : x ∈ Submodule.span (MvPolynomial (Fin s) k) (S : Set A) := hS ▸ Submodule.mem_top
    change q x ∈ _
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (by simpa using ⟨x, hx, rfl⟩)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul p x _ hx =>
      have : p • x = g p * x := rfl
      rw [this, map_mul, hqg, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ hx
  calc Module.finrank k (A ⧸ m a)
      = Module.finrank k (Submodule.span k ((S.image q : Finset (A ⧸ m a)) : Set (A ⧸ m a))) := by
        rw [hspan, finrank_top]
    _ ≤ (S.image q).card := finrank_span_finset_le_card _
    _ ≤ S.card := Finset.card_image_le

end KLOS.Lift6410.RDG

end
