module

public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.Unramified.LocalStructure

set_option maxSynthPendingDepth 3

/-!
# Proofs of `card_homs_le_finrank` (KR-R1) and `algHom_eq_of_comp_eq` (KR-R2)
-/

@[expose] public noncomputable section

open TensorProduct

universe u

namespace KLOS.Neron.Spec.Proofs

variable {A : Type u} [CommRing A]

theorem card_homs_le_finrank [IsDomain A] (C : Type u) [CommRing C] [Algebra A C]
    [Module.Finite A C] [Algebra.Etale A C] (L : Type u) [Field L] (ψ : A →+* L) :
    Nat.card {ρ : C →+* L // ρ.comp (algebraMap A C) = ψ} ≤ Module.finrank A C := by
  classical
  let p : Ideal A := RingHom.ker ψ
  haveI : p.IsPrime := RingHom.ker_isPrime ψ
  let ι : p.ResidueField →+* L := Ideal.ResidueField.lift p ψ le_rfl (by
    intro a ha
    have : ψ a ≠ 0 := fun h => ha (RingHom.mem_ker.mpr h)
    exact this.isUnit)
  have hι : ∀ a, ι (algebraMap A p.ResidueField a) = ψ a := fun a =>
    Ideal.ResidueField.lift_algebraMap p ψ le_rfl _ a
  letI : Algebra p.ResidueField L := ι.toAlgebra
  letI : Algebra A L := ψ.toAlgebra
  haveI : IsScalarTower A p.ResidueField L := IsScalarTower.of_algebraMap_eq (fun a => (hι a).symm)
  let G : {ρ : C →+* L // ρ.comp (algebraMap A C) = ψ} → (C →ₐ[A] L) := fun ρ =>
    { ρ.1 with
      commutes' := fun a => by
        have := RingHom.congr_fun ρ.2 a
        exact this }
  let F : {ρ : C →+* L // ρ.comp (algebraMap A C) = ψ} →
      (p.ResidueField ⊗[A] C →ₐ[p.ResidueField] L) := fun ρ =>
    Algebra.TensorProduct.lift (Algebra.ofId p.ResidueField L) (G ρ)
      (fun _ _ => Commute.all _ _)
  have hF : Function.Injective F := by
    intro ρ ρ' h
    apply Subtype.ext
    ext c
    have := congrArg (fun f => f (1 ⊗ₜ[A] c)) h
    simpa [F, G] using this
  have h1 : Nat.card {ρ : C →+* L // ρ.comp (algebraMap A C) = ψ} ≤
      Nat.card (p.ResidueField ⊗[A] C →ₐ[p.ResidueField] L) :=
    Nat.card_le_card_of_injective F hF
  have h2 := card_algHom_le_finrank p.ResidueField (p.ResidueField ⊗[A] C) L
  have h3 := Ideal.finrank_fiber_eq_finrank (R := A) (M := C) p
  exact h1.trans (h2.trans h3.le)

theorem algHom_eq_of_comp_eq (C : Type u) [CommRing C] [Algebra A C] [Algebra.Etale A C]
    {B : Type u} [CommRing B] [IsDomain B] [Algebra A B] (f g : C →ₐ[A] B) (L : Type u) [Field L]
    (q : B →+* L) (h : q.comp f.toRingHom = q.comp g.toRingHom) : f = g := by
  obtain ⟨t, ht1, ht2⟩ := Algebra.FormallyUnramified.iff_exists_tensorProduct.mp
    (inferInstance : Algebra.FormallyUnramified A C)
  let φ : C ⊗[A] C →ₐ[A] B := Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)
  have hq : q (φ t) = 1 := by
    have key : ∀ x : C ⊗[A] C, q (φ x) = q (f (Algebra.TensorProduct.lmul' A x)) := by
      intro x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        have := congrArg (fun r => r b) h
        simp only [φ, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lmul'_apply_tmul, map_mul]
        have h' : q (g b) = q (f b) := this.symm
        rw [h']
      | add x y hx hy => simp [map_add, hx, hy]
    rw [key, ht2]; simp
  have hne : φ t ≠ 0 := fun h0 => by simp [h0] at hq
  ext s
  have h0 := congrArg φ (ht1 s)
  simp only [map_mul, map_sub, φ, Algebra.TensorProduct.lift_tmul, map_one, one_mul, mul_one,
    map_zero] at h0
  have : (g s - f s) * φ t = 0 := by simpa [φ] using h0
  rcases mul_eq_zero.mp this with h1 | h1
  · exact (sub_eq_zero.mp h1).symm
  · exact absurd h1 hne

end KLOS.Neron.Spec.Proofs

end
