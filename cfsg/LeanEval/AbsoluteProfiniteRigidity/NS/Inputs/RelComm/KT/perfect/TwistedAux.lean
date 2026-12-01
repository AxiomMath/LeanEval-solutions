module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.Interface
public import Mathlib.GroupTheory.Index

/-! # Auxiliary lemmas for the reduction of `twisted_dense` to `S^I`: fibre counting and
quasirandomness of quotients of products. -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u

open KeyThm

/-- Fibres of a surjective homomorphism of finite groups have size `|ker|`. -/
theorem card_fiber_eq {A B : Type*} [Group A] [Group B] [Finite A] (f : A →* B)
    (b : B) (hb : b ∈ f.range) : Nat.card {a // f a = b} = Nat.card f.ker := by
  obtain ⟨a0, rfl⟩ := hb
  refine Nat.card_congr
    { toFun := fun a => ⟨a0⁻¹ * a.1, by simp [MonoidHom.mem_ker, a.2]⟩
      invFun := fun k => ⟨a0 * k.1, by simpa using congrArg (f a0 * ·) (MonoidHom.mem_ker.mp k.2)⟩
      left_inv := fun a => by ext; simp
      right_inv := fun k => by ext; simp }

/-- Preimage count for a surjective homomorphism. -/
theorem card_preimage_eq {A B : Type*} [Group A] [Group B] [Finite A] (f : A →* B)
    (hf : Function.Surjective f) (W : Set B) :
    Nat.card (f ⁻¹' W) = Nat.card W * Nat.card f.ker := by
  classical
  haveI : Finite B := Finite.of_surjective f hf
  haveI : Fintype W := Fintype.ofFinite W
  have e : (f ⁻¹' W) ≃ Σ w : W, {a // f a = w} :=
    { toFun := fun a => ⟨⟨f a.1, a.2⟩, ⟨a.1, rfl⟩⟩
      invFun := fun p => ⟨p.2.1, by have := p.2.2; rw [Set.mem_preimage, this]; exact p.1.2⟩
      left_inv := fun a => rfl
      right_inv := fun p => by
        obtain ⟨⟨w, hw⟩, a, ha⟩ := p
        dsimp only at ha
        subst ha; rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  have : ∀ w : W, Nat.card {a // f a = w} = Nat.card f.ker := fun w => card_fiber_eq f w (hf w)
  simp [this, Nat.card_eq_fintype_card]

/-- Surjective images of products of `m`-quasirandom groups are `m`-quasirandom. -/
theorem isQuasirandom_of_surj_pi {S : Type u} [Group S] {I : Type*} [Fintype I] [DecidableEq I]
    {H : Type*} [Group H] {m : ℕ} (hS : IsQuasirandom S m) (f : (I → S) →* H)
    (hf : Function.Surjective f) : IsQuasirandom H m := by
  intro n hn ρ
  have h2 : ρ.comp f = 1 := by
    refine MonoidHom.pi_ext fun i x => ?_
    have := DFunLike.congr_fun (hS n hn (ρ.comp (f.comp (MonoidHom.mulSingle (fun _ : I => S) i)))) x
    simpa using this
  refine MonoidHom.ext fun h => ?_
  obtain ⟨x, rfl⟩ := hf h
  simpa using DFunLike.congr_fun h2 x

end NikolovSegal.RelComm
