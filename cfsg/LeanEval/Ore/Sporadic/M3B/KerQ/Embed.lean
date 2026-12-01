module

public import LeanEval.Ore.Sporadic.M3B.KerQ.Aut
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# P11 (generic part): a 3-group of automorphisms of an abelian `p`-group (`p ≠ 3`) embeds in
`GL_r(p)`, `p^r ∣ |A|`.
-/

public section

namespace CFSG.LeanEval.Ore.M3B.KerQ

open scoped Pointwise

variable {A : Type*} [CommGroup A] [Finite A] (p : ℕ) [Fact p.Prime]

/-- the `p`-torsion `A[p]` -/
@[expose] def Tors : Subgroup A := (powMonoidHom p : A →* A).ker

theorem mem_Tors {a : A} : a ∈ Tors (A := A) p ↔ a ^ p = 1 := by
  simp [Tors, MonoidHom.mem_ker]

/-- `A[p]` as an additive group -/
abbrev TW : Type _ := Additive (Tors (A := A) p)

instance : Module (ZMod p) (TW (A := A) p) :=
  AddCommGroup.zmodModule (fun x => by
    apply Additive.toMul.injective
    apply Subtype.ext
    show ((Additive.toMul x : Tors (A := A) p) : A) ^ p = 1
    exact (mem_Tors (A := A) p).1 (Additive.toMul x).2)

theorem res_mem (σ : MulAut A) {a : A} (ha : a ∈ Tors (A := A) p) : σ a ∈ Tors (A := A) p := by
  rw [mem_Tors] at ha ⊢
  rw [← map_pow, ha, map_one]

/-- the action of an automorphism on `A[p]` -/
@[expose] def resAdd (σ : MulAut A) : TW (A := A) p →+ TW (A := A) p where
  toFun x := Additive.ofMul ⟨σ (Additive.toMul x : Tors (A := A) p), res_mem p σ (Additive.toMul x).2⟩
  map_zero' := by
    apply Additive.toMul.injective
    apply Subtype.ext
    simp
  map_add' x y := by
    apply Additive.toMul.injective
    apply Subtype.ext
    simp

theorem resAdd_mul (σ τ : MulAut A) (x : TW (A := A) p) :
    resAdd p (σ * τ) x = resAdd p σ (resAdd p τ x) := rfl

theorem resAdd_one (x : TW (A := A) p) : resAdd p (1 : MulAut A) x = x := rfl

@[expose] noncomputable def lin (σ : MulAut A) : Module.End (ZMod p) (TW (A := A) p) :=
  AddMonoidHom.toZModLinearMap p (resAdd p σ)

@[expose] noncomputable def linHom : MulAut A →* Module.End (ZMod p) (TW (A := A) p) where
  toFun := lin p
  map_one' := by ext x; rfl
  map_mul' σ τ := by ext x; rfl

theorem emb_dvd (hp3 : p ≠ 3) (hpg : ∀ a : A, ∃ k : ℕ, a ^ (p ^ k) = 1) (T : Subgroup (MulAut A))
    (hT : ∀ σ ∈ T, ∃ j : ℕ, σ ^ (3 ^ j) = 1) :
    ∃ r : ℕ, p ^ r ∣ Nat.card A ∧ Nat.card T ∣ ∏ i : Fin r, (p ^ r - p ^ (i : ℕ)) := by
  classical
  set r := Module.finrank (ZMod p) (TW (A := A) p) with hr
  let b : Module.Basis (Fin r) (ZMod p) (TW (A := A) p) := Module.finBasisOfFinrankEq _ _ rfl
  let toMat : Module.End (ZMod p) (TW (A := A) p) ≃ₐ[ZMod p] Matrix (Fin r) (Fin r) (ZMod p) :=
    LinearMap.toMatrixAlgEquiv b
  let ψ0 : MulAut A →* (Module.End (ZMod p) (TW (A := A) p))ˣ := (linHom p).toHomUnits
  let ψ1 : (Module.End (ZMod p) (TW (A := A) p))ˣ →* Matrix.GeneralLinearGroup (Fin r) (ZMod p) :=
    Units.map toMat.toAlgHom.toMonoidHom
  let ψ : T →* Matrix.GeneralLinearGroup (Fin r) (ZMod p) := (ψ1.comp ψ0).comp T.subtype
  have hψ1inj : Function.Injective ψ1 := Units.map_injective toMat.injective
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_one]
    intro σ hσ
    have h1 : ψ0 σ.1 = 1 := hψ1inj (by rw [map_one]; exact hσ)
    have h2 : lin p σ.1 = 1 := by
      have := congrArg Units.val h1
      have h' : linHom p σ.1 = 1 := by simpa [ψ0] using this
      exact h'
    obtain ⟨j, hj⟩ := hT σ.1 σ.2
    have hp : p.Prime := Fact.out
    have := aut_triv_of_torsion hp σ.1 (3 ^ j) hj
      (Nat.Coprime.pow_left _ ((Nat.coprime_primes Nat.prime_three hp).2 (Ne.symm hp3)))
      (fun a ha => by
        have hmem : a ∈ Tors (A := A) p := (mem_Tors p).2 ha
        have := LinearMap.congr_fun h2 (Additive.ofMul ⟨a, hmem⟩)
        have h3 := congrArg (fun x : TW (A := A) p => ((Additive.toMul x : Tors (A := A) p) : A)) this
        simpa [lin, resAdd] using h3) hpg
    exact Subtype.ext this
  refine ⟨r, ?_, ?_⟩
  · haveI : Fintype (TW (A := A) p) := Fintype.ofFinite _
    haveI : Fintype (ZMod p) := ZMod.fintype p
    have h1 : Nat.card (TW (A := A) p) = p ^ r := by
      rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
    have h2 : Nat.card (TW (A := A) p) = Nat.card (Tors (A := A) p) :=
      Nat.card_congr Additive.toMul
    rw [← h1, h2]
    exact Subgroup.card_subgroup_dvd_card _
  · haveI : Fintype (ZMod p) := ZMod.fintype p
    have := Subgroup.card_dvd_of_injective ψ hinj
    rw [Matrix.card_GL_field] at this
    simpa [ZMod.card] using this

end CFSG.LeanEval.Ore.M3B.KerQ
