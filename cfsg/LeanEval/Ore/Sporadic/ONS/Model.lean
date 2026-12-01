module

public import CFSG.Sporadic.ON.Chain
public import CFSG.Sporadic.ON.Lines
public import Certificates.Kernel.Sporadic.ONC.Chain
public import LeanEval.Ore.Basic

/-!
# O'Nan on 245520 vectors: the permutation model `Gp = ρ(J)`, relabelled so that the corpus chain base
`0, 2, 4` becomes `0, 1, 2` (the 3-cycle `π = (2 1 4)`), and the kernel letter tables.
-/

public section

namespace CFSG.LeanEval.Ore.ONS

open Equiv CFSG.Sporadic.ON CFSG.Sporadic.ON.Native Matrix CFSG.Sporadic.Th CFSG.Sporadic.Th.Native
  CFSG.Perm CFSG.Perm.Native CertificateChecks.KernelSpor.ONC

/-- relabelling: `0 ↦ 0`, `2 ↦ 1`, `4 ↦ 2`, `1 ↦ 4`. -/
@[expose] def pi (x : ℕ) : ℕ := if x = 2 then 1 else if x = 1 then 4 else if x = 4 then 2 else x

@[expose] def piInv (x : ℕ) : ℕ := if x = 1 then 2 else if x = 4 then 1 else if x = 2 then 4 else x

theorem pi_lt {x : ℕ} (hx : x < nPts) : pi x < nPts := by
  unfold pi; split_ifs <;> first | omega | (unfold nPts; omega)

theorem piInv_lt {x : ℕ} (hx : x < nPts) : piInv x < nPts := by
  unfold piInv; split_ifs <;> first | omega | (unfold nPts; omega)

theorem pi_piInv (x : ℕ) : pi (piInv x) = x := by
  unfold pi piInv; split_ifs <;> omega

theorem piInv_pi (x : ℕ) : piInv (pi x) = x := by
  unfold pi piInv; split_ifs <;> omega

@[expose] def piP : Perm (Fin nPts) where
  toFun x := ⟨pi x.1, pi_lt x.2⟩
  invFun x := ⟨piInv x.1, piInv_lt x.2⟩
  left_inv x := Fin.ext (piInv_pi x.1)
  right_inv x := Fin.ext (pi_piInv x.1)

@[expose] noncomputable def ρ0 : J →* Perm (Fin nPts) := MulAction.toPermHom J (Fin nPts)

theorem ρ0_val (g : J) (i : ℕ) (hi : i < nPts) : (ρ0 g ⟨i, hi⟩).val = idx nPts g i := by
  have : ρ0 g ⟨i, hi⟩ = g • (⟨i, hi⟩ : Fin nPts) := by simp [ρ0]
  rw [this, idx_of_lt g hi]

theorem ρ0_injective : Function.Injective ρ0 := by
  haveI : FaithfulSMul J (Fin nPts) := CFSG.Sporadic.ON.faithful
  exact MulAction.toPerm_injective

/-- the relabelled permutation model -/
@[expose] noncomputable def ρ : J →* Perm (Fin nPts) where
  toFun g := piP * ρ0 g * piP⁻¹
  map_one' := by simp
  map_mul' g h := by simp [mul_assoc]

theorem ρ_val (g : J) (x : ℕ) (hx : x < nPts) :
    (ρ g ⟨x, hx⟩).val = pi (idx nPts g (piInv x)) := by
  have h1 : (piP⁻¹ : Perm (Fin nPts)) ⟨x, hx⟩ = ⟨piInv x, piInv_lt hx⟩ := rfl
  show (piP (ρ0 g (piP⁻¹ ⟨x, hx⟩))).val = _
  rw [h1]
  show pi ((ρ0 g ⟨piInv x, piInv_lt hx⟩).val) = _
  rw [ρ0_val g _ (piInv_lt hx)]

theorem ρ_injective : Function.Injective ρ := by
  intro g h hgh
  apply ρ0_injective
  have : piP * ρ0 g * piP⁻¹ = piP * ρ0 h * piP⁻¹ := hgh
  simpa using this

@[expose] noncomputable def Gp : Subgroup (Perm (Fin nPts)) := ρ.range

theorem mem_Gp_iff (x : Perm (Fin nPts)) : x ∈ Gp ↔ ∃ g, ρ g = x := MonoidHom.mem_range

theorem ρ_mem_Gp (g : J) : ρ g ∈ Gp := MonoidHom.mem_range.2 ⟨g, rfl⟩

@[expose] noncomputable def JequivGp : J ≃* Gp := MonoidHom.ofInjective ρ_injective

theorem card_Gp : Nat.card Gp = 460815505920 := by
  rw [← card_J]
  exact Nat.card_congr (MonoidHom.ofInjective ρ_injective).symm.toEquiv

theorem ore_J_of_Gp (h : commutatorSet Gp = Set.univ) : commutatorSet J = Set.univ :=
  CFSG.LeanEval.Ore.commutatorSet_eq_univ_of_mulEquiv JequivGp h

theorem letters_eq : CFSG.Sporadic.ON.letters = CertificateChecks.KernelSpor.ONC.lettersT := rfl

/-- the relabelled letter tables -/
@[expose] noncomputable def LL (l x : ℕ) : ℕ := pi (LJ l (piInv x))

end CFSG.LeanEval.Ore.ONS
