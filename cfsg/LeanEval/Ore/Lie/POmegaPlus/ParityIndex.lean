module

public import LeanEval.Ore.Lie.POmegaPlus.ParityTau

/-!
# `ρ` is a homomorphism on `O⁺_{2n}(K)`, so `Ω` has even `rank C`
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix Module

variable {n : ℕ} {K : Type} [Field K]

theorem rho_eq_zero_of_n_zero (hn : n = 0) (g : GL (Fin n ⊕ Fin n) K) : rho g = 0 := by
  have h := Matrix.rank_le_height (toBlocks₂₁ (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K))
  unfold rho
  rw [show (toBlocks₂₁ (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)).rank = 0 by omega]
  simp

theorem rho_mul_of_left (x g : GL (Fin n ⊕ Fin n) K) (hx : x ∈ isoGrp (StatedQuadPlus n K))
    (hg : g ∈ isoGrp (StatedQuadPlus n K))
    (hl : ∀ g ∈ isoGrp (StatedQuadPlus n K), rho (x⁻¹ * g) = rho g) : rho (g * x) = rho g := by
  have hgx : g * x ∈ isoGrp (StatedQuadPlus n K) := (isoGrp (StatedQuadPlus n K)).mul_mem hg hx
  rw [← rho_inv _ hgx, _root_.mul_inv_rev, hl _ ((isoGrp (StatedQuadPlus n K)).inv_mem hg), rho_inv _ hg]

/-- Isometries `h` with `ρ (g h) = ρ g` for all isometries `g`. -/
@[expose] def invGrp (n : ℕ) (K : Type) [Field K] : Subgroup (GL (Fin n ⊕ Fin n) K) where
  carrier := {h | h ∈ isoGrp (StatedQuadPlus n K) ∧
    ∀ g ∈ isoGrp (StatedQuadPlus n K), rho (g * h) = rho g}
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨(isoGrp (StatedQuadPlus n K)).mul_mem ha hb, fun g hg => ?_⟩
    rw [← mul_assoc, hb' _ ((isoGrp (StatedQuadPlus n K)).mul_mem hg ha), ha' _ hg]
  one_mem' := ⟨(isoGrp (StatedQuadPlus n K)).one_mem, fun g _ => by simp⟩
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨(isoGrp (StatedQuadPlus n K)).inv_mem ha, fun g hg => ?_⟩
    have hg' : g * a⁻¹ ∈ isoGrp (StatedQuadPlus n K) :=
      (isoGrp (StatedQuadPlus n K)).mul_mem hg ((isoGrp (StatedQuadPlus n K)).inv_mem ha)
    have := ha' _ hg'
    rw [mul_assoc, inv_mul_cancel, mul_one] at this
    exact this.symm

theorem upGL_mem_invGrp {S : Matrix (Fin n) (Fin n) K} (hS : Alt S) : upGL S ∈ invGrp n K := by
  have hm := isoGrp_upGL hS
  refine ⟨hm, fun g hg => rho_mul_of_left _ _ hm hg fun g _ => ?_⟩
  rw [upGL_inv]; exact rho_up _ _

theorem lowGL_mem_invGrp {T : Matrix (Fin n) (Fin n) K} (hT : Alt T) : lowGL T ∈ invGrp n K := by
  have hm := isoGrp_lowGL hT
  refine ⟨hm, fun g hg => rho_mul_of_left _ _ hm hg fun g hg' => ?_⟩
  rw [lowGL_inv]; exact rho_low _ hT.neg' _ hg'

theorem levGL_mem_invGrp (P : GL (Fin n) K) : levGL P ∈ invGrp n K := by
  have hm := isoGrp_levGL (n := n) (K := K) P
  refine ⟨hm, fun g hg => rho_mul_of_left _ _ hm hg fun g _ => ?_⟩
  rw [levGL_inv]; exact rho_lev _ _

theorem mem_invGrp_of_rho_zero (g : GL (Fin n ⊕ Fin n) K) (hg : g ∈ isoGrp (StatedQuadPlus n K))
    (h0 : rho g = 0) : g ∈ invGrp n K := by
  have heven : Even (toBlocks₂₁ (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)).rank :=
    ZMod.natCast_eq_zero_iff_even.1 h0
  obtain ⟨S, hS, P, B, C, hB, hC, he, -⟩ := bigcell_of_even_rank g hg heven
  have hg_eq : g = (upGL S)⁻¹ * (lowGL C * levGL P * upGL B) * upGL S := by
    rw [← he]; group
  rw [hg_eq]
  exact (invGrp n K).mul_mem ((invGrp n K).mul_mem ((invGrp n K).inv_mem (upGL_mem_invGrp hS))
    ((invGrp n K).mul_mem ((invGrp n K).mul_mem (lowGL_mem_invGrp hC) (levGL_mem_invGrp P))
      (upGL_mem_invGrp hB))) (upGL_mem_invGrp hS)

theorem rho_mul (g h : GL (Fin n ⊕ Fin n) K) (hg : g ∈ isoGrp (StatedQuadPlus n K))
    (hh : h ∈ isoGrp (StatedQuadPlus n K)) : rho (g * h) = rho g + rho h := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · simp [rho_eq_zero_of_n_zero hn]
  have key : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases key (rho h) with h0 | h1
  · rw [h0, add_zero]
    exact (mem_invGrp_of_rho_zero h hh h0).2 g hg
  · let i0 : Fin n := ⟨0, hn⟩
    have hτ := tauGLP_mem (K := K) i0
    have hht : h * tauGLP K i0 ∈ isoGrp (StatedQuadPlus n K) := (isoGrp (StatedQuadPlus n K)).mul_mem hh hτ
    have hr : rho (h * tauGLP K i0) = 0 := by rw [rho_mul_tau i0 h hh, h1]; decide
    have e1 := (mem_invGrp_of_rho_zero _ hht hr).2 g hg
    have hgh : g * h ∈ isoGrp (StatedQuadPlus n K) := (isoGrp (StatedQuadPlus n K)).mul_mem hg hh
    have e2 := rho_mul_tau i0 (g * h) hgh
    rw [mul_assoc] at e2
    rw [e1] at e2
    rw [h1]
    revert e2
    generalize rho g = x; generalize rho (g * h) = y
    revert x y; decide

/-- `ρ = 0` on `Ω`: an element of `Ω = ⁅O,O⁆` has even `rank C`. -/
theorem omega_rankC_even (g : GL (Fin n ⊕ Fin n) K) (hg : g ∈ StatedOmega (StatedQuadPlus n K)) :
    Even (toBlocks₂₁ (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)).rank := by
  let N : Subgroup (GL (Fin n ⊕ Fin n) K) :=
    { carrier := {g | g ∈ isoGrp (StatedQuadPlus n K) ∧ rho g = 0}
      mul_mem' := by
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        exact ⟨(isoGrp (StatedQuadPlus n K)).mul_mem ha hb, by rw [rho_mul a b ha hb, ha', hb', add_zero]⟩
      one_mem' := ⟨(isoGrp (StatedQuadPlus n K)).one_mem, by
        unfold rho
        have : toBlocks₂₁ (((1 : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)) = 0 := by
          ext i j; simp [toBlocks₂₁]
        rw [this]; simp⟩
      inv_mem' := by
        rintro a ⟨ha, ha'⟩
        exact ⟨(isoGrp (StatedQuadPlus n K)).inv_mem ha, by rw [rho_inv a ha, ha']⟩ }
  have hle : StatedOmega (StatedQuadPlus n K) ≤ N := by
    rw [statedOmega_eq]
    refine Subgroup.commutator_le.2 fun a ha b hb => ?_
    have hai0 := (isoGrp (StatedQuadPlus n K)).inv_mem ha
    have hbi0 := (isoGrp (StatedQuadPlus n K)).inv_mem hb
    refine ⟨(isoGrp (StatedQuadPlus n K)).mul_mem ((isoGrp (StatedQuadPlus n K)).mul_mem
      ((isoGrp (StatedQuadPlus n K)).mul_mem ha hb) hai0) hbi0, ?_⟩
    · have hai := (isoGrp (StatedQuadPlus n K)).inv_mem ha
      have hbi := (isoGrp (StatedQuadPlus n K)).inv_mem hb
      have hab := (isoGrp (StatedQuadPlus n K)).mul_mem ha hb
      have habi := (isoGrp (StatedQuadPlus n K)).mul_mem hab hai
      rw [commutatorElement_def, rho_mul _ _ habi hbi, rho_mul _ _ hab hai, rho_mul _ _ ha hb,
        rho_inv a ha, rho_inv b hb]
      generalize rho a = x; generalize rho b = y
      revert x y; decide
  exact ZMod.natCast_eq_zero_iff_even.1 (hle hg).2

end CFSG.LeanEval.Ore
