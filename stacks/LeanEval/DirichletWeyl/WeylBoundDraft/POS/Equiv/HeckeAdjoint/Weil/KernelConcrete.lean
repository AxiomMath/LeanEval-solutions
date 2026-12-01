module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HeckeAdjoint.Weil.Kernel
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRectangularVectorCharacters
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRectangularVectorTranslation

set_option maxSynthPendingDepth 3

/-!
# EQ-T3: the concrete `QuadData` on the discriminant group `Residues M N`

`t = tPhase`, `s = sPhase`; the abstract Heisenberg machinery of `Kernel.lean` applies to
`S`, `T` of `TernaryThetaAffineSourceSpace`.
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS.Equiv.Weil.Heis
open TernaryThetaRectangularDiscriminant TernaryThetaRectangularCosetArithmetic
    TernaryThetaRectangularVectorPhase
open TernaryThetaRectangularVectorTranslation TernaryThetaRectangularVectorCharacters
open TernaryThetaCosetTranslation (e e_add e_int e_eq_of_integral_sub)

variable (M N : ℕ) [NeZero M] [NeZero N]

/-- Real quadratic form on integral lifts. -/
def Qr (v : Fin 3 → ℤ) : ℝ := (v 0 : ℝ) ^ 2 / (4 * (M : ℝ) ^ 2) + (v 1 : ℝ) * (v 2 : ℝ) / (N : ℝ)

/-- Real polar form on integral lifts. -/
def Pr (v w : Fin 3 → ℤ) : ℝ :=
  (v 0 : ℝ) * (w 0 : ℝ) / (2 * (M : ℝ) ^ 2) + ((v 1 : ℝ) * (w 2 : ℝ) + (v 2 : ℝ) * (w 1 : ℝ)) /
      (N : ℝ)

lemma tPhase_residue (v : Fin 3 → ℤ) : tPhase M N (residue M N v) = e (Qr M N v) := by
  rw [tPhase_formula]
  apply e_eq_of_integral_sub
  obtain ⟨m, hm⟩ := quadratic_residue_integral M N (representative M N (residue M N v)) v
    (residue_representative M N _)
  refine ⟨m, ?_⟩
  rw [TernaryThetaRectangularDual.quadratic_parameter,
      TernaryThetaRectangularDual.quadratic_parameter] at hm
  unfold Qr
  have := congrArg (fun x : ℚ => (x : ℝ)) hm
  push_cast at this
  exact this

lemma sPhase_eq_Pr (r s : Residues M N) :
    sPhase M N r s = e (Pr M N (representative M N r) (representative M N s)) := by
  rw [sPhase_formula]; rfl

lemma Qr_add (v w : Fin 3 → ℤ) : Qr M N (v + w) = Qr M N v + Qr M N w + Pr M N v w := by
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  simp only [Qr, Pr, Pi.add_apply, Int.cast_add]
  field_simp
  ring

lemma Qr_neg (v : Fin 3 → ℤ) : Qr M N (-v) = Qr M N v := by
  simp only [Qr, Pi.neg_apply, Int.cast_neg]
  ring

lemma e_pow (x : ℝ) (n : ℕ) : e x ^ n = e (n * x) := by
  unfold e
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- The concrete quadratic module `Residues M N`, with exponent `L` (`4M² ∣ L`, `N ∣ L`). -/
def quadData (L : ℕ) (hL1 : 4 * M ^ 2 ∣ L) (hL2 : N ∣ L) : QuadData (Residues M N) where
  t := tPhase M N
  s := sPhase M N
  L := L
  t_ne := fun r => by rw [tPhase_formula]; exact Complex.exp_ne_zero _
  s_add_left := fun r r' u => by
    simp only [sPhase_character, Prod.fst_add, Prod.snd_add, add_mul, AddChar.map_add_eq_mul]
    ring
  s_comm := fun r u => by
    simp only [sPhase_character]
    rw [mul_comm r.1 u.1, mul_comm r.2.1 u.2.2, mul_comm r.2.2 u.2.1]
    ring
  t_add := fun r u => by
    have hr := residue_representative M N r
    have hu := residue_representative M N u
    have hsum : r + u = residue M N (representative M N r + representative M N u) := by
      rw [map_add, hr, hu]
    rw [hsum, tPhase_residue, Qr_add, e_add, e_add, sPhase_eq_Pr, ← tPhase_residue,
        ← tPhase_residue, hr, hu]
  t_neg := fun r => by
    have hr := residue_representative M N r
    have : -r = residue M N (-representative M N r) := by rw [map_neg, hr]
    rw [this, tPhase_residue, Qr_neg, ← tPhase_residue, hr]
  t_pow := fun r => by
    rw [← residue_representative M N r, tPhase_residue, e_pow]
    obtain ⟨k1, hk1⟩ := hL1
    obtain ⟨k2, hk2⟩ := hL2
    set v := representative M N r
    have hM : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
    have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
    have : (L : ℝ) * Qr M N v = ((k1 * (v 0) ^ 2 + k2 * (v 1 * v 2) : ℤ) : ℝ) := by
      have h1 : (L : ℝ) = 4 * (M : ℝ) ^ 2 * k1 := by exact_mod_cast hk1
      have h2 : (L : ℝ) = N * k2 := by exact_mod_cast hk2
      unfold Qr
      push_cast
      rw [mul_add]
      congr 1
      · rw [h1]; field_simp
      · rw [h2]; field_simp
    rw [this, e_int]
  L_smul := fun x => by
    have h1 : (L : ZMod (2 * M ^ 2)) = 0 := by
      obtain ⟨k1, hk1⟩ := hL1
      exact (ZMod.natCast_eq_zero_iff L (2 * M ^ 2)).2 ⟨2 * k1, by rw [hk1]; ring⟩
    have h2 : (L : ZMod N) = 0 := (ZMod.natCast_eq_zero_iff L N).2 hL2
    ext
    · change L • x.1 = 0
      rw [nsmul_eq_mul, h1, zero_mul]
    · change L • x.2.1 = 0
      rw [nsmul_eq_mul, h2, zero_mul]
    · change L • x.2.2 = 0
      rw [nsmul_eq_mul, h2, zero_mul]

end DirichletWeylBound.POS.Equiv.Weil.Heis
