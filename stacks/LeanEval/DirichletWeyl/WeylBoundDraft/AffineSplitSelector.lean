module
public import LeanEval.DirichletWeyl.WeylBoundDraft.IntegralSplitParity
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaLattice

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.AffineSplitSelector
open Matrix CongruenceSubgroup TernaryTraceZero
open scoped MatrixGroups

/-- A genuine finite affine congruence condition on the original level lattice. -/
def selected (N : ℕ) (v : Fin 3→ℤ) : Prop :=
  (2:ℤ)∣v 1 ∧ (2*(N:ℤ))∣v 2 ∧ (2*(N:ℤ))∣(v 0-1)

instance selectedDecidable (N : ℕ) (v : Fin 3→ℤ) : Decidable (selected N v) :=
  inferInstanceAs (Decidable ((2:ℤ)∣v 1 ∧ (2*(N:ℤ))∣v 2 ∧ (2*(N:ℤ))∣(v 0-1)))

lemma parity (N : ℕ) (v : Fin 3→ℤ) (hv : selected N v) : IntegralSplitParity.selected v :=
  ⟨hv.1,(dvd_mul_right (2:ℤ) (N:ℤ)).trans hv.2.1⟩

lemma diagonal (N : ℕ) : selected N ![1,0,0] := by simp [selected]

lemma conjugate (N : ℕ) (g : Gamma0 N) (v : Fin 3→ℤ) (hv : selected N v) :
    selected N (TernaryTraceZero.conjugate g.val v) := by
  have hp := IntegralSplitParity.selected_conjugate g.val v (parity N v hv)
  obtain ⟨B,hB⟩ := hv.1
  obtain ⟨C,hC⟩ := hv.2.1
  obtain ⟨A,hA⟩ := hv.2.2
  obtain ⟨k,hk⟩ := TernaryThetaLattice.lower_dvd g
  have hd : g.val 0 0*g.val 1 1-g.val 0 1*g.val 1 0=1 := by
    simpa only [Matrix.det_fin_two] using g.val.property
  refine ⟨hp.1,⟨g.val 1 1^2*C+k*g.val 1 1*v 0-(N:ℤ)*k^2*B,?_⟩,
    ⟨A+g.val 0 1*k*v 0+C*g.val 0 1*g.val 1 1-B*g.val 0 0*k,?_⟩⟩
  · change g.val 1 1^2*v 2+2*g.val 1 0*g.val 1 1*v 0-g.val 1 0^2*v 1=_
    rw [hk,hC,hB]
    ring
  · have he : TernaryTraceZero.conjugate g.val v 0-1=
        (v 0-1)+2*g.val 0 1*g.val 1 0*v 0+v 2*g.val 0 1*g.val 1 1-v 1*g.val 0 0*g.val 1 0 := by
      simp only [TernaryTraceZero.conjugate,Matrix.cons_val_zero]
      linear_combination v 0*hd
    rw [he,hA,hk,hB,hC]
    ring

lemma conjugate_iff (N : ℕ) (g : Gamma0 N) (v : Fin 3→ℤ) :
    selected N (TernaryTraceZero.conjugate g.val v) ↔ selected N v := by
  constructor
  · intro h
    have hi := conjugate N g⁻¹ (TernaryTraceZero.conjugate g.val v) h
    change selected N (TernaryTraceZero.conjugate g.val⁻¹ (TernaryTraceZero.conjugate g.val v)) at hi
    rwa [←conjugate_mul,inv_mul_cancel,conjugate_one] at hi
  · exact conjugate N g v

/-- Both congruences force the actual integral conjugator into Gamma0, at every level. -/
lemma diagonal_conjugate_iff (N : ℕ) (g : SL(2,ℤ)) :
    selected N (TernaryTraceZero.conjugate g ![1,0,0]) ↔ g∈Gamma0 N := by
  constructor
  · intro hs
    obtain ⟨C,hC⟩ := hs.2.1
    obtain ⟨A,hA⟩ := hs.2.2
    have hd : g 0 0*g 1 1-g 0 1*g 1 0=1 := by simpa only [Matrix.det_fin_two] using g.property
    have hC' : g 1 0*g 1 1=(N:ℤ)*C := by
      change g 1 1^2*0+2*g 1 0*g 1 1*1-g 1 0^2*0=2*(N:ℤ)*C at hC
      nlinarith [hC]
    have hA' : g 0 1*g 1 0=(N:ℤ)*A := by
      change ((g 0 0*g 1 1+g 0 1*g 1 0)*1+g 0 1*g 1 1*0-g 0 0*g 1 0*0)-1=2*(N:ℤ)*A at hA
      nlinarith [hA,hd]
    apply Gamma0_mem.mpr
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (g 1 0) N).mpr
    refine ⟨g 0 0*C-g 1 0*A,?_⟩
    linear_combination -g 1 0*hd+g 0 0*hC'-g 1 0*hA'
  · intro hg
    exact conjugate N ⟨g,hg⟩ _ (diagonal N)

/-- Exact integral Gamma0 orbit, rather than an assumed local support classification. -/
lemma selected_iff_orbit (N : ℕ) (v : Fin 3→ℤ) (hv : quadratic v=1) :
    selected N v ↔ ∃g : Gamma0 N,TernaryTraceZero.conjugate g.val ![1,0,0]=v := by
  constructor
  · intro hs
    obtain ⟨g,hg⟩ := (IntegralSplitParity.selected_iff_diagonal v hv).mp (parity N v hs)
    refine ⟨⟨g,(diagonal_conjugate_iff N g).mp ?_⟩,hg⟩
    rwa [hg]
  · rintro ⟨g,rfl⟩
    exact conjugate N g _ (diagonal N)

end DirichletWeylBound.AffineSplitSelector
