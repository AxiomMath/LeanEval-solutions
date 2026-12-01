module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhNearLogPhase
public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseGeometry

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SinhNearLogPhaseIdentity
open Complex Real Set ProductMellin
open SinhNearLogPhase
open scoped ContDiff

/-- The exact five real coefficients at a fixed spatial integration point. -/
def coefficients (s R c : ℝ) (m : Fin 3→ℝ) (u : Space 3) : Fin 5→ℝ :=
  ![m 0*u 0,m 1*u 1,m 2*u 2,s*R*TriplePhaseGeometry.height u,c]

def frequency (m : Fin 3→ℝ) (z : Space 4) : Fin 3→ℝ :=
  fun i=>m i*Real.exp (-z i.castSucc+z 3)

def cubic (c : ℝ) (z : Space 4) : ℂ :=
  Complex.exp (I*((2*Real.pi*c*Real.exp (-z 0-z 1-z 2+z 3):ℝ):ℂ))

/-- The compact completed sinh chart is exactly the original cubic-compensated spatial
phase, with its actual moving X and normalized frequencies. -/
lemma original {X R : ℝ} (hX : X≠0) (hR : R≠0) (s c : ℝ) (m : Fin 3→ℝ)
    (u : Space 3) (p : Chart) :
    cubic c p.1*Complex.exp (I*((2*Real.pi*TriplePhaseGeometry.phase
      (s*(X*Real.exp (p.1 3)*Real.sinh ((R/(X*Real.exp (p.1 3)))*p.2)))
      (frequency m p.1) u:ℝ):ℂ))=
      wave 1 (R/X) (coefficients s R c m u) p := by
  rw [cubic,←Complex.exp_add,wave]
  congr 1
  rw [SinhNearLogPhase.sinh_identity hX hR p]
  simp only [geometry,coefficients,TriplePhaseGeometry.phase,frequency,Fin.sum_univ_three]
  push_cast
  ring

lemma wave_div {P : ℝ} (hP : P≠0) (r : ℝ) (a : Fin 5→ℝ) :
    wave P r (fun i=>a i/P)=wave 1 r a := by
  funext p
  unfold wave geometry
  congr 2
  simp only [Fin.sum_univ_three]
  field_simp

/-- Every actual coefficient vector has polynomial phase jets, using its true coefficient
bound. The nonlinear original phase is preserved, including its r=0 completion. -/
theorem exists_bound {K : Set (Space 4)} (hK : IsCompact K) (B : ℝ) (N : ℕ) :
    ∃C : ℝ,0<C ∧ ∀P r : ℝ,0<P → r∈Icc 0 B → ∀a : Fin 5→ℝ,(∀i,|a i|≤P) →
      ∀n≤N,∀p∈K×ˢIcc (-2:ℝ) 2,
      ‖iteratedFDeriv ℝ n (wave 1 r a) p‖≤C*(1+P)^n := by
  obtain ⟨C,hC,hb⟩ := SinhNearLogPhase.exists_bound hK B N
  refine ⟨C,hC,?_⟩
  intro P r hP hr a ha n hn p hp
  have hab : (fun i=>a i/P)∈Icc (fun _ : Fin 5=>-1) (fun _=>1) := by
    have hh (i : Fin 5) : |a i/P|≤1 := by
      rw [abs_div,abs_of_pos hP]
      exact (div_le_one hP).mpr (ha i)
    exact ⟨fun i=>(abs_le.mp (hh i)).1,fun i=>(abs_le.mp (hh i)).2⟩
  have hh := hb P r hP.le hr (fun i=>a i/P) hab n hn p hp
  rwa [wave_div hP.ne'] at hh
end DirichletWeylBound.SinhNearLogPhaseIdentity
