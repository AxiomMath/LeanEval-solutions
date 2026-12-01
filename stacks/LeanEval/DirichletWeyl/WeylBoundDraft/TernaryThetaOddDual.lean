module
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaPolar

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.TernaryThetaOddDual
open TernaryTraceZero TernaryThetaPolar

/-- The actual auxiliary index-three source lattice in rational coordinates. -/
def embed (N : ℕ) (w : Fin 3 → ℚ) : Fin 3 → ℚ := ![3*w 0,w 1,(N:ℚ)*w 2]

/-- Integrality against every actual auxiliary index-three integral level-N matrix. -/
def IsDual (N : ℕ) (x : Fin 3→ℚ) : Prop :=
  ∀v : Fin 3→ℤ,∃m : ℤ,polar x (embed N (fun i => (v i:ℚ)))=(m:ℚ)

/-- Coordinates of the genuine dual: [[r/6,s/N],[t,-r/6]]. -/
def parameter (N : ℕ) (v : Fin 3→ℤ) : Fin 3→ℚ := ![(v 0:ℚ)/6,(v 1:ℚ)/(N:ℚ),(v 2:ℚ)]

lemma matrix_parameter (N : ℕ) (v : Fin 3→ℤ) :
    matrix (parameter N v)=!![(v 0:ℚ)/6,(v 1:ℚ)/(N:ℚ);(v 2:ℚ),-(v 0:ℚ)/6] := by
  simp [matrix,parameter]
  ring

lemma pairing_parameter (N : ℕ) [NeZero N] (v w : Fin 3→ℤ) :
    polar (parameter N v) (embed N (fun i => (w i:ℚ)))=
      ((v 0*w 0+v 1*w 2+v 2*w 1:ℤ):ℚ) := by
  have hN : (N:ℚ)≠0 := by exact_mod_cast NeZero.ne N
  simp [polar,parameter,embed]
  field_simp
  ring

lemma parameter_isDual (N : ℕ) [NeZero N] (v : Fin 3→ℤ) : IsDual N (parameter N v) := by
  intro w
  exact ⟨v 0*w 0+v 1*w 2+v 2*w 1,pairing_parameter N v w⟩

lemma isDual_iff (N : ℕ) [NeZero N] (x : Fin 3→ℚ) :
    IsDual N x ↔ ∃v : Fin 3→ℤ,parameter N v=x := by
  constructor
  · intro hx
    obtain ⟨r,hr⟩ := hx ![1,0,0]
    obtain ⟨t,ht⟩ := hx ![0,1,0]
    obtain ⟨s,hs⟩ := hx ![0,0,1]
    simp [polar,embed] at hr ht hs
    refine ⟨![r,s,t],?_⟩
    funext i
    fin_cases i
    · change (r:ℚ)/6=x 0
      linarith
    · change (s:ℚ)/(N:ℚ)=x 1
      have hN : (N:ℚ)≠0 := by exact_mod_cast NeZero.ne N
      apply (div_eq_iff hN).mpr
      linarith
    · exact ht.symm
  · rintro ⟨v,rfl⟩
    exact parameter_isDual N v

lemma parameter_add (N : ℕ) (v w : Fin 3→ℤ) : parameter N (v+w)=parameter N v+parameter N w := by
  funext i
  fin_cases i <;> simp [parameter,add_div]

lemma parameter_injective (N : ℕ) [NeZero N] : Function.Injective (parameter N) := by
  intro v w h
  have hN : (N:ℚ)≠0 := by exact_mod_cast NeZero.ne N
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [parameter,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] at h0 h1 h2
  funext i
  fin_cases i
  · exact_mod_cast (div_left_inj' (by norm_num : (6:ℚ)≠0)).mp h0
  · exact_mod_cast (div_left_inj' hN).mp h1
  · change (v 2:ℚ)=(w 2:ℚ) at h2
    exact_mod_cast h2

def parameterHom (N : ℕ) : (Fin 3→ℤ) →+ (Fin 3→ℚ) where
  toFun := parameter N
  map_zero' := by funext i;fin_cases i <;> simp [parameter]
  map_add' := parameter_add N

/-- The actual rational dual additive subgroup, with no finiteness assumption hidden in its type. -/
def dual (N : ℕ) : AddSubgroup (Fin 3→ℚ) := (parameterHom N).range

lemma mem_dual_iff (N : ℕ) [NeZero N] (x : Fin 3→ℚ) : x∈dual N ↔ IsDual N x :=
  (isDual_iff N x).symm

/-- Genuine integral parameterization of the actual dual group. -/
def dualEquiv (N : ℕ) [NeZero N] : (Fin 3→ℤ) ≃+ dual N :=
  AddMonoidHom.ofInjective (f:=parameterHom N) (parameter_injective N)

lemma dualEquiv_coe (N : ℕ) [NeZero N] (v : Fin 3→ℤ) : (dualEquiv N v).val=parameter N v := rfl

lemma quadratic_parameter (N : ℕ) (v : Fin 3→ℤ) :
    quadratic (parameter N v)=(v 0:ℚ)^2/36+(v 1:ℚ)*(v 2:ℚ)/(N:ℚ) := by
  simp [quadratic,parameter]
  ring

lemma polar_parameter (N : ℕ) (v w : Fin 3→ℤ) :
    polar (parameter N v) (parameter N w)=
      (v 0:ℚ)*(w 0:ℚ)/18+((v 1:ℚ)*(w 2:ℚ)+(v 2:ℚ)*(w 1:ℚ))/(N:ℚ) := by
  simp [polar,parameter]
  ring

end DirichletWeylBound.TernaryThetaOddDual
