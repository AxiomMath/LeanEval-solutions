module
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaPolar

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.TernaryThetaRectangularDual
open TernaryTraceZero TernaryThetaPolar

/-- The actual rectangular source lattice in rational coordinates. -/
def embed (A N : ℕ) (w : Fin 3 → ℚ) : Fin 3 → ℚ := ![(A:ℚ)*w 0,w 1,(N:ℚ)*w 2]

/-- Integrality against every actual rectangular integral level-N matrix. -/
def IsDual (A N : ℕ) (x : Fin 3→ℚ) : Prop :=
  ∀v : Fin 3→ℤ,∃m : ℤ,polar x (embed A N (fun i => (v i:ℚ)))=(m:ℚ)

/-- Coordinates of the genuine dual: [[r/(2A),s/N],[t,-r/(2A)]]. -/
def parameter (A N : ℕ) (v : Fin 3→ℤ) : Fin 3→ℚ := ![(v 0:ℚ)/(2*(A:ℚ)),(v 1:ℚ)/(N:ℚ),(v 2:ℚ)]

lemma matrix_parameter (A N : ℕ) (v : Fin 3→ℤ) :
    matrix (parameter A N v)=!![(v 0:ℚ)/(2*(A:ℚ)),(v 1:ℚ)/(N:ℚ);(v 2:ℚ),-(v 0:ℚ)/(2*(A:ℚ))] := by
  simp [matrix,parameter]
  ring

lemma pairing_parameter (A N : ℕ) [NeZero A] [NeZero N] (v w : Fin 3→ℤ) :
    polar (parameter A N v) (embed A N (fun i => (w i:ℚ)))=
      ((v 0*w 0+v 1*w 2+v 2*w 1:ℤ):ℚ) := by
  have hN : (N:ℚ)≠0 := by exact_mod_cast NeZero.ne N
  have hA : (A:ℚ)≠0 := by exact_mod_cast NeZero.ne A
  simp [polar,parameter,embed]
  field_simp

lemma parameter_isDual (A N : ℕ) [NeZero A] [NeZero N] (v : Fin 3→ℤ) : IsDual A N (parameter A N v) := by
  intro w
  exact ⟨v 0*w 0+v 1*w 2+v 2*w 1,pairing_parameter A N v w⟩

lemma isDual_iff (A N : ℕ) [NeZero A] [NeZero N] (x : Fin 3→ℚ) :
    IsDual A N x ↔ ∃v : Fin 3→ℤ,parameter A N v=x := by
  constructor
  · intro hx
    obtain ⟨r,hr⟩ := hx ![1,0,0]
    obtain ⟨t,ht⟩ := hx ![0,1,0]
    obtain ⟨s,hs⟩ := hx ![0,0,1]
    simp [polar,embed] at hr ht hs
    refine ⟨![r,s,t],?_⟩
    funext i
    fin_cases i
    · change (r:ℚ)/(2*(A:ℚ))=x 0
      have hA : (A:ℚ)≠0 := by exact_mod_cast NeZero.ne A
      apply (div_eq_iff (mul_ne_zero (by norm_num) hA)).mpr
      rw [←hr]
      ring
    · change (s:ℚ)/(N:ℚ)=x 1
      have hN : (N:ℚ)≠0 := by exact_mod_cast NeZero.ne N
      apply (div_eq_iff hN).mpr
      linarith
    · exact ht.symm
  · rintro ⟨v,rfl⟩
    exact parameter_isDual A N v

lemma parameter_add (A N : ℕ) (v w : Fin 3→ℤ) : parameter A N (v+w)=parameter A N v+parameter A N w := by
  funext i
  fin_cases i <;> simp [parameter,add_div]

lemma parameter_injective (A N : ℕ) [NeZero A] [NeZero N] : Function.Injective (parameter A N) := by
  intro v w h
  have hN : (N:ℚ)≠0 := by exact_mod_cast NeZero.ne N
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [parameter,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] at h0 h1 h2
  funext i
  fin_cases i
  · exact_mod_cast (div_left_inj' (mul_ne_zero (by norm_num : (2:ℚ)≠0) (by exact_mod_cast NeZero.ne A))).mp h0
  · exact_mod_cast (div_left_inj' hN).mp h1
  · change (v 2:ℚ)=(w 2:ℚ) at h2
    exact_mod_cast h2

def parameterHom (A N : ℕ) : (Fin 3→ℤ) →+ (Fin 3→ℚ) where
  toFun := parameter A N
  map_zero' := by funext i;fin_cases i <;> simp [parameter]
  map_add' := parameter_add A N

/-- The actual rational dual additive subgroup, with no finiteness assumption hidden in its type. -/
def dual (A N : ℕ) : AddSubgroup (Fin 3→ℚ) := (parameterHom A N).range

lemma mem_dual_iff (A N : ℕ) [NeZero A] [NeZero N] (x : Fin 3→ℚ) : x∈dual A N ↔ IsDual A N x :=
  (isDual_iff A N x).symm

/-- Genuine integral parameterization of the actual dual group. -/
def dualEquiv (A N : ℕ) [NeZero A] [NeZero N] : (Fin 3→ℤ) ≃+ dual A N :=
  AddMonoidHom.ofInjective (f:=parameterHom A N) (parameter_injective A N)

lemma dualEquiv_coe (A N : ℕ) [NeZero A] [NeZero N] (v : Fin 3→ℤ) : (dualEquiv A N v).val=parameter A N v := rfl

lemma quadratic_parameter (A N : ℕ) (v : Fin 3→ℤ) :
    quadratic (parameter A N v)=(v 0:ℚ)^2/(4*(A:ℚ)^2)+(v 1:ℚ)*(v 2:ℚ)/(N:ℚ) := by
  simp [quadratic,parameter]
  ring

lemma polar_parameter (A N : ℕ) (v w : Fin 3→ℤ) :
    polar (parameter A N v) (parameter A N w)=
      (v 0:ℚ)*(w 0:ℚ)/(2*(A:ℚ)^2)+((v 1:ℚ)*(w 2:ℚ)+(v 2:ℚ)*(w 1:ℚ))/(N:ℚ) := by
  simp [polar,parameter]
  ring

end DirichletWeylBound.TernaryThetaRectangularDual
