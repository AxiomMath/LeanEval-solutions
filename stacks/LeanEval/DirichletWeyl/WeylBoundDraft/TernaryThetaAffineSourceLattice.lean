module
public import LeanEval.DirichletWeyl.WeylBoundDraft.AffineSplitSelector

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.TernaryThetaAffineSourceLattice
open Matrix CongruenceSubgroup TernaryTraceZero
open scoped MatrixGroups

/-- The actual lower entry divided by the original Gamma0 level. -/
def lower {N : ℕ} (g : Gamma0 N) : ℤ := g.val 1 0/(N:ℤ)

lemma lower_mul {N : ℕ} (g : Gamma0 N) : (N:ℤ)*lower g=g.val 1 0 :=
  Int.mul_ediv_cancel' (TernaryThetaLattice.lower_dvd g)

/-- Physical lattice underlying the literal affine test, in original tracezero coordinates. -/
def embed (N : ℕ) (w : Fin 3→ℤ) : Fin 3→ℤ :=
  ![2*(N:ℤ)*w 0,2*w 1,2*(N:ℤ)*w 2]

def embedHom (N : ℕ) : (Fin 3→ℤ) →+ (Fin 3→ℤ) where
  toFun := embed N
  map_zero' := by funext i;fin_cases i <;> simp [embed]
  map_add' v w := by funext i;fin_cases i <;> simp [embed,mul_add]

def lattice (N : ℕ) : AddSubgroup (Fin 3→ℤ) := (embedHom N).range

lemma mem_lattice (N : ℕ) (v : Fin 3→ℤ) :
    v∈lattice N ↔ ∃w : Fin 3→ℤ,embed N w=v := Iff.rfl

/-- Actual integral action in the physical lattice coordinates. -/
def integralAction {N : ℕ} (g : Gamma0 N) (w : Fin 3→ℤ) : Fin 3→ℤ :=
  ![(g.val 0 0*g.val 1 1+g.val 0 1*g.val 1 0)*w 0+
      g.val 0 1*g.val 1 1*w 2-g.val 0 0*lower g*w 1,
    g.val 0 0^2*w 1-2*(N:ℤ)*g.val 0 0*g.val 0 1*w 0-(N:ℤ)*g.val 0 1^2*w 2,
    g.val 1 1^2*w 2+2*(N:ℤ)*lower g*g.val 1 1*w 0-(N:ℤ)*lower g^2*w 1]

lemma conjugate_embed {N : ℕ} (g : Gamma0 N) (w : Fin 3→ℤ) :
    conjugate g.val (embed N w)=embed N (integralAction g w) := by
  have hc := (lower_mul g).symm
  funext i
  fin_cases i <;> simp [conjugate,embed,integralAction,hc] <;> ring

lemma conjugate_mem {N : ℕ} (g : Gamma0 N) {v : Fin 3→ℤ} (hv : v∈lattice N) :
    conjugate g.val v∈lattice N := by
  obtain ⟨w,rfl⟩ := hv
  exact ⟨integralAction g w,(conjugate_embed g w).symm⟩

lemma conjugate_mem_iff {N : ℕ} (g : Gamma0 N) (v : Fin 3→ℤ) :
    conjugate g.val v∈lattice N ↔ v∈lattice N := by
  constructor
  · intro h
    have hi := conjugate_mem g⁻¹ h
    change conjugate g.val⁻¹ (conjugate g.val v)∈lattice N at hi
    rwa [←conjugate_mul,inv_mul_cancel,conjugate_one] at hi
  · exact conjugate_mem g

lemma affine_iff (N : ℕ) (v : Fin 3→ℤ) :
    AffineSplitSelector.selected N v ↔ v-![1,0,0]∈lattice N := by
  constructor
  · rintro ⟨⟨b,hb⟩,⟨c,hc⟩,⟨a,ha⟩⟩
    refine ⟨![a,b,c],?_⟩
    funext i
    fin_cases i
    · exact ha.symm
    · simpa [embedHom,embed] using hb.symm
    · simpa [embedHom,embed] using hc.symm
  · rintro ⟨w,hw⟩
    refine ⟨⟨w 1,?_⟩,⟨w 2,?_⟩,⟨w 0,?_⟩⟩
    · simpa [embedHom,embed] using (congrFun hw 1).symm
    · simpa [embedHom,embed] using (congrFun hw 2).symm
    · exact (congrFun hw 0).symm

/-- Original Gamma0(N) fixes the actual affine coset, at every level including N=1. -/
lemma affine_coset_invariant {N : ℕ} (g : Gamma0 N) (v : Fin 3→ℤ) :
    conjugate g.val v-![1,0,0]∈lattice N ↔ v-![1,0,0]∈lattice N := by
  rw [←affine_iff,←affine_iff,AffineSplitSelector.conjugate_iff]

end DirichletWeylBound.TernaryThetaAffineSourceLattice
