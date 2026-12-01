module
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaKernel

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.TernaryThetaPartialDerivatives
open UpperHalfPlane TernaryTraceZero TernaryThetaMajorant TernaryThetaLattice
open TernaryGaussianLattice TernaryThetaKernel Set

lemma iterated_affine_exp (n : ℕ) (A B C : ℂ) (x : ℝ) :
    iteratedDeriv n (fun t : ℝ => C*Complex.exp (A*(t:ℂ)+B)) x=
      C*A^n*Complex.exp (A*(x:ℂ)+B) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,show iteratedDeriv n (fun t : ℝ => C*Complex.exp (A*(t:ℂ)+B))=
      (fun t : ℝ => C*A^n*Complex.exp (A*(t:ℂ)+B)) from funext ih]
    have hd := (((((hasDerivAt_id x).ofReal_comp).const_mul A).add_const B).cexp).const_mul (C*A^n)
    convert hd.deriv using 1 <;> simp [pow_succ]; ring

def uFactor (w : Fin 3→ℝ) : ℂ := ((2*Real.pi*quadratic w : ℝ) : ℂ)*Complex.I

def vFactor (z : ℍ) (w : Fin 3→ℝ) : ℂ := ((-(2*Real.pi)*majorant z w : ℝ) : ℂ)

/-- Real coordinates for both variables of the actual theta summand. -/
def scalarTerm (z : ℍ) (u v : ℝ) (w : Fin 3→ℝ) : ℂ :=
  Complex.exp (uFactor w*(u:ℂ)+vFactor z w*(v:ℂ))

lemma scalarTerm_eq_term {N : ℕ} (z τ : ℍ) (w : Lattice N) :
    scalarTerm z τ.re τ.im (real w.val)=term z τ w := by
  unfold scalarTerm term uFactor vFactor
  congr 1
  push_cast
  ring

/-- Actual mixed real-coordinate derivatives, not assumed jet data. -/
def mixedDeriv (j k : ℕ) (z : ℍ) (u v : ℝ) (w : Fin 3→ℝ) : ℂ :=
  iteratedDeriv j (fun x : ℝ => iteratedDeriv k (fun y : ℝ => scalarTerm z x y w) v) u

lemma partial_formula (j k : ℕ) (z : ℍ) (u v : ℝ) (w : Fin 3→ℝ) :
    mixedDeriv j k z u v w=vFactor z w^k*uFactor w^j*scalarTerm z u v w := by
  have hv (x : ℝ) : iteratedDeriv k (fun y : ℝ => scalarTerm z x y w) v=
      vFactor z w^k*Complex.exp (uFactor w*(x:ℂ)+vFactor z w*(v:ℂ)) := by
    simpa only [one_mul,add_comm,scalarTerm] using
      iterated_affine_exp k (vFactor z w) (uFactor w*(x:ℂ)) 1 v
  unfold mixedDeriv
  simp_rw [hv]
  exact iterated_affine_exp j (uFactor w) (vFactor z w*(v:ℂ)) (vFactor z w^k) u

lemma norm_uFactor_le (z : ℍ) (w : Fin 3→ℝ) : ‖uFactor w‖≤2*Real.pi*majorant z w := by
  unfold uFactor
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (show 0≤2*Real.pi by positivity)]
  exact mul_le_mul_of_nonneg_left (controls_quadratic z w) (by positivity)

lemma norm_vFactor (z : ℍ) (w : Fin 3→ℝ) : ‖vFactor z w‖=2*Real.pi*majorant z w := by
  simp only [vFactor,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_neg,
    abs_of_nonneg (show 0≤2*Real.pi by positivity),abs_of_nonneg (nonneg z w)]

/-- A single summable Gaussian envelope dominates each actual mixed τ derivative locally. -/
lemma uniform_partial_bound {K : Set ℍ} (hK : IsCompact K) {δ : ℝ} (hδ : 0<δ) (j k : ℕ) :
    ∃b : (Fin 3→ℤ)→ℝ,Summable b ∧ ∀(N : ℕ) (z : ℍ),z∈K → ∀(τ : ℍ),δ≤τ.im →
      ∀w : Lattice N,‖mixedDeriv j k z τ.re τ.im (real w.val)‖≤b w.val := by
  obtain ⟨a,ha,hbound⟩ := uniform_bound hK hδ
  obtain ⟨C,hC,hCK⟩ := TernaryThetaCoercivity.compact_upper hK
  let D := 2*Real.pi*C
  let b (w : Fin 3→ℤ) := D^(k+j)*‖real w‖^(2*(k+j))*Real.exp (-a*‖real w‖^2)
  refine ⟨b,?_,?_⟩
  · simpa only [b,mul_assoc] using (polynomial_gaussian ha (2*(k+j))).mul_left (D^(k+j))
  intro N z hz τ hτ w
  have hR : 2*Real.pi*majorant z (real w.val)≤D*‖real w.val‖^2 := by
    dsimp [D]
    nlinarith [mul_le_mul_of_nonneg_left (hCK z hz (real w.val)) (show 0≤2*Real.pi by positivity)]
  have hu := (norm_uFactor_le z (real w.val)).trans hR
  have hv : ‖vFactor z (real w.val)‖≤D*‖real w.val‖^2 := by rw [norm_vFactor]; exact hR
  rw [partial_formula,norm_mul,norm_mul,norm_pow,norm_pow,scalarTerm_eq_term]
  calc
    _ ≤ ((D*‖real w.val‖^2)^k*(D*‖real w.val‖^2)^j)*Real.exp (-a*‖real w.val‖^2) :=
      mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hv k)
        (pow_le_pow_left₀ (norm_nonneg _) hu j) (by positivity) (by dsimp [D]; positivity))
        (hbound N z hz τ hτ w) (norm_nonneg _) (by dsimp [D]; positivity)
    _ = b w.val := by dsimp [b]; rw [←pow_add,mul_pow,←pow_mul]

lemma summable_partial {N : ℕ} (j k : ℕ) (z τ : ℍ) :
    Summable (fun w : Lattice N => ‖mixedDeriv j k z τ.re τ.im (real w.val)‖) := by
  obtain ⟨b,hb,hbound⟩ := uniform_partial_bound (isCompact_singleton (x:=z)) τ.im_pos j k
  exact (hb.comp_injective (i:=fun w : Lattice N => w.val) Subtype.val_injective).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun w => hbound N z (mem_singleton z) τ le_rfl w)

lemma uniform_partial_convergence (N j k : ℕ) {K : Set ℍ} (hK : IsCompact K)
    {δ : ℝ} (hδ : 0<δ) :
    TendstoUniformlyOn
      (fun s : Finset (Lattice N) => fun p : ℍ×ℍ =>
        ∑w∈s,mixedDeriv j k p.1 p.2.re p.2.im (real w.val))
      (fun p => ∑'w : Lattice N,mixedDeriv j k p.1 p.2.re p.2.im (real w.val))
      Filter.atTop {p | p.1∈K ∧ δ≤p.2.im} := by
  obtain ⟨b,hb,hbound⟩ := uniform_partial_bound hK hδ j k
  exact tendstoUniformlyOn_tsum
    (hb.comp_injective (i:=fun w : Lattice N => w.val) Subtype.val_injective)
    (fun w p hp => hbound N p.1 hp.1 p.2 hp.2 w)

end DirichletWeylBound.TernaryThetaPartialDerivatives
