module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ZeroDyadicAssembly

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PhysicalModulusWindow
open Complex Real

/-- Extend a genuine positive complementary-modulus expression by zero at r=0. -/
def extend (f : ℕ+ → ℂ) (r : ℕ) : ℂ := if h : r=0 then 0 else f ⟨r,Nat.pos_of_ne_zero h⟩

lemma extend_pos (f : ℕ+ → ℂ) (r : ℕ+) : extend f r.val=f r := by
  rw [extend,dite_eq_right r.ne_zero]
  congr 1

lemma tsum_extend (f : ℕ+ → ℂ) : (∑'r,extend f r)=∑'r,f r := by
  have hs : Function.support (extend f) ⊆ {r : ℕ | 0<r} := by
    intro r hr
    by_contra h
    change ¬0<r at h
    have : r=0 := by omega
    simp [extend,this] at hr
  rw [← tsum_subtype_eq_of_support_subset hs]
  exact tsum_congr (fun r => extend_pos f r)

/-- The actual compact modulus window forces exactly the existing finite modulus band. -/
lemma window_zero_of_not_mem {q : ℕ} [NeZero q] {C : ℝ} (hC : 0<C) (r : ℕ+)
    (hr : r.val∉ZeroDyadicAssembly.moduli q C) : DyadicPartition.window (((q*r.val:ℕ):ℝ)/C)=0 := by
  by_contra hz
  have hh := DyadicPartition.support_window hz
  apply hr
  apply (ZeroDyadicAssembly.mem_moduli (NeZero.pos q) hC.le).mpr
  refine ⟨r.property,?_,?_⟩
  · have hh' := (le_div_iff₀ hC).mp hh.1
    push_cast at hh'
    linarith only [hh']
  · have hh' := (div_le_iff₀ hC).mp hh.2
    simpa only [Nat.cast_mul] using hh'

/-- Finite natural modulus sum equals the positive-modulus series without multiplicity. -/
lemma sum_eq_tsum {q : ℕ} [NeZero q] {C : ℝ} (hC : 0<C) (f : ℕ+ → ℂ) :
    (∑r∈ZeroDyadicAssembly.moduli q C,
      extend (fun r => (DyadicPartition.window (((q*r.val:ℕ):ℝ)/C):ℂ)*f r) r)=
      ∑'r : ℕ+,(DyadicPartition.window (((q*r.val:ℕ):ℝ)/C):ℂ)*f r := by
  rw [← tsum_extend]
  symm
  apply tsum_eq_sum
  intro r hr
  by_cases hz : r=0
  · simp [extend,hz]
  · simp only [extend,dite_eq_right hz]
    rw [window_zero_of_not_mem hC ⟨r,Nat.pos_of_ne_zero hz⟩ hr,Complex.ofReal_zero,zero_mul]

end DirichletWeylBound.PhysicalModulusWindow
