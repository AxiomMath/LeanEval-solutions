module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspKernelExchange

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspPacketGram
open Classical Complex MeasureTheory AllCuspLogPackets AllCuspLogKernel AllCuspKernelSplit
open CompactQuotientL2
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Literal scalar Gram of the actual all-cusp compact-log packets. -/
def gram (i j : SingularCusp χ) (g h : AllCuspComplexLogPackets.Test) : ℂ :=
  ∫ r, h.val r * kernel χ j i g r

theorem gram_eq_inner (i j : SingularCusp χ) (g h : AllCuspComplexLogPackets.Test) :
    gram χ i j g h=inner ℂ (AllCuspComplexLogPackets.packet χ i g)
      (AllCuspComplexLogPackets.packet χ j h) := (inner_packet χ j i g h).symm

lemma integrable_diagonal (g h : AllCuspComplexLogPackets.Test) :
    Integrable (fun r => h.val r * conj (g.val r)) :=
  (h.property.1.continuous.mul (Complex.continuous_conj.comp g.property.1.continuous)).integrable_of_hasCompactSupport
    h.property.2.mul_right

lemma integrable_off (i j : SingularCusp χ) (g h : AllCuspComplexLogPackets.Test) :
    Integrable (fun r => h.val r * offKernel χ j i g r) := by
  by_cases hij : i=j
  · subst j
    have hi := (integrable_pair χ i i g h).sub (integrable_diagonal g h)
    apply hi.congr
    filter_upwards [] with r
    simp only [Pi.sub_apply,kernel_eq_diagonal_add_off,ite_true]
    ring
  · have hji : j≠i := Ne.symm hij
    simpa only [kernel_eq_diagonal_add_off,ite_eq_right hji,zero_add] using integrable_pair χ j i g h

/-- The actual off-diagonal geometric kernel integral. -/
def offGram (i j : SingularCusp χ) (g h : AllCuspComplexLogPackets.Test) : ℂ :=
  ∫ r, h.val r * offKernel χ j i g r

/-- Exact identity contribution plus the convergent off-diagonal full-group kernel. -/
theorem gram_split (i j : SingularCusp χ) (g h : AllCuspComplexLogPackets.Test) :
    gram χ i j g h=(if i=j then ∫ r, h.val r * conj (g.val r) else 0)+offGram χ i j g h := by
  unfold gram offGram
  simp only [kernel_eq_diagonal_add_off,mul_add]
  rw [integral_add]
  · by_cases hij : i=j
    · subst j
      simp
    · simp [hij,Ne.symm hij]
  · by_cases hij : j=i
    · simpa only [hij,ite_true] using integrable_diagonal g h
    · simp only [ite_eq_right hij,mul_zero]
      exact integrable_zero _ _ _
  · exact integrable_off χ i j g h

/-- The actual all-cusp Gram is identity plus an absolutely integrable full-group transporter sum. -/
theorem gram_eq_transporter_sum (i j : SingularCusp χ) (g h : AllCuspComplexLogPackets.Test) :
    gram χ i j g h=(if i=j then ∫ r, h.val r * conj (g.val r) else 0)+
      ∑' a : {a : HyperbolicQuotient.effectiveGamma0 q // ¬AllCuspOrbitTransport.Linked χ j i a},
        ∫ r, h.val r * horizontalTerm χ j i g a.val r := by
  rw [gram_split,offGram,AllCuspKernelExchange.integral_offKernel]

/-- Hermitian symmetry of the literal kernel, derived from its genuine packet realization. -/
theorem hermitian (i j : SingularCusp χ) (g h : AllCuspComplexLogPackets.Test) :
    conj (gram χ i j g h)=gram χ j i h g := by
  rw [gram_eq_inner,gram_eq_inner,inner_conj_symm]

lemma diagonal_nonneg (i : SingularCusp χ) (g : AllCuspComplexLogPackets.Test) :
    0≤(gram χ i i g g).re := by
  rw [gram_eq_inner]
  exact inner_self_nonneg (𝕜:=ℂ)

/-- Every finite scalar Gram quadratic form is the actual inner product of the packet sum. -/
theorem quadratic_eq_inner {κ : Type*} (s : Finset κ) (c : κ → ℂ)
    (i : κ → SingularCusp χ) (g : κ → AllCuspComplexLogPackets.Test) :
    (∑ a ∈ s, ∑ b ∈ s, conj (c a)*c b*gram χ (i a) (i b) (g a) (g b))=inner ℂ (∑ a ∈ s, c a • AllCuspComplexLogPackets.packet χ (i a) (g a)) (∑ a ∈ s, c a • AllCuspComplexLogPackets.packet χ (i a) (g a)) := by
  simp only [gram_eq_inner]
  rw [sum_inner]
  apply Finset.sum_congr rfl
  intro a ha
  rw [inner_smul_left,inner_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  rw [inner_smul_right]
  ring

/-- The real quadratic form is exactly the squared norm of the actual packet sum. -/
theorem quadratic_re_eq_norm_sq {κ : Type*} (s : Finset κ) (c : κ → ℂ)
    (i : κ → SingularCusp χ) (g : κ → AllCuspComplexLogPackets.Test) :
    (∑ a ∈ s, ∑ b ∈ s, conj (c a)*c b*gram χ (i a) (i b) (g a) (g b)).re=‖∑ a ∈ s, c a • AllCuspComplexLogPackets.packet χ (i a) (g a)‖^2 := by
  rw [quadratic_eq_inner]
  exact (norm_sq_eq_re_inner (𝕜:=ℂ) _).symm

/-- Positive semidefiniteness for every finite complex coefficient family. -/
theorem quadratic_nonneg {κ : Type*} (s : Finset κ) (c : κ → ℂ)
    (i : κ → SingularCusp χ) (g : κ → AllCuspComplexLogPackets.Test) :
    0≤(∑ a ∈ s, ∑ b ∈ s, conj (c a)*c b*gram χ (i a) (i b) (g a) (g b)).re := by
  rw [quadratic_re_eq_norm_sq]
  exact sq_nonneg _

end DirichletWeylBound.AllCuspPacketGram
