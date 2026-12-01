module

public import LeanEval.DirichletWeyl.WeylBoundDraft.NonholomorphicEisenstein
public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeGamma0

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FrickeEisensteinRows
open Complex PoincareSeries KloostermanCosets CongruenceSubgroup Matrix

/-- Nonquadratic characters exclude the degenerate level-one row. -/
lemma level_ne_one {q : ℕ} (χ : DirichletCharacter ℂ q) (hχ : χ^2≠1) : q≠1 := by
  intro hq
  subst q
  apply hχ
  rw [Subsingleton.elim χ 1]
  simp

lemma bottom_right_ne_zero {q : ℕ} (hq : q≠1) (g : Gamma0 q) : g.val 1 1≠0 := by
  intro hd
  have hc := bottom_row_coprime g
  rw [hd,isCoprime_zero_right,Int.isUnit_iff] at hc
  have hdiv := bottom_row_level g
  rcases hc with hc | hc
  · rw [hc] at hdiv
    exact hq (Nat.eq_one_of_dvd_one (by exact_mod_cast hdiv))
  · rw [hc] at hdiv
    have h1 : (q:ℤ)∣1 := by simpa using (dvd_neg.mpr hdiv)
    exact hq (Nat.eq_one_of_dvd_one (by exact_mod_cast h1))

lemma exists_positive_right {q : ℕ} (hq : q≠1) (x : LeftCoset q) :
    ∃ g : Gamma0 q, coset g=x ∧ 0<g.val 1 1 := by
  let g := x.out
  have hx : coset g=x := Quotient.out_eq x
  have hd := bottom_right_ne_zero hq g
  by_cases hp : 0<g.val 1 1
  · exact ⟨g,hx,hp⟩
  · refine ⟨minusIdentity q*g,(coset_minusIdentity g).trans hx,?_⟩
    rw [minusIdentity_mul_val]
    change 0 < -g.val 1 1
    omega

/-- Alternative sign section: positive bottom-right coordinate rather than positive bottom-left. -/
def RightRow (q : ℕ) :=
  {p : Fin 2 → ℤ // IsCoprime (p 0) (p 1) ∧ (q:ℤ)∣p 0 ∧ 0<p 1}

lemma exists_matrix {q : ℕ} (p : RightRow q) :
    ∃ g : Gamma0 q, g.val.val 1=p.val :=
  exists_matrix_of_row p.val p.property.1 p.property.2.1

def representative {q : ℕ} (p : RightRow q) : Gamma0 q := Classical.choose (exists_matrix p)

lemma representative_row {q : ℕ} (p : RightRow q) : (representative p).val.val 1=p.val :=
  Classical.choose_spec (exists_matrix p)

def rowCoset {q : ℕ} (p : RightRow q) : LeftCoset q := coset (representative p)

lemma rowCoset_injective (q : ℕ) : Function.Injective (@rowCoset q) := by
  intro p r he
  rcases (coset_eq_iff (representative p) (representative r)).mp he with h | h
  · apply Subtype.ext
    rw [representative_row,representative_row] at h
    exact h.symm
  · rw [representative_row,representative_row] at h
    have h1 := congrFun h 1
    have hp := p.property.2.2
    have hr := r.property.2.2
    simp only [Pi.neg_apply] at h1
    omega

lemma rowCoset_surjective {q : ℕ} (hq : q≠1) : Function.Surjective (@rowCoset q) := by
  intro x
  obtain ⟨g,hg,hd⟩ := exists_positive_right hq x
  let p : RightRow q := ⟨g.val.val 1,bottom_row_coprime g,bottom_row_level g,hd⟩
  refine ⟨p,?_⟩
  rw [rowCoset,←hg]
  apply (coset_eq_iff _ _).mpr
  left
  exact (representative_row p).symm

/-- True bijection of the original half-row cosets, including all signs exactly once. -/
def rowEquiv {q : ℕ} (hq : q≠1) : RightRow q ≃ LeftCoset q :=
  Equiv.ofBijective rowCoset ⟨rowCoset_injective q,rowCoset_surjective hq⟩

end DirichletWeylBound.FrickeEisensteinRows
