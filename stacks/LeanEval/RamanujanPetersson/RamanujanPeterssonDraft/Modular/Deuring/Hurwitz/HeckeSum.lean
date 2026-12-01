module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Hurwitz.HeckeAux
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Hurwitz.Local

set_option maxSynthPendingDepth 3

/-!
# Sums over matrices of determinant `p` (Hecke correspondence)
-/

@[expose] public section

namespace RamanujanPetersson

open Matrix Function Finset

/-- Integer matrices of determinant `p`. -/
def MDet (p : ℕ) := {X : M2 // X.det = p}

theorem det_cosetMul (p : ℕ) (j : Fin (p + 1)) (γ : Gam) :
    (cosetRep p j * (γ : M2)).det = p := by
  rw [Matrix.det_mul, det_cosetRep, γ.det_coe, mul_one]

/-- `Fin (p+1) × SL₂(ℤ) ≃ M₂(ℤ)_{det p}`, `(j, γ) ↦ V_j γ`. -/
noncomputable def cosetEquiv (p : ℕ) (hp : p.Prime) : Fin (p + 1) × Gam ≃ MDet p :=
  Equiv.ofBijective (fun x => ⟨cosetRep p x.1 * (x.2 : M2), det_cosetMul p x.1 x.2⟩) (by
    constructor
    · intro x y hxy
      have h : cosetRep p x.1 * (x.2 : M2) = cosetRep p y.1 * (y.2 : M2) := congrArg Subtype.val hxy
      obtain ⟨u, _, hu⟩ := coset_decomp p hp (cosetRep p x.1 * (x.2 : M2)) (det_cosetMul p x.1 x.2)
      rw [hu x rfl, hu y h]
    · rintro ⟨X, hX⟩
      obtain ⟨u, hu, -⟩ := coset_decomp p hp X hX
      exact ⟨u, Subtype.ext hu.symm⟩)

theorem cosetEquiv_apply (p : ℕ) (hp : p.Prime) (x : Fin (p + 1) × Gam) :
    (cosetEquiv p hp x).1 = cosetRep p x.1 * (x.2 : M2) := rfl

theorem hasFiniteSupport_comp_equiv {α β : Type*} (e : α ≃ β) (F : β → ℚ)
    (h : (support F).Finite) : (support (F ∘ e)).Finite := by
  have : support (F ∘ e) = e ⁻¹' support F := by
    ext x; simp [Function.mem_support]
  rw [this]
  exact h.preimage e.injective.injOn

theorem finite_support_of_equiv {α β : Type*} (e : α ≃ β) (F : β → ℚ)
    (h : (support (F ∘ e)).Finite) : (support F).Finite := by
  have := hasFiniteSupport_comp_equiv e.symm (F ∘ e) h
  have e' : (F ∘ e) ∘ e.symm = F := by ext; simp
  rwa [e'] at this

theorem finsum_fin_prod {n : ℕ} {β : Type*} (g : Fin n × β → ℚ)
    (h : ∀ a, (support fun b => g (a, b)).Finite) :
    ∑ᶠ x, g x = ∑ a, ∑ᶠ b, g (a, b) := by
  have hfin : (support g).Finite := by
    have : support g ⊆ ⋃ a : Fin n, (fun b => (a, b)) '' support (fun b => g (a, b)) := by
      rintro ⟨a, b⟩ hx
      simp only [Set.mem_iUnion, Set.mem_image, Function.mem_support]
      exact ⟨a, b, hx, rfl⟩
    exact (Set.finite_iUnion fun a => (h a).image _).subset this
  rw [finsum_curry g hfin, finsum_eq_sum_of_fintype]

/-- Splitting a sum over `M₂(ℤ)_{det p}` along the coset decomposition. -/
theorem finsum_mdet (p : ℕ) (hp : p.Prime) (f : MDet p → ℚ)
    (h : ∀ j, (support fun γ : Gam => f (cosetEquiv p hp (j, γ))).Finite) :
    (support f).Finite ∧
      ∑ᶠ X, f X = ∑ j : Fin (p + 1), ∑ᶠ γ : Gam, f (cosetEquiv p hp (j, γ)) := by
  have hf : (support (f ∘ cosetEquiv p hp)).Finite := by
    have : support (f ∘ cosetEquiv p hp) ⊆
        ⋃ a : Fin (p + 1), (fun b => (a, b)) '' support (fun γ : Gam => f (cosetEquiv p hp (a, γ))) := by
      rintro ⟨a, b⟩ hx
      simp only [Set.mem_iUnion, Set.mem_image, Function.mem_support, Function.comp] at hx ⊢
      exact ⟨a, b, hx, rfl⟩
    exact (Set.finite_iUnion fun a => (h a).image _).subset this
  refine ⟨finite_support_of_equiv _ f hf, ?_⟩
  rw [← finsum_comp_equiv (cosetEquiv p hp) (f := f)]
  exact finsum_fin_prod (fun x => f (cosetEquiv p hp x)) h


theorem comp_cosetEquiv (p : ℕ) (hp : p.Prime) (Q : QForm) (j : Fin (p + 1)) (γ : Gam) :
    Q.comp (cosetEquiv p hp (j, γ)).1 = (Q.comp (cosetRep p j)).comp (γ : M2) := by
  rw [cosetEquiv_apply, QForm.comp_comp]

theorem det_cosetRep_ne (p : ℕ) (hp : p.Prime) (j : Fin (p + 1)) : (cosetRep p j).det ≠ 0 := by
  rw [det_cosetRep]; exact_mod_cast hp.ne_zero

/-- `∑_{X, det X = p} redW (Q' ∘ X) = 2 (p + 1)`. -/
theorem hecke_redW (p : ℕ) (hp : p.Prime) (Q' : QForm) (ha : 0 < Q'.1) (hD : 0 < Q'.disc) :
    (support fun X : MDet p => redW (Q'.comp X.1)).Finite ∧
      ∑ᶠ X : MDet p, redW (Q'.comp X.1) = 2 * ((p : ℚ) + 1) := by
  have hslice : ∀ j, (support fun γ : Gam => redW (Q'.comp (cosetEquiv p hp (j, γ)).1)).Finite ∧
      ∑ᶠ γ : Gam, redW (Q'.comp (cosetEquiv p hp (j, γ)).1) = 2 := by
    intro j
    simp only [comp_cosetEquiv]
    obtain ⟨h1, h2⟩ := QForm.comp_pos ha hD (det_cosetRep_ne p hp j)
    exact tiling _ h1 h2
  obtain ⟨hf, hs⟩ := finsum_mdet p hp (fun X => redW (Q'.comp X.1)) fun j => (hslice j).1
  refine ⟨hf, ?_⟩
  rw [hs]
  simp only [fun j => (hslice j).2]
  simp
  ring

/-- The descended weight: `redW ((Q ∘ X) / p²)` if `p² ∣ Q ∘ X`, else `0`. -/
noncomputable def Tdiv (p : ℕ) (Q : QForm) (X : M2) : ℚ :=
  if QForm.Dvd ((p : ℤ) ^ 2) (Q.comp X) then redW ((Q.comp X).div ((p : ℤ) ^ 2)) else 0

theorem hecke_Tdiv (p : ℕ) (hp : p.Prime) (Q : QForm) (ha : 0 < Q.1) (hD : 0 < Q.disc) :
    (support fun X : MDet p => Tdiv p Q X.1).Finite ∧
      ∑ᶠ X : MDet p, Tdiv p Q X.1 = 2 * (Nat.card {j : Fin (p + 1) // good p Q j} : ℚ) := by
  classical
  have hp0 : ((p : ℤ) ^ 2) ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hp.ne_zero)
  have hslice : ∀ j, (support fun γ : Gam => Tdiv p Q (cosetEquiv p hp (j, γ)).1).Finite ∧
      ∑ᶠ γ : Gam, Tdiv p Q (cosetEquiv p hp (j, γ)).1 = if good p Q j then 2 else 0 := by
    intro j
    by_cases hg : good p Q j
    · rw [if_pos hg]
      obtain ⟨hR1, hR2⟩ := QForm.comp_pos ha hD (det_cosetRep_ne p hp j)
      set R := Q.comp (cosetRep p j) with hR
      set Q'j := R.div ((p : ℤ) ^ 2) with hQ'j
      have hRQ : Q'j.smul ((p : ℤ) ^ 2) = R := QForm.smul_div hg
      have hp2 : (0 : ℤ) < (p : ℤ) ^ 2 := by positivity
      have h1 : 0 < Q'j.1 := by
        have : (Q'j.smul ((p : ℤ) ^ 2)).1 = (p : ℤ) ^ 2 * Q'j.1 := rfl
        rw [hRQ] at this
        rw [this] at hR1
        exact pos_of_mul_pos_right hR1 hp2.le
      have h2 : 0 < Q'j.disc := by
        have := QForm.smul_disc ((p : ℤ) ^ 2) Q'j
        rw [hRQ] at this
        rw [this] at hR2
        have h4 : 0 < ((p : ℤ) ^ 2) ^ 2 := by positivity
        exact pos_of_mul_pos_right hR2 h4.le
      have heq : ∀ γ : Gam, Tdiv p Q (cosetEquiv p hp (j, γ)).1 = redW (Q'j.comp (γ : M2)) := by
        intro γ
        rw [Tdiv, comp_cosetEquiv, if_pos ((QForm.dvd_comp_gam γ).2 hg), hQ'j,
          QForm.comp_div hp0 hg]
      simp only [heq]
      exact tiling _ h1 h2
    · rw [if_neg hg]
      have : ∀ γ : Gam, Tdiv p Q (cosetEquiv p hp (j, γ)).1 = 0 := by
        intro γ
        rw [Tdiv, comp_cosetEquiv, if_neg]
        exact fun h => hg ((QForm.dvd_comp_gam γ).1 h)
      simp [this]
  obtain ⟨hf, hs⟩ := finsum_mdet p hp (fun X => Tdiv p Q X.1) fun j => (hslice j).1
  refine ⟨hf, ?_⟩
  rw [hs]
  simp only [fun j => (hslice j).2]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
  simp only [nsmul_eq_mul]
  rw [mul_comm, Nat.card_eq_fintype_card, Fintype.card_subtype]

end RamanujanPetersson
