module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.PolyFn

set_option maxSynthPendingDepth 3

/-!
# Fubini-type lemmas for `IsGeneral` on tuples (helper for `Bertini/Tuple`)
-/

@[expose] public noncomputable section

namespace KLOS.Bertini.Tuple

open MvPolynomial

variable {k : Type*} [Field k] [Infinite k]

/-- General conditions pull back along surjective linear maps. -/
theorem _root_.KLOS.Bertini.IsGeneral.comap_surj {V W : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W] (π : V →ₗ[k] W)
    (hπ : Function.Surjective π) {P : W → Prop} (h : IsGeneral (k := k) P) :
    IsGeneral (k := k) (fun v => P (π v)) := by
  obtain ⟨F, hF, hP⟩ := h
  have hg : IsGeneral (k := k) (V := W) (fun w => eval (coords w) F ≠ 0) := ⟨F, hF, fun _ h => h⟩
  obtain ⟨w, hw⟩ := hg.exists
  obtain ⟨v, rfl⟩ := hπ w
  have hpoly : IsPolyFn (k := k) (V := V) (fun v => eval (coords (π v)) F) := by
    have := (isPolyFn_eval (k := k) (V := W) F).comp_affine π 0
    simpa using this
  have := hpoly.isGeneral_ne_zero ⟨v, hw⟩
  exact this.mono fun s hs => hP _ hs

/-- The tail of a tuple, as a linear map. -/
def tailLin (V : Type*) [AddCommGroup V] [Module k V] (c : ℕ) :
    (Fin (c + 1) → V) →ₗ[k] (Fin c → V) := LinearMap.funLeft k V Fin.succ

theorem tailLin_apply {V : Type*} [AddCommGroup V] [Module k V] {c : ℕ} (s : Fin (c + 1) → V) :
    tailLin (k := k) V c s = Fin.tail s := rfl

theorem tailLin_surjective (V : Type*) [AddCommGroup V] [Module k V] (c : ℕ) :
    Function.Surjective (tailLin (k := k) V c) :=
  LinearMap.funLeft_surjective_of_injective k V Fin.succ (Fin.succ_injective c)

/-- `y ↦ cons y 0` and `t ↦ cons 0 t` as linear maps. -/
def consLeft (V : Type*) [AddCommGroup V] [Module k V] (c : ℕ) (t₀ : Fin c → V) :
    V →ₗ[k] (Fin (c + 1) → V) where
  toFun y := Fin.cons y 0
  map_add' a b := by
    ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  map_smul' a b := by
    ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

def consRight (V : Type*) [AddCommGroup V] [Module k V] (c : ℕ) :
    (Fin c → V) →ₗ[k] (Fin (c + 1) → V) where
  toFun t := Fin.cons 0 t
  map_add' a b := by
    ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  map_smul' a b := by
    ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- **Fubini for `IsGeneral` on tuples.**  If the prefix `t` is general and, for each good prefix,
the last section `y` is general, then every nonzero polynomial function on `V^{c+1}` has a
nonvanishing point `(y, t)` with both a good prefix and a good last section. -/
theorem exists_good_cons {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V] {c : ℕ}
    (Q₁ : (Fin c → V) → Prop) (h₁ : IsGeneral (k := k) Q₁) (Q : (Fin c → V) → V → Prop)
    (h₂ : ∀ t, Q₁ t → IsGeneral (k := k) (Q t)) {φ : (Fin (c + 1) → V) → k}
    (hφ : IsPolyFn φ) (hne : ∃ s, φ s ≠ 0) :
    ∃ (t : Fin c → V) (y : V), φ (Fin.cons y t) ≠ 0 ∧ Q₁ t ∧ Q t y := by
  obtain ⟨s₁, hs₁⟩ := hne
  have hs₁' : s₁ = Fin.cons (s₁ 0) (Fin.tail s₁) := (Fin.cons_self_tail s₁).symm
  set y₁ := s₁ 0
  set t₁ := Fin.tail s₁
  have hψ : IsPolyFn (k := k) (fun t : Fin c → V => φ (Fin.cons y₁ t)) := by
    have := hφ.comp_affine (consRight (k := k) V c) (Fin.cons y₁ 0)
    refine this.imp fun F hF t => ?_
    have e : (Fin.cons y₁ t : Fin (c + 1) → V) = consRight (k := k) V c t + Fin.cons y₁ 0 := by
      ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [consRight]
    show φ (Fin.cons y₁ t) = _
    rw [e]; exact hF t
  obtain ⟨t₀, ht₀, hQ₁⟩ := h₁.exists_polyFn_ne_zero hψ ⟨t₁, by rw [← hs₁']; exact hs₁⟩
  have hχ : IsPolyFn (k := k) (fun y : V => φ (Fin.cons y t₀)) := by
    have := hφ.comp_affine (consLeft (k := k) V c t₀) (Fin.cons 0 t₀)
    refine this.imp fun F hF y => ?_
    have e : (Fin.cons y t₀ : Fin (c + 1) → V) = consLeft (k := k) V c t₀ y + Fin.cons 0 t₀ := by
      ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [consLeft]
    show φ (Fin.cons y t₀) = _
    rw [e]; exact hF y
  obtain ⟨y₀, hy₀, hQ⟩ := (h₂ t₀ hQ₁).exists_polyFn_ne_zero hχ ⟨y₁, ht₀⟩
  exact ⟨t₀, y₀, hy₀, hQ₁, hQ⟩

end KLOS.Bertini.Tuple

end
