module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Induction
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.GeomIrred.MixedFamily

set_option maxSynthPendingDepth 3

/-!
# Induction on the number of sections, with varying line bundles

Mixed-degree version of `Bertini/Tuple/Induction.lean`: given ample `L i` with finite-dimensional
linear systems `V i ⊆ Γ(X, L i)` for which the one-step Bertini holds, a general tuple
`(s₁,…,s_c) ∈ ∏ V i` has `⋂ Z(sᵢ)` geometrically irreducible of dimension `n - c`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample KLOS.Bertini
  KLOS.Bertini.Tuple KLOS.Bertini.Tuple.Proved

universe u

namespace KLOS.Lsim.Dense.GeomIrred.Mixed

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}

/-! ### Fubini for dependent products -/

section Fubini

variable [Infinite k] {c : ℕ} {W : Fin (c + 1) → Type*} [∀ i, AddCommGroup (W i)]
  [∀ i, Module k (W i)] [∀ i, FiniteDimensional k (W i)]

/-- The tail of a tuple, as a linear map. -/
def tailLinD : (∀ i, W i) →ₗ[k] (∀ i : Fin c, W i.succ) where
  toFun := Fin.tail
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem tailLinD_surjective : Function.Surjective (tailLinD (k := k) (W := W)) := fun t =>
  ⟨Fin.cons 0 t, by
    show Fin.tail (Fin.cons (0 : W 0) t : ∀ i, W i) = t
    exact Fin.tail_cons _ _⟩

/-- `y ↦ cons y 0`. -/
def consLeftD (t₀ : ∀ i : Fin c, W i.succ) : W 0 →ₗ[k] (∀ i, W i) where
  toFun y := Fin.cons y 0
  map_add' a b := by
    ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  map_smul' a b := by
    ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- `t ↦ cons 0 t`. -/
def consRightD : (∀ i : Fin c, W i.succ) →ₗ[k] (∀ i, W i) where
  toFun t := Fin.cons 0 t
  map_add' a b := by
    ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  map_smul' a b := by
    ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem exists_good_consD
    (Q₁ : (∀ i : Fin c, W i.succ) → Prop) (h₁ : IsGeneral (k := k) Q₁)
    (Q : (∀ i : Fin c, W i.succ) → W 0 → Prop)
    (h₂ : ∀ t, Q₁ t → IsGeneral (k := k) (Q t)) {φ : (∀ i, W i) → k}
    (hφ : IsPolyFn φ) (hne : ∃ s, φ s ≠ 0) :
    ∃ (t : ∀ i : Fin c, W i.succ) (y : W 0), φ (Fin.cons y t) ≠ 0 ∧ Q₁ t ∧ Q t y := by
  obtain ⟨s₁, hs₁⟩ := hne
  have hs₁' : s₁ = Fin.cons (s₁ 0) (Fin.tail s₁) := (Fin.cons_self_tail s₁).symm
  set y₁ := s₁ 0
  set t₁ := Fin.tail s₁
  have hψ : IsPolyFn (k := k) (fun t : ∀ i : Fin c, W i.succ => φ (Fin.cons y₁ t)) := by
    have := hφ.comp_affine (consRightD (k := k) (W := W)) (Fin.cons y₁ 0)
    refine this.imp fun F hF t => ?_
    have e : (Fin.cons y₁ t : ∀ i, W i) = consRightD (k := k) (W := W) t + Fin.cons y₁ 0 := by
      ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [consRightD]
    show φ (Fin.cons y₁ t) = _
    rw [e]; exact hF t
  obtain ⟨t₀, ht₀, hQ₁⟩ := h₁.exists_polyFn_ne_zero hψ ⟨t₁, by rw [← hs₁']; exact hs₁⟩
  have hχ : IsPolyFn (k := k) (fun y : W 0 => φ (Fin.cons y t₀)) := by
    have := hφ.comp_affine (consLeftD (k := k) (W := W) t₀) (Fin.cons 0 t₀)
    refine this.imp fun F hF y => ?_
    have e : (Fin.cons y t₀ : ∀ i, W i) = consLeftD (k := k) (W := W) t₀ y + Fin.cons 0 t₀ := by
      ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [consLeftD]
    show φ (Fin.cons y t₀) = _
    rw [e]; exact hF y
  obtain ⟨y₀, hy₀, hQ⟩ := (h₂ t₀ hQ₁).exists_polyFn_ne_zero hχ ⟨y₁, ht₀⟩
  exact ⟨t₀, y₀, hy₀, hQ₁, hQ⟩

end Fubini

/-! ### The inductive step -/

section Step

variable {c : ℕ} (L : Fin (c + 1) → X.Modules)

theorem tupleIdealD_succ (s : ∀ i, Γ(L i, ⊤)) :
    tupleIdealD L s = tupleIdealD (fun i : Fin c => L i.succ) (fun i => s i.succ) ⊔
      zeroSchemeOfSection X (L 0) (s 0) := by
  simp only [tupleIdealD, Fin.univ_succ, Finset.sup_cons, Finset.sup_map,
    Function.comp_def, Function.Embedding.coeFn_mk]
  exact sup_comm _ _

variable [∀ i, IsInvertibleModule X (L i)]

theorem step_pointwiseD [IsProper f] (hL0 : Scheme.Modules.IsAmple X (L 0))
    {n : ℕ} (hcn : c + 2 ≤ n) (t : ∀ i : Fin c, Γ(L i.succ, ⊤)) (y : Γ(L 0, ⊤))
    (hGood : GI f (tupleIdealD (fun i : Fin c => L i.succ) t) ∧
      topologicalKrullDim (⋂ i, zeroLocus (L i.succ) (t i) : Set X) = ((n - c : ℕ) : WithBot ℕ∞))
    (hU : GI f (tupleIdealD (fun i : Fin c => L i.succ) t ⊔ zeroSchemeOfSection X (L 0) y) ∧
      ¬ ((tupleIdealD (fun i : Fin c => L i.succ) t).support : Set X) ⊆ zeroLocus (L 0) y) :
    GI f (tupleIdealD L (Fin.cons y t : ∀ i, Γ(L i, ⊤))) ∧
      topologicalKrullDim (⋂ i, zeroLocus (L i) ((Fin.cons y t : ∀ i, Γ(L i, ⊤)) i) : Set X) =
        ((n - (c + 1) : ℕ) : WithBot ℕ∞) := by
  have hI : tupleIdealD L (Fin.cons y t : ∀ i, Γ(L i, ⊤)) =
      tupleIdealD (fun i : Fin c => L i.succ) t ⊔ zeroSchemeOfSection X (L 0) y := by
    rw [tupleIdealD_succ]; rfl
  refine ⟨by rw [hI]; exact hU.1, ?_⟩
  rw [← support_tupleIdealD, hI, Scheme.IdealSheafData.support_sup]
  rw [← support_tupleIdealD] at hGood
  have hT := hGood.1.isIrreducible
  have hTc : IsClosed ((tupleIdealD (fun i : Fin c => L i.succ) t).support : Set X) :=
    (tupleIdealD (fun i : Fin c => L i.succ) t).support.isClosed
  have hS : IsClosed (zeroLocus (L 0) y) := (zeroSchemeOfSection X (L 0) y).support.isClosed
  have hd : topologicalKrullDim ((tupleIdealD (fun i : Fin c => L i.succ) t).support : Set X) =
      ((n - c : ℕ) : WithBot ℕ∞) := hGood.2
  apply le_antisymm
  · have := topologicalKrullDim_inter_le hTc hT hS hU.2 (d := n - c) (by omega) hd
    exact this.trans_eq (by rw [show n - c - 1 = n - (c + 1) by omega])
  · have := dim_inter_zeroLocus_ge f hL0 (tupleIdealD (fun i : Fin c => L i.succ) t) hT (n - c)
      (by omega) hd y
    exact (le_of_eq (by rw [show n - c - 1 = n - (c + 1) by omega])).trans this

theorem dim_cons_geD [IsProper f] (hL0 : Scheme.Modules.IsAmple X (L 0))
    {n : ℕ} (hcn : c + 2 ≤ n) (t : ∀ i : Fin c, Γ(L i.succ, ⊤)) (y : Γ(L 0, ⊤))
    (hGood : GI f (tupleIdealD (fun i : Fin c => L i.succ) t) ∧
      topologicalKrullDim (⋂ i, zeroLocus (L i.succ) (t i) : Set X) = ((n - c : ℕ) : WithBot ℕ∞)) :
    ((n - (c + 1) : ℕ) : WithBot ℕ∞) ≤
      topologicalKrullDim (⋂ i, zeroLocus (L i) ((Fin.cons y t : ∀ i, Γ(L i, ⊤)) i) : Set X) := by
  have hI : tupleIdealD L (Fin.cons y t : ∀ i, Γ(L i, ⊤)) =
      tupleIdealD (fun i : Fin c => L i.succ) t ⊔ zeroSchemeOfSection X (L 0) y := by
    rw [tupleIdealD_succ]; rfl
  rw [← support_tupleIdealD, hI, Scheme.IdealSheafData.support_sup]
  rw [← support_tupleIdealD] at hGood
  have hd : topologicalKrullDim ((tupleIdealD (fun i : Fin c => L i.succ) t).support : Set X) =
      ((n - c : ℕ) : WithBot ℕ∞) := hGood.2
  have := dim_inter_zeroLocus_ge f hL0 (tupleIdealD (fun i : Fin c => L i.succ) t)
    hGood.1.isIrreducible (n - c) (by omega) hd y
  exact (le_of_eq (by rw [show n - c - 1 = n - (c + 1) by omega])).trans this

end Step

/-! ### Induction -/

theorem isGeneral_goodD [Infinite k] [IsProper f] [GeometricallyIrreducible f] {n : ℕ}
    (hdim : topologicalKrullDim X = n) :
    ∀ (c : ℕ) (L : Fin c → X.Modules) [∀ i, IsInvertibleModule X (L i)]
      (_hL : ∀ i, Scheme.Modules.IsAmple X (L i)) (V : ∀ i, LinSys f (L i))
      [∀ i, FiniteDimensional k (V i)]
      (_hstep : ∀ (i : Fin c) (D : X.IdealSheafData), GI f D →
        (2 : WithBot ℕ∞) ≤ topologicalKrullDim (D.support : Set X) →
        IsGeneral (k := k) (V := V i) (fun y =>
          GI f (D ⊔ zeroSchemeOfSection X (L i) (sec y)) ∧
            ¬ (D.support : Set X) ⊆ zeroLocus (L i) (sec y))),
      c < n →
      IsGeneral (k := k) (V := ∀ i, V i) (fun t =>
        GI f (tupleIdealD L fun i => sec (t i)) ∧
        topologicalKrullDim (⋂ i, zeroLocus (L i) (sec (t i)) : Set X) =
          ((n - c : ℕ) : WithBot ℕ∞)) := by
  intro c
  induction c with
  | zero =>
    intro L _ hL V _ hstep _
    refine isGeneral_true _ (fun t => ⟨?_, ?_⟩)
    · have : tupleIdealD L (fun i => sec (t i)) = ⊥ := by simp [tupleIdealD]
      rw [this]; exact GI.bot
    · have : (⋂ i : Fin 0, zeroLocus (L i) (sec (t i)) : Set X) = Set.univ :=
        Set.iInter_of_empty _
      rw [this, Nat.sub_zero]
      exact (KLOS.topologicalKrullDim_eq_of_homeomorph (Homeomorph.Set.univ X)).trans hdim
  | succ c ih =>
    intro L _ hL V _ hstep hc
    have ih := ih (fun i : Fin c => L i.succ) (fun i => hL _) (fun i => V i.succ)
      (fun i D => hstep i.succ D) (by omega)
    have hU : ∀ t : ∀ i : Fin c, V i.succ,
        (GI f (tupleIdealD (fun i : Fin c => L i.succ) fun i => sec (t i)) ∧
          topologicalKrullDim (⋂ i, zeroLocus (L i.succ) (sec (t i)) : Set X) =
            ((n - c : ℕ) : WithBot ℕ∞)) →
        IsGeneral (k := k) (V := V 0) (fun y =>
          GI f (tupleIdealD (fun i : Fin c => L i.succ) (fun i => sec (t i)) ⊔
            zeroSchemeOfSection X (L 0) (sec y)) ∧
          ¬ ((tupleIdealD (fun i : Fin c => L i.succ) (fun i => sec (t i))).support : Set X) ⊆
            zeroLocus (L 0) (sec y)) := by
      intro t ht
      refine hstep 0 _ ht.1 ?_
      rw [support_tupleIdealD, ht.2]
      exact_mod_cast (by omega : 2 ≤ n - c)
    have hS := isGeneral_tuple_of_dense' f L V (n - (c + 1))
      (fun φ hφ hne => by
        obtain ⟨t, y, hφ', hQ₁, hQ⟩ := exists_good_consD _ ih _ hU hφ hne
        have e1 : (fun i => sec ((Fin.cons y t : ∀ i, V i) i)) =
            (Fin.cons (sec y) (fun i => sec (t i)) : ∀ i, Γ(L i, ⊤)) := by
          funext i
          refine Fin.cases ?_ (fun j => ?_) i <;> rfl
        have := step_pointwiseD L (hL 0) (by omega : c + 2 ≤ n) (fun i => sec (t i)) (sec y)
          hQ₁ hQ
        refine ⟨_, hφ', ?_, ?_⟩
        · rw [e1]; exact this.1
        · have e2 := congrArg (fun g : ∀ i, Γ(L i, ⊤) => (⋂ i, zeroLocus (L i) (g i) : Set X)) e1
          rw [e2]; exact le_of_eq this.2)
    have hT := IsGeneral.comap_surj (k := k) (V := ∀ i, V i) (W := ∀ i : Fin c, V i.succ)
      (tailLinD (k := k) (W := fun i => V i)) (tailLinD_surjective (k := k) (W := fun i => V i)) ih
    refine (hS.and hT).mono fun s ⟨⟨hGI, hle⟩, hGood⟩ => ⟨hGI, ?_⟩
    have hs : s = Fin.cons (s 0) (Fin.tail s) := (Fin.cons_self_tail s).symm
    refine le_antisymm hle ?_
    have e1 : (fun i => sec (s i)) =
        (Fin.cons (sec (s 0)) (fun i => sec (Fin.tail s i)) : ∀ i, Γ(L i, ⊤)) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    have := dim_cons_geD L (hL 0) (by omega : c + 2 ≤ n) (fun i => sec (Fin.tail s i)) (sec (s 0))
      hGood
    have e2 := congrArg (fun g : ∀ i, Γ(L i, ⊤) => (⋂ i, zeroLocus (L i) (g i) : Set X)) e1
    rw [e2]; exact this

end KLOS.Lsim.Dense.GeomIrred.Mixed

end
