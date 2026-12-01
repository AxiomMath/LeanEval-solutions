module

public import CFSG.LocalAnalysis.ComponentInitial.LinearHigherAutomorphismGeneration

/-!
# Socle / radical stabilisers for `PSL_n(K)` (helper file for `scheme_nonSemisimple`)

Order-theoretic socle `socP P` / radical `radP P` of a predicate on a complete lattice, their
transport under (anti-)isomorphisms, and the invariant-subspace API for subgroups of `SL_n(K)`.
-/

@[expose] public section

namespace NikolovSegal.MS.PSL

open CFSG.LocalAnalysis.ComponentInitial.LinearFlag Matrix CFSG.ComponentClassification

section Lattice

variable {α β : Type*} [CompleteLattice α] [CompleteLattice β]

/-- Sum of the minimal nonzero elements satisfying `P`. -/
def socP (P : α → Prop) : α :=
  sSup {a | P a ∧ a ≠ ⊥ ∧ ∀ b, P b → b ≤ a → b = ⊥ ∨ b = a}

/-- Intersection of the maximal proper elements satisfying `P`. -/
def radP (P : α → Prop) : α :=
  sInf {a | P a ∧ a ≠ ⊤ ∧ ∀ b, P b → a ≤ b → b = ⊤ ∨ b = a}

theorem socP_orderIso (Φ : α ≃o β) (P : α → Prop) (P' : β → Prop)
    (h : ∀ a, P' (Φ a) ↔ P a) : socP P' = Φ (socP P) := by
  unfold socP
  rw [map_sSup]
  congr 1
  ext b
  obtain ⟨a, rfl⟩ := Φ.surjective b
  simp only [Set.mem_setOf_eq, Set.mem_image]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨a, ⟨(h a).1 h1, fun h0 => h2 (by simp [h0]), fun c hc hca => ?_⟩, rfl⟩
    rcases h3 (Φ c) ((h c).2 hc) (Φ.le_iff_le.2 hca) with h4 | h4
    · left; exact Φ.injective (by simpa using h4)
    · right; exact Φ.injective h4
  · rintro ⟨a', ⟨h1, h2, h3⟩, he⟩
    obtain rfl : a' = a := Φ.injective he
    refine ⟨(h a').2 h1, fun h0 => h2 (Φ.injective (by simpa using h0)), fun c hc hca => ?_⟩
    obtain ⟨c', rfl⟩ := Φ.surjective c
    rcases h3 c' ((h c').1 hc) (Φ.le_iff_le.1 hca) with h4 | h4
    · left; simp [h4]
    · right; rw [h4]

theorem radP_orderIso (Φ : α ≃o β) (P : α → Prop) (P' : β → Prop)
    (h : ∀ a, P' (Φ a) ↔ P a) : radP P' = Φ (radP P) := by
  unfold radP
  rw [map_sInf]
  congr 1
  ext b
  obtain ⟨a, rfl⟩ := Φ.surjective b
  simp only [Set.mem_setOf_eq, Set.mem_image]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨a, ⟨(h a).1 h1, fun h0 => h2 (by simp [h0]), fun c hc hca => ?_⟩, rfl⟩
    rcases h3 (Φ c) ((h c).2 hc) (Φ.le_iff_le.2 hca) with h4 | h4
    · left; exact Φ.injective (by simpa using h4)
    · right; exact Φ.injective h4
  · rintro ⟨a', ⟨h1, h2, h3⟩, he⟩
    obtain rfl : a' = a := Φ.injective he
    refine ⟨(h a').2 h1, fun h0 => h2 (Φ.injective (by simpa using h0)), fun c hc hca => ?_⟩
    obtain ⟨c', rfl⟩ := Φ.surjective c
    rcases h3 c' ((h c').1 hc) (Φ.le_iff_le.1 hca) with h4 | h4
    · left; simp [h4]
    · right; rw [h4]

/-- Anti-isomorphisms swap socle and radical. -/
theorem socP_antiIso (Φ : α ≃o βᵒᵈ) (P : α → Prop) (P' : β → Prop)
    (h : ∀ a, P' (OrderDual.ofDual (Φ a)) ↔ P a) :
    socP P' = OrderDual.ofDual (Φ (radP P)) :=
  by
  have e := radP_orderIso (β := βᵒᵈ) Φ P (fun x => P' (OrderDual.ofDual x)) h
  exact e

theorem radP_antiIso (Φ : α ≃o βᵒᵈ) (P : α → Prop) (P' : β → Prop)
    (h : ∀ a, P' (OrderDual.ofDual (Φ a)) ↔ P a) :
    radP P' = OrderDual.ofDual (Φ (socP P)) :=
  by
  have e := socP_orderIso (β := βᵒᵈ) Φ P (fun x => P' (OrderDual.ofDual x)) h
  exact e

end Lattice


section Matrices

variable {n : ℕ} {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- The preimage of `L ≤ PSL_n(K)` in `SL_n(K)`. -/
def lift (L : Subgroup (projectiveSL n K)) : Subgroup (SpecialLinearGroup (Fin n) K) :=
  L.comap (proj n K)

/-- `W` is invariant under `H ≤ SL_n(K)`. -/
def IsInvSub (H : Subgroup (SpecialLinearGroup (Fin n) K)) (W : Submodule K (Fin n → K)) : Prop :=
  ∀ h ∈ H, ∀ v ∈ W, (h : Matrix (Fin n) (Fin n) K).mulVec v ∈ W

/-- `K^n` is a semisimple `H`-module: every invariant subspace has an invariant complement. -/
def IsSemisimpleRep (H : Subgroup (SpecialLinearGroup (Fin n) K)) : Prop :=
  ∀ W, IsInvSub H W → ∃ W', IsInvSub H W' ∧ IsCompl W W'

/-- The action of `g ∈ SL_n(K)` on `K^n`. -/
abbrev act (g : SpecialLinearGroup (Fin n) K) (v : Fin n → K) : Fin n → K :=
  (g : Matrix (Fin n) (Fin n) K).mulVec v

theorem act_mul (g h : SpecialLinearGroup (Fin n) K) (v : Fin n → K) :
    act (g * h) v = act g (act h v) := by
  simp [act, Matrix.mulVec_mulVec]

theorem act_one (v : Fin n → K) : act (1 : SpecialLinearGroup (Fin n) K) v = v := by
  simp [act]

theorem act_inv_act (g : SpecialLinearGroup (Fin n) K) (v : Fin n → K) :
    act g⁻¹ (act g v) = v := by
  rw [← act_mul, inv_mul_cancel, act_one]

theorem act_act_inv (g : SpecialLinearGroup (Fin n) K) (v : Fin n → K) :
    act g (act g⁻¹ v) = v := by
  rw [← act_mul, mul_inv_cancel, act_one]

/-- The stabiliser in `SL_n(K)` of a subspace. -/
def stabW (W : Submodule K (Fin n → K)) : Subgroup (SpecialLinearGroup (Fin n) K) where
  carrier := {g | ∀ v, act g v ∈ W ↔ v ∈ W}
  one_mem' := fun v => by simp [act_one]
  mul_mem' := fun {g h} hg hh v => by rw [act_mul, hg, hh]
  inv_mem' := fun {g} hg v => by
    have := hg (act g⁻¹ v)
    rw [act_act_inv] at this
    exact this.symm

theorem mem_stabW {W : Submodule K (Fin n → K)} {g : SpecialLinearGroup (Fin n) K} :
    g ∈ stabW W ↔ ∀ v, act g v ∈ W ↔ v ∈ W := Iff.rfl

/-- Invariance under a subgroup is containment in the stabiliser. -/
theorem isInvSub_iff (H : Subgroup (SpecialLinearGroup (Fin n) K)) (W : Submodule K (Fin n → K)) :
    IsInvSub H W ↔ H ≤ stabW W := by
  constructor
  · intro h g hg v
    refine ⟨fun hv => ?_, fun hv => h g hg v hv⟩
    have := h g⁻¹ (H.inv_mem hg) _ hv
    exact (act_inv_act g v) ▸ this
  · intro h g hg v hv
    exact (h hg v).2 hv

/-- The socle of `K^n` as an `H`-module. -/
noncomputable def soc (H : Subgroup (SpecialLinearGroup (Fin n) K)) : Submodule K (Fin n → K) :=
  socP (IsInvSub H)

/-- The radical of `K^n` as an `H`-module. -/
noncomputable def rad (H : Subgroup (SpecialLinearGroup (Fin n) K)) : Submodule K (Fin n → K) :=
  radP (IsInvSub H)

/-- Stabiliser of a pair of subspaces, projected to `PSL_n(K)`. -/
def XP (W₁ W₂ : Submodule K (Fin n → K)) : Subgroup (projectiveSL n K) :=
  (stabW W₁ ⊓ stabW W₂).map (proj n K)

/-- The scheme: stabiliser of `(soc, rad)` of `lift L`. -/
noncomputable def XL (L : Subgroup (projectiveSL n K)) : Subgroup (projectiveSL n K) :=
  XP (soc (lift L)) (rad (lift L))

theorem XP_comm (W₁ W₂ : Submodule K (Fin n → K)) : XP W₁ W₂ = XP W₂ W₁ := by
  unfold XP; rw [inf_comm]

theorem isInvSub_soc (H : Subgroup (SpecialLinearGroup (Fin n) K)) : IsInvSub H (soc H) := by
  intro g hg v hv
  have : soc H ≤ (soc H).comap (Matrix.mulVecLin (g : Matrix (Fin n) (Fin n) K)) := by
    apply sSup_le
    intro W hW w hw
    exact le_sSup hW (hW.1 g hg w hw)
  exact this hv

theorem isInvSub_rad (H : Subgroup (SpecialLinearGroup (Fin n) K)) : IsInvSub H (rad H) := by
  intro g hg v hv
  rw [rad, radP, Submodule.mem_sInf] at hv ⊢
  intro W hW
  exact hW.1 g hg v (hv W hW)

theorem le_XL (L : Subgroup (projectiveSL n K)) : L ≤ XL L := by
  intro l hl
  obtain ⟨g, rfl⟩ := proj_surjective n K l
  exact ⟨g, ⟨(isInvSub_iff _ _).1 (isInvSub_soc (lift L)) hl,
    (isInvSub_iff _ _).1 (isInvSub_rad (lift L)) hl⟩, rfl⟩



/-! ### Transport along automorphisms -/

/-- `γ` on `PSL` is induced by `e` on `SL`. -/
def Compat (e : MulAut (SpecialLinearGroup (Fin n) K)) (γ : MulAut (projectiveSL n K)) : Prop :=
  ∀ g, γ (proj n K g) = proj n K (e g)

theorem lift_map {e : MulAut (SpecialLinearGroup (Fin n) K)} {γ : MulAut (projectiveSL n K)}
    (hc : Compat e γ) (L : Subgroup (projectiveSL n K)) :
    lift (L.map γ.toMonoidHom) = (lift L).map e.toMonoidHom := by
  ext g
  rw [Subgroup.mem_map_equiv]
  change proj n K g ∈ L.map γ.toMonoidHom ↔ _
  rw [Subgroup.mem_map_equiv]
  have : γ.symm (proj n K g) = proj n K (e.symm g) := by
    rw [MulEquiv.symm_apply_eq, hc, MulEquiv.apply_symm_apply]
  rw [this]
  rfl

section transport

variable {e : MulAut (SpecialLinearGroup (Fin n) K)} {γ : MulAut (projectiveSL n K)}
  {Φ : Submodule K (Fin n → K) → Submodule K (Fin n → K)}

theorem stab_transport (ψ : (Fin n → K) ≃ (Fin n → K))
    (hmem : ∀ W u, u ∈ Φ W ↔ ψ u ∈ W) (g : SpecialLinearGroup (Fin n) K)
    (hcomm : ∀ u, ψ (act (e g) u) = act g (ψ u)) (W : Submodule K (Fin n → K)) :
    e g ∈ stabW (Φ W) ↔ g ∈ stabW W := by
  constructor
  · intro h u
    have := h (ψ.symm u)
    rw [hmem, hmem, hcomm, Equiv.apply_symm_apply] at this
    exact this
  · intro h v
    rw [hmem, hmem, hcomm]
    exact h _

theorem isInvSub_map (hΦ : ∀ g W, e g ∈ stabW (Φ W) ↔ g ∈ stabW W)
    (H : Subgroup (SpecialLinearGroup (Fin n) K)) (W : Submodule K (Fin n → K)) :
    IsInvSub (H.map e.toMonoidHom) (Φ W) ↔ IsInvSub H W := by
  rw [isInvSub_iff, isInvSub_iff]
  constructor
  · intro h g hg
    exact (hΦ g W).1 (h ⟨g, hg, rfl⟩)
  · rintro h _ ⟨g, hg, rfl⟩
    exact (hΦ g W).2 (h hg)

theorem map_stab2 (hΦ : ∀ g W, e g ∈ stabW (Φ W) ↔ g ∈ stabW W) (W₁ W₂ : Submodule K (Fin n → K)) :
    (stabW W₁ ⊓ stabW W₂).map e.toMonoidHom = stabW (Φ W₁) ⊓ stabW (Φ W₂) := by
  ext x
  rw [Subgroup.mem_map_equiv, Subgroup.mem_inf, Subgroup.mem_inf]
  have h1 := hΦ (e.symm x) W₁
  have h2 := hΦ (e.symm x) W₂
  rw [MulEquiv.apply_symm_apply] at h1 h2
  rw [h1, h2]

theorem XP_map (hc : Compat e γ) (hΦ : ∀ g W, e g ∈ stabW (Φ W) ↔ g ∈ stabW W)
    (W₁ W₂ : Submodule K (Fin n → K)) :
    XP (Φ W₁) (Φ W₂) = (XP W₁ W₂).map γ.toMonoidHom := by
  unfold XP
  rw [← map_stab2 hΦ, Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext g
  exact (hc g).symm

theorem XL_map_orderIso (hc : Compat e γ) (Ψ : Submodule K (Fin n → K) ≃o Submodule K (Fin n → K))
    (hΨ : ∀ g W, e g ∈ stabW (Ψ W) ↔ g ∈ stabW W) (L : Subgroup (projectiveSL n K)) :
    XL (L.map γ.toMonoidHom) = (XL L).map γ.toMonoidHom := by
  have hi := isInvSub_map (e := e) (Φ := Ψ) hΨ
  unfold XL
  rw [lift_map hc, soc, rad, socP_orderIso Ψ _ _ (hi _), radP_orderIso Ψ _ _ (hi _)]
  exact XP_map hc hΨ _ _

theorem XL_map_antiIso (hc : Compat e γ) 
    (Ψ : Submodule K (Fin n → K) ≃o (Submodule K (Fin n → K))ᵒᵈ)
    (hΨ : ∀ g W, e g ∈ stabW (OrderDual.ofDual (Ψ W)) ↔ g ∈ stabW W)
    (L : Subgroup (projectiveSL n K)) :
    XL (L.map γ.toMonoidHom) = (XL L).map γ.toMonoidHom := by
  have hi := isInvSub_map (e := e) (Φ := fun W => OrderDual.ofDual (Ψ W)) hΨ
  unfold XL
  rw [lift_map hc, soc, rad, socP_antiIso Ψ _ _ (hi _), radP_antiIso Ψ _ _ (hi _), XP_comm]
  exact XP_map (Φ := fun W => OrderDual.ofDual (Ψ W)) hc hΨ _ _

end transport


/-! ### The three generators -/

section conj

/-- Linear equivalence of `K^n` given by `A ∈ GL_n(K)`. -/
def glLinEquiv (A : GL (Fin n) K) : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
  LinearEquiv.ofLinear (Matrix.mulVecLin (A : Matrix (Fin n) (Fin n) K))
    (Matrix.mulVecLin ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))
    (LinearMap.ext fun v => by
      simp [Matrix.mulVec_mulVec, ← Units.val_mul])
    (LinearMap.ext fun v => by
      simp [Matrix.mulVec_mulVec, ← Units.val_mul])

theorem glLinEquiv_symm_apply (A : GL (Fin n) K) (v : Fin n → K) :
    (glLinEquiv A).symm v = ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).mulVec v := rfl

theorem conj_stab (A : GL (Fin n) K) (g : SpecialLinearGroup (Fin n) K)
    (W : Submodule K (Fin n → K)) :
    CatalogueBHigherLinearAction.slConjugation n K A g ∈
      stabW (Submodule.orderIsoMapComap (glLinEquiv A) W) ↔ g ∈ stabW W := by
  refine stab_transport (Φ := fun W => Submodule.orderIsoMapComap (glLinEquiv A) W)
    (glLinEquiv A).symm.toEquiv ?_ g ?_ W
  · intro W u
    simp [Submodule.orderIsoMapComap_apply', Submodule.mem_map_equiv]
  · intro u
    have h1 : ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * (A : Matrix (Fin n) (Fin n) K)
        = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    simp only [LinearEquiv.coe_toEquiv, glLinEquiv_symm_apply, act, coe_slConjugation,
      Matrix.mulVec_mulVec]
    congr 1
    simp [← mul_assoc, h1]

theorem XL_conj (A : GL (Fin n) K) (L : Subgroup (projectiveSL n K)) :
    XL (L.map (conjAut n K A).toMonoidHom) = (XL L).map (conjAut n K A).toMonoidHom :=
  XL_map_orderIso (e := CatalogueBHigherLinearAction.slConjugation n K A) (γ := conjAut n K A)
    (fun g => conjAut_proj A g) _ (fun g W => conj_stab A g W) L

end conj


section field

/-- Coordinatewise image of a subspace under a field automorphism `σ`. -/
def twist (σ : K ≃+* K) (W : Submodule K (Fin n → K)) : Submodule K (Fin n → K) where
  carrier := {u | (fun i => σ.symm (u i)) ∈ W}
  zero_mem' := by
    show (fun i => σ.symm ((0 : Fin n → K) i)) ∈ W
    have e : (fun i => σ.symm ((0 : Fin n → K) i)) = 0 := by ext; simp
    rw [e]; exact W.zero_mem
  add_mem' := fun {u v} hu hv => by
    show (fun i => σ.symm ((u + v) i)) ∈ W
    have e : (fun i => σ.symm ((u + v) i)) =
        (fun i => σ.symm (u i)) + fun i => σ.symm (v i) := by ext; simp
    rw [e]; exact W.add_mem hu hv
  smul_mem' := fun c u hu => by
    show (fun i => σ.symm ((c • u) i)) ∈ W
    have e : (fun i => σ.symm ((c • u) i)) = σ.symm c • fun i => σ.symm (u i) := by
      ext i; simp
    rw [e]; exact W.smul_mem _ hu

theorem mem_twist {σ : K ≃+* K} {W : Submodule K (Fin n → K)} {u : Fin n → K} :
    u ∈ twist σ W ↔ (fun i => σ.symm (u i)) ∈ W := Iff.rfl

/-- `twist` as an order isomorphism. -/
def twistIso (σ : K ≃+* K) : Submodule K (Fin n → K) ≃o Submodule K (Fin n → K) where
  toFun := twist σ
  invFun := twist σ.symm
  left_inv W := by
    ext u
    simp [mem_twist]
  right_inv W := by
    ext u
    simp [mem_twist]
  map_rel_iff' := by
    intro W W'
    constructor
    · intro h v hv
      have := h (show (fun i => σ (v i)) ∈ twist σ W from by simpa [mem_twist] using hv)
      simpa [mem_twist] using this
    · intro h u hu
      exact h hu
theorem field_stab (σ : K ≃+* K) (g : SpecialLinearGroup (Fin n) K) (W : Submodule K (Fin n → K)) :
    SpecialLinearGroup.map σ.toRingHom g ∈ stabW (twistIso σ W) ↔ g ∈ stabW W := by
  refine stab_transport (Φ := fun W => twistIso σ W)
    (e := CatalogueBHigherLinearField.slFieldAut (Fin n) K σ)
    ⟨fun u i => σ.symm (u i), fun u i => σ (u i),
      fun u => by ext; simp, fun u => by ext; simp⟩ ?_ g ?_ W
  · intro W u
    rfl
  · intro u
    ext i
    show σ.symm (∑ j, σ ((g : Matrix (Fin n) (Fin n) K) i j) * u j) =
      ∑ j, (g : Matrix (Fin n) (Fin n) K) i j * σ.symm (u j)
    rw [map_sum]
    simp

theorem XL_field (σ : K ≃+* K) (L : Subgroup (projectiveSL n K)) :
    XL (L.map (fieldAut n K σ).toMonoidHom) = (XL L).map (fieldAut n K σ).toMonoidHom :=
  XL_map_orderIso (e := CatalogueBHigherLinearField.slFieldAut (Fin n) K σ)
    (γ := fieldAut n K σ) (fun g => fieldAut_proj σ g) (twistIso σ)
    (fun g W => field_stab σ g W) L

end field


section dual

/-- Annihilator of a subspace under the standard dot product. -/
def perp (W : Submodule K (Fin n → K)) : Submodule K (Fin n → K) :=
  LinearMap.BilinForm.orthogonal (dotProductBilin K K : LinearMap.BilinForm K (Fin n → K)) W

theorem mem_perp {W : Submodule K (Fin n → K)} {u : Fin n → K} :
    u ∈ perp W ↔ ∀ w ∈ W, w ⬝ᵥ u = 0 := by
  simp [perp, LinearMap.BilinForm.mem_orthogonal_iff]

theorem perp_perp (W : Submodule K (Fin n → K)) : perp (perp W) = W := by
  apply LinearMap.BilinForm.orthogonal_orthogonal _ _ W
  · refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · ext i
      simpa using hx (Pi.single i 1)
    · ext i
      simpa using hy (Pi.single i 1)
  · intro x y h
    simpa [dotProduct_comm] using h

theorem perp_le_perp {W W' : Submodule K (Fin n → K)} (h : W ≤ W') : perp W' ≤ perp W :=
  fun _ hu => mem_perp.2 fun w hw => mem_perp.1 hu w (h hw)

/-- `perp` as an order anti-isomorphism. -/
def perpIso : Submodule K (Fin n → K) ≃o (Submodule K (Fin n → K))ᵒᵈ where
  toFun W := OrderDual.toDual (perp W)
  invFun W := perp (OrderDual.ofDual W)
  left_inv W := perp_perp W
  right_inv W := perp_perp (OrderDual.ofDual W)
  map_rel_iff' := by
    intro W W'
    constructor
    · intro h
      have := perp_le_perp (show perp W' ≤ perp W from h)
      rwa [perp_perp, perp_perp] at this
    · intro h
      exact perp_le_perp h

theorem dual_dot (g : SpecialLinearGroup (Fin n) K) (u v : Fin n → K) :
    act (CFSG.ComponentClassification.CatalogueBGraphForm.slGraphAut n K g) u ⬝ᵥ v =
      u ⬝ᵥ act g⁻¹ v := by
  simp only [act, CFSG.ComponentClassification.CatalogueBGraphForm.slGraphAut_matrix,
    Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

theorem stab_iff_pres (g : SpecialLinearGroup (Fin n) K) (W : Submodule K (Fin n → K)) :
    g ∈ stabW W ↔ (∀ w ∈ W, act g w ∈ W) ∧ ∀ w ∈ W, act g⁻¹ w ∈ W := by
  constructor
  · intro h
    exact ⟨fun w hw => (h w).2 hw, fun w hw => (stabW W).inv_mem h w |>.2 hw⟩
  · rintro ⟨h1, h2⟩ v
    refine ⟨fun hv => ?_, h1 v⟩
    have := h2 _ hv
    exact (act_inv_act g v) ▸ this

theorem perp_pres (h : SpecialLinearGroup (Fin n) K) (W : Submodule K (Fin n → K)) :
    (∀ u ∈ perp W, act (CFSG.ComponentClassification.CatalogueBGraphForm.slGraphAut n K h) u
      ∈ perp W)
      ↔ ∀ w ∈ W, act h⁻¹ w ∈ W := by
  constructor
  · intro H w hw
    rw [← perp_perp W]
    refine mem_perp.2 fun u hu => ?_
    rw [← dual_dot h, dotProduct_comm]
    exact mem_perp.1 (H u hu) w hw
  · intro H u hu
    refine mem_perp.2 fun w hw => ?_
    rw [dotProduct_comm, dual_dot, dotProduct_comm]
    exact mem_perp.1 hu _ (H w hw)

theorem dual_stab (g : SpecialLinearGroup (Fin n) K) (W : Submodule K (Fin n → K)) :
    CFSG.ComponentClassification.CatalogueBGraphForm.slGraphAut n K g ∈ stabW (perp W) ↔
      g ∈ stabW W := by
  rw [stab_iff_pres, stab_iff_pres, perp_pres, ← map_inv, perp_pres, inv_inv]
  tauto

theorem XL_dual (L : Subgroup (projectiveSL n K)) :
    XL (L.map (dualAut n K).toMonoidHom) = (XL L).map (dualAut n K).toMonoidHom :=
  XL_map_antiIso (e := CFSG.ComponentClassification.CatalogueBGraphForm.slGraphAut n K)
    (γ := dualAut n K) (fun g => dualAut_proj g) perpIso (fun g W => dual_stab g W) L

end dual


/-! ### Naturality for all automorphisms -/

/-- `XL` commutes with the automorphism `γ`. -/
def XLNat (γ : MulAut (projectiveSL n K)) : Prop :=
  ∀ L : Subgroup (projectiveSL n K), XL (L.map γ.toMonoidHom) = (XL L).map γ.toMonoidHom

theorem map_mul_aut (γ₁ γ₂ : MulAut (projectiveSL n K)) (L : Subgroup (projectiveSL n K)) :
    L.map (γ₁ * γ₂).toMonoidHom = (L.map γ₂.toMonoidHom).map γ₁.toMonoidHom := by
  rw [Subgroup.map_map]
  rfl

theorem XLNat.mul {γ₁ γ₂ : MulAut (projectiveSL n K)} (h₁ : XLNat γ₁) (h₂ : XLNat γ₂) :
    XLNat (γ₁ * γ₂) := fun L => by
  rw [map_mul_aut, map_mul_aut, h₁, h₂]

theorem XLNat.one : XLNat (1 : MulAut (projectiveSL n K)) := fun L => by
  have : (1 : MulAut (projectiveSL n K)).toMonoidHom = MonoidHom.id _ := rfl
  rw [this, Subgroup.map_id, Subgroup.map_id]

theorem XLNat.all (hn : 3 ≤ n) (α : MulAut (projectiveSL n K)) : XLNat α := by
  obtain ⟨-, h⟩ := automorphism_generation (K := K) hn
  obtain ⟨A, σ, ε, hε, rfl⟩ := h α
  refine XLNat.mul (XLNat.mul (fun L => XL_conj A L) (fun L => XL_field σ L)) ?_
  interval_cases ε
  · rw [pow_zero]; exact XLNat.one
  · rw [pow_one]; exact fun L => XL_dual L

theorem XL_fixed (hn : 3 ≤ n) (α : MulAut (projectiveSL n K)) (L : Subgroup (projectiveSL n K))
    (hL : L.map α.toMonoidHom = L) : (XL L).map α.toMonoidHom = XL L := by
  rw [← XLNat.all hn α L, hL]


/-! ### `XL L ≠ ⊤` -/

section irreducible

theorem act_transvection (i j : Fin n) (hij : i ≠ j) (c : K) (v : Fin n → K) :
    act ⟨Matrix.transvection i j c, Matrix.det_transvection_of_ne i j hij c⟩ v =
      v + (c * v j) • Pi.single i 1 := by
  simp [act, Matrix.transvection, Matrix.add_mulVec, Matrix.single_mulVec_eq]

/-- `SL_n(K)` acts irreducibly on `K^n` (`n ≥ 2`). -/
theorem eq_top_of_isInvSub_top (hn : 2 ≤ n) (W : Submodule K (Fin n → K))
    (hW : IsInvSub (⊤ : Subgroup (SpecialLinearGroup (Fin n) K)) W) (hne : W ≠ ⊥) : W = ⊤ := by
  haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra h
    push Not at h
    exact hv0 (funext h)
  obtain ⟨i, hij⟩ := exists_ne j
  have hA : (Pi.single i 1 : Fin n → K) ∈ W := by
    have := hW _ (Subgroup.mem_top ⟨Matrix.transvection i j (v j)⁻¹,
      Matrix.det_transvection_of_ne i j hij _⟩) v hv
    change act ⟨Matrix.transvection i j (v j)⁻¹,
      Matrix.det_transvection_of_ne i j hij _⟩ v ∈ W at this
    rw [act_transvection i j hij] at this
    have h2 := W.sub_mem this hv
    have : v + ((v j)⁻¹ * v j) • (Pi.single i 1 : Fin n → K) - v = Pi.single i 1 := by
      rw [inv_mul_cancel₀ hj]; simp
    rw [← this]
    exact h2
  have hB : ∀ k, k ≠ i → (Pi.single k 1 : Fin n → K) ∈ W := by
    intro k hk
    have := hW _ (Subgroup.mem_top ⟨Matrix.transvection k i 1,
      Matrix.det_transvection_of_ne k i hk _⟩) _ hA
    change act ⟨Matrix.transvection k i 1,
      Matrix.det_transvection_of_ne k i hk _⟩ (Pi.single i 1) ∈ W at this
    rw [act_transvection k i hk] at this
    have h2 := W.sub_mem this hA
    have : (Pi.single i 1 : Fin n → K) + (1 * (Pi.single i 1 : Fin n → K) i) •
        (Pi.single k 1 : Fin n → K) - Pi.single i 1 = Pi.single k 1 := by simp
    rw [← this]
    exact h2
  rw [eq_top_iff]
  intro u _
  rw [← Finset.univ_sum_single u]
  refine W.sum_mem fun k _ => ?_
  have e : (Pi.single k (u k) : Fin n → K) = u k • (Pi.single k 1 : Fin n → K) := by
    ext l; simp [Pi.single_apply]
  rw [e]
  by_cases hk : k = i
  · subst hk
    exact W.smul_mem _ hA
  · exact W.smul_mem _ (hB k hk)

end irreducible


section socle

variable (H : Subgroup (SpecialLinearGroup (Fin n) K))

theorem isInvSub_top : IsInvSub H ⊤ := fun _ _ _ _ => Submodule.mem_top

theorem isInvSub_sup {W₁ W₂ : Submodule K (Fin n → K)} (h₁ : IsInvSub H W₁) (h₂ : IsInvSub H W₂) :
    IsInvSub H (W₁ ⊔ W₂) := by
  intro g hg v hv
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
  rw [Matrix.mulVec_add]
  exact Submodule.add_mem_sup (h₁ g hg a ha) (h₂ g hg b hb)

theorem isInvSub_inf {W₁ W₂ : Submodule K (Fin n → K)} (h₁ : IsInvSub H W₁) (h₂ : IsInvSub H W₂) :
    IsInvSub H (W₁ ⊓ W₂) :=
  fun g hg v hv => ⟨h₁ g hg v hv.1, h₂ g hg v hv.2⟩

theorem soc_ne_bot (hn : 1 ≤ n) : soc H ≠ ⊥ := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hS : {W : Submodule K (Fin n → K) | IsInvSub H W ∧ W ≠ ⊥}.Nonempty := by
    refine ⟨⊤, isInvSub_top H, ?_⟩
    exact top_ne_bot
  obtain ⟨W, ⟨hW1, hW2⟩, hmin⟩ := wellFounded_lt.has_min _ hS
  intro hbot
  have hle : W ≤ soc H := by
    apply le_sSup
    refine ⟨hW1, hW2, fun W' hW' hle => ?_⟩
    by_cases h0 : W' = ⊥
    · exact Or.inl h0
    · right
      by_contra hne
      exact hmin W' ⟨hW', h0⟩ (lt_of_le_of_ne hle hne)
  rw [hbot] at hle
  exact hW2 (le_bot_iff.1 hle)

/-- If the socle is everything, `K^n` is semisimple. -/
theorem isSemisimpleRep_of_soc_eq_top (hs : soc H = ⊤) : IsSemisimpleRep H := by
  intro W hW
  have hS : {W' : Submodule K (Fin n → K) | IsInvSub H W' ∧ Disjoint W W'}.Nonempty :=
    ⟨⊥, fun _ _ _ hv => by
      rw [(Submodule.mem_bot K).1 hv]; simp, disjoint_bot_right⟩
  obtain ⟨W', ⟨hW'1, hW'2⟩, hmax⟩ := (wellFounded_gt (α := Submodule K (Fin n → K))).has_min _ hS
  refine ⟨W', hW'1, hW'2, ?_⟩
  rw [codisjoint_iff, eq_top_iff]
  by_contra hlt
  have hnle : ¬ soc H ≤ W ⊔ W' := by rwa [hs]
  obtain ⟨M, hM, hMle⟩ : ∃ M, (IsInvSub H M ∧ M ≠ ⊥ ∧ ∀ b, IsInvSub H b → b ≤ M → b = ⊥ ∨ b = M) ∧
      ¬ M ≤ W ⊔ W' := by
    by_contra hcon
    push Not at hcon
    exact hnle (sSup_le fun M hM => hcon M hM)
  have hinf : M ⊓ (W ⊔ W') = ⊥ := by
    rcases hM.2.2 _ (isInvSub_inf H hM.1 (isInvSub_sup H hW hW'1)) inf_le_left with h | h
    · exact h
    · exact absurd (h ▸ inf_le_right) hMle
  apply hmax (W' ⊔ M) ⟨isInvSub_sup H hW'1 hM.1, ?_⟩
  · refine lt_of_le_of_ne le_sup_left fun h => hMle ?_
    have : M ≤ W' := h ▸ le_sup_right
    exact this.trans le_sup_right
  · rw [disjoint_iff, eq_bot_iff]
    intro x hx
    obtain ⟨hxW, hx2⟩ := hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx2
    have hb' : b ∈ W ⊔ W' := by
      have : b = (a + b) - a := by abel
      rw [this]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left hxW) (Submodule.mem_sup_right ha)
    have hb0 : b = 0 := by
      have : b ∈ M ⊓ (W ⊔ W') := ⟨hb, hb'⟩
      rw [hinf] at this
      exact (Submodule.mem_bot K).1 this
    subst hb0
    have : a + 0 ∈ W ⊓ W' := ⟨hxW, by simpa using ha⟩
    rw [hW'2.eq_bot] at this
    exact this

end socle


section notTop

theorem eq_bot_or_eq_top_of_isInvSub (hn : 2 ≤ n) {W : Submodule K (Fin n → K)}
    (hW : IsInvSub (⊤ : Subgroup (SpecialLinearGroup (Fin n) K)) W) : W = ⊥ ∨ W = ⊤ := by
  by_cases h : W = ⊥
  · exact Or.inl h
  · exact Or.inr (eq_top_of_isInvSub_top hn W hW h)

theorem scalars_le_stabW (W : Submodule K (Fin n → K)) : scalars n K ≤ stabW W := by
  rintro s ⟨c, -, hs⟩ v
  have : act s v = (c : K) • v := by
    simp [act, hs, Matrix.scalar_apply, Matrix.mulVec_smul]
  rw [this]
  constructor
  · intro h
    have := W.smul_mem ((c⁻¹ : Kˣ) : K) h
    rwa [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at this
  · exact fun h => W.smul_mem _ h

theorem mem_stab_of_XP_eq_top {W₁ W₂ : Submodule K (Fin n → K)} (hX : XP W₁ W₂ = ⊤)
    (g : SpecialLinearGroup (Fin n) K) : g ∈ stabW W₁ ⊓ stabW W₂ := by
  have : proj n K g ∈ XP W₁ W₂ := hX ▸ Subgroup.mem_top _
  obtain ⟨g', hg', he⟩ := this
  have h1 : g'⁻¹ * g ∈ scalars n K := by
    rw [← proj_eq_one_iff, map_mul, map_inv, he, inv_mul_cancel]
  have : g = g' * (g'⁻¹ * g) := by simp
  rw [this]
  exact mul_mem hg' ⟨scalars_le_stabW W₁ h1, scalars_le_stabW W₂ h1⟩

theorem XL_ne_top (hn : 3 ≤ n) (L : Subgroup (projectiveSL n K)) (hL : ¬ IsSemisimpleRep (lift L)) :
    XL L ≠ ⊤ := by
  intro hX
  have h1 : IsInvSub (⊤ : Subgroup (SpecialLinearGroup (Fin n) K)) (soc (lift L)) := by
    rw [isInvSub_iff]
    intro g _
    exact (mem_stab_of_XP_eq_top hX g).1
  rcases (eq_bot_or_eq_top_of_isInvSub (by omega) h1) with h | h
  · exact soc_ne_bot (lift L) (by omega) h
  · exact hL (isSemisimpleRep_of_soc_eq_top _ h)

end notTop


/-! ### Orbits of pairs of subspaces -/

section orbits

section generic

variable {F : Type*} [Field F] {V V' : Type*} [AddCommGroup V] [Module F V] [AddCommGroup V']
  [Module F V'] [FiniteDimensional F V] [FiniteDimensional F V']

/-- Gluing equivalences along complementary decompositions. -/
theorem exists_equiv_of_isCompl {p q : Submodule F V} {p' q' : Submodule F V'}
    (h : IsCompl p q) (h' : IsCompl p' q') (g₁ : p ≃ₗ[F] p') (g₂ : q ≃ₗ[F] q') :
    ∃ e : V ≃ₗ[F] V', (∀ x : p, e x = g₁ x) ∧ ∀ y : q, e y = g₂ y := by
  refine ⟨(((Submodule.prodEquivOfIsCompl p q h).symm.trans (LinearEquiv.prodCongr g₁ g₂)).trans
    (Submodule.prodEquivOfIsCompl p' q' h')), ?_, ?_⟩
  · intro x
    simp [Submodule.prodEquivOfIsCompl_symm_apply_left]
  · intro y
    simp [Submodule.prodEquivOfIsCompl_symm_apply_right]

/-- Extension of an isomorphism of subspaces to the ambient spaces of equal dimension. -/
theorem exists_equiv_extend (U : Submodule F V) (U' : Submodule F V') (f : U ≃ₗ[F] U')
    (hV : Module.finrank F V = Module.finrank F V') :
    ∃ e : V ≃ₗ[F] V', ∀ u : U, e u = f u := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl U
  obtain ⟨C', hC'⟩ := Submodule.exists_isCompl U'
  have h1 := Submodule.finrank_add_eq_of_isCompl hC
  have h2 := Submodule.finrank_add_eq_of_isCompl hC'
  have hf : Module.finrank F U = Module.finrank F U' := f.finrank_eq
  have hCC : Module.finrank F C = Module.finrank F C' := by omega
  obtain ⟨e, he, -⟩ := exists_equiv_of_isCompl hC hC' f (LinearEquiv.ofFinrankEq C C' hCC)
  exact ⟨e, he⟩

theorem exists_sub_compl {I W : Submodule F V} (h : I ≤ W) :
    ∃ C, C ≤ W ∧ Disjoint I C ∧ I ⊔ C = W := by
  obtain ⟨C₀, hC₀⟩ := Submodule.exists_isCompl I
  refine ⟨C₀ ⊓ W, inf_le_right, ?_, ?_⟩
  · exact (hC₀.disjoint).mono_right inf_le_left
  · rw [← sup_inf_assoc_of_le C₀ h, hC₀.sup_eq_top, top_inf_eq]

theorem finrank_add_of_disjoint_sup {I C W : Submodule F V} (hd : Disjoint I C) (hs : I ⊔ C = W) :
    Module.finrank F I + Module.finrank F C = Module.finrank F W := by
  have := Submodule.finrank_sup_add_finrank_inf_eq I C
  rw [hd.eq_bot, finrank_bot, hs] at this
  omega

theorem exists_adapted (W₁ W₂ : Submodule F V) :
    ∃ C E : Submodule F V, C ≤ W₂ ∧ Disjoint (W₁ ⊓ W₂) C ∧ (W₁ ⊓ W₂) ⊔ C = W₂ ∧
      IsCompl W₁ (C ⊔ E) := by
  obtain ⟨C, hC1, hC2, hC3⟩ := exists_sub_compl (inf_le_right : W₁ ⊓ W₂ ≤ W₂)
  obtain ⟨E, hE⟩ := Submodule.exists_isCompl (W₁ ⊔ W₂)
  refine ⟨C, E, hC1, hC2, hC3, ?_, ?_⟩
  · rw [disjoint_iff, eq_bot_iff]
    intro x hx
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨c, hc, ε, hε, rfl⟩ := Submodule.mem_sup.1 hx2
    have hεS : ε ∈ W₁ ⊔ W₂ := by
      have : ε = (c + ε) - c := by abel
      rw [this]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left hx1)
        (Submodule.mem_sup_right (hC1 hc))
    have hε0 : ε = 0 := by
      have : ε ∈ (W₁ ⊔ W₂) ⊓ E := ⟨hεS, hε⟩
      rw [hE.inf_eq_bot] at this
      exact (Submodule.mem_bot F).1 this
    subst hε0
    have hcI : c ∈ (W₁ ⊓ W₂) ⊓ C := by
      refine ⟨⟨by simpa using hx1, hC1 hc⟩, hc⟩
    rw [hC2.eq_bot] at hcI
    simp [(Submodule.mem_bot F).1 hcI]
  · rw [codisjoint_iff, ← sup_assoc]
    have : W₁ ⊔ C = W₁ ⊔ W₂ := by
      apply le_antisymm
      · exact sup_le_sup_left (hC1) _
      · refine sup_le le_sup_left ?_
        rw [← hC3]
        exact sup_le (inf_le_left.trans le_sup_left) le_sup_right
    rw [this, hE.sup_eq_top]

theorem finrank_comap_subtype {W I : Submodule F V} (h : I ≤ W) :
    Module.finrank F (I.comap W.subtype) = Module.finrank F I :=
  (Submodule.comapSubtypeEquivOfLe h).finrank_eq

/-- Extend an isomorphism `I ≃ I'` (`I ≤ W`, `I' ≤ W'`) to `W ≃ W'` preserving `I ↦ I'`. -/
theorem exists_equiv_extend_sub {W W' I I' : Submodule F V} (hI : I ≤ W) (hI' : I' ≤ W')
    (hW : Module.finrank F W = Module.finrank F W')
    (hII : Module.finrank F I = Module.finrank F I') :
    ∃ g : W ≃ₗ[F] W', ∀ x : V, ∀ hx : x ∈ I, ∃ y, (g ⟨x, hI hx⟩ : V) = y ∧ y ∈ I' := by
  have e1 := finrank_comap_subtype hI
  have e2 := finrank_comap_subtype hI'
  let f : I.comap W.subtype ≃ₗ[F] I'.comap W'.subtype :=
    LinearEquiv.ofFinrankEq _ _ (by rw [e1, e2, hII])
  obtain ⟨g, hg⟩ := exists_equiv_extend _ _ f hW
  refine ⟨g, fun x hx => ⟨_, rfl, ?_⟩⟩
  have := hg ⟨⟨x, hI hx⟩, hx⟩
  have h2 : g ⟨x, hI hx⟩ = ((f ⟨⟨x, hI hx⟩, hx⟩ : I'.comap W'.subtype) : W') := this
  rw [h2]
  exact (f ⟨⟨x, hI hx⟩, hx⟩).2

/-- Pairs of subspaces with the same `(dim, dim, dim ∩)` are `GL`-equivalent. -/
theorem exists_equiv_pair (W₁ W₂ W₁' W₂' : Submodule F V)
    (h1 : Module.finrank F W₁ = Module.finrank F W₁')
    (h2 : Module.finrank F W₂ = Module.finrank F W₂')
    (h12 : Module.finrank F ↥(W₁ ⊓ W₂) = Module.finrank F ↥(W₁' ⊓ W₂')) :
    ∃ e : V ≃ₗ[F] V, W₁.map (e : V →ₗ[F] V) = W₁' ∧ W₂.map (e : V →ₗ[F] V) = W₂' := by
  obtain ⟨C, E, hC1, hC2, hC3, hY⟩ := exists_adapted W₁ W₂
  obtain ⟨C', E', hC1', hC2', hC3', hY'⟩ := exists_adapted W₁' W₂'
  have hCC : Module.finrank F C = Module.finrank F C' := by
    have a := finrank_add_of_disjoint_sup hC2 hC3
    have b := finrank_add_of_disjoint_sup hC2' hC3'
    omega
  have hYY : Module.finrank F ↥(C ⊔ E) = Module.finrank F ↥(C' ⊔ E') := by
    have a := Submodule.finrank_add_eq_of_isCompl hY
    have b := Submodule.finrank_add_eq_of_isCompl hY'
    omega
  obtain ⟨g₁, hg₁⟩ := exists_equiv_extend_sub (inf_le_left : W₁ ⊓ W₂ ≤ W₁)
    (inf_le_left : W₁' ⊓ W₂' ≤ W₁') h1 h12
  obtain ⟨g₂, hg₂⟩ := exists_equiv_extend_sub (le_sup_left : C ≤ C ⊔ E)
    (le_sup_left : C' ≤ C' ⊔ E') hYY hCC
  obtain ⟨e, he₁, he₂⟩ := exists_equiv_of_isCompl hY hY' g₁ g₂
  have k1 : W₁.map (e : V →ₗ[F] V) ≤ W₁' := by
    rintro _ ⟨x, hx, rfl⟩
    have := he₁ ⟨x, hx⟩
    change e x ∈ W₁'
    rw [show e x = (g₁ ⟨x, hx⟩ : V) from this]
    exact (g₁ ⟨x, hx⟩).2
  have kI : (W₁ ⊓ W₂).map (e : V →ₗ[F] V) ≤ W₁' ⊓ W₂' := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hy'⟩ := hg₁ x hx
    have := he₁ ⟨x, hx.1⟩
    change e x ∈ W₁' ⊓ W₂'
    rw [show e x = (g₁ ⟨x, hx.1⟩ : V) from this, hy]
    exact hy'
  have kC : C.map (e : V →ₗ[F] V) ≤ C' := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hy'⟩ := hg₂ x hx
    have := he₂ ⟨x, Submodule.mem_sup_left hx⟩
    change e x ∈ C'
    rw [show e x = (g₂ ⟨x, Submodule.mem_sup_left hx⟩ : V) from this, hy]
    exact hy'
  refine ⟨e, ?_, ?_⟩
  · refine Submodule.eq_of_le_of_finrank_eq k1 ?_
    rw [LinearEquiv.finrank_map_eq]
    exact h1
  · have k2 : W₂.map (e : V →ₗ[F] V) ≤ W₂' := by
      rw [← hC3, Submodule.map_sup, ← hC3']
      exact sup_le_sup kI kC
    refine Submodule.eq_of_le_of_finrank_eq k2 ?_
    rw [LinearEquiv.finrank_map_eq]
    exact h2

end generic


/-- Every linear automorphism of `K^n` comes from a matrix in `GL_n(K)`. -/
theorem exists_gl_of_linearEquiv (e : (Fin n → K) ≃ₗ[K] (Fin n → K)) :
    ∃ A : GL (Fin n) K, glLinEquiv A = e := by
  refine ⟨⟨LinearMap.toMatrix' (e : (Fin n → K) →ₗ[K] (Fin n → K)),
    LinearMap.toMatrix' (e.symm : (Fin n → K) →ₗ[K] (Fin n → K)), ?_, ?_⟩, ?_⟩
  · rw [← LinearMap.toMatrix'_mul]
    have : (e : (Fin n → K) →ₗ[K] (Fin n → K)) * (e.symm : (Fin n → K) →ₗ[K] (Fin n → K)) = 1 := by
      ext v; simp
    rw [this, LinearMap.toMatrix'_one]
  · rw [← LinearMap.toMatrix'_mul]
    have : (e.symm : (Fin n → K) →ₗ[K] (Fin n → K)) * (e : (Fin n → K) →ₗ[K] (Fin n → K)) = 1 := by
      ext v; simp
    rw [this, LinearMap.toMatrix'_one]
  · ext v : 1
    simp [glLinEquiv]

/-- Typing data of the pair `(soc, rad)`. -/
noncomputable def typ (L : Subgroup (projectiveSL n K)) : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) :=
  (⟨Module.finrank K (soc (lift L)), Nat.lt_succ_of_le (by
      simpa using Submodule.finrank_le (soc (lift L)))⟩,
   ⟨Module.finrank K (rad (lift L)), Nat.lt_succ_of_le (by
      simpa using Submodule.finrank_le (rad (lift L)))⟩,
   ⟨Module.finrank K ↥(soc (lift L) ⊓ rad (lift L)), Nat.lt_succ_of_le (by
      simpa using Submodule.finrank_le (soc (lift L) ⊓ rad (lift L)))⟩)

theorem exists_conj_XP (W₁ W₂ W₁' W₂' : Submodule K (Fin n → K))
    (h1 : Module.finrank K W₁ = Module.finrank K W₁')
    (h2 : Module.finrank K W₂ = Module.finrank K W₂')
    (h12 : Module.finrank K ↥(W₁ ⊓ W₂) = Module.finrank K ↥(W₁' ⊓ W₂')) :
    ∃ α : MulAut (projectiveSL n K), (XP W₁ W₂).map α.toMonoidHom = XP W₁' W₂' := by
  obtain ⟨e, he1, he2⟩ := exists_equiv_pair W₁ W₂ W₁' W₂' h1 h2 h12
  obtain ⟨A, rfl⟩ := exists_gl_of_linearEquiv e
  refine ⟨conjAut n K A, ?_⟩
  have := XP_map (e := CatalogueBHigherLinearAction.slConjugation n K A) (γ := conjAut n K A)
    (Φ := fun W => Submodule.orderIsoMapComap (glLinEquiv A) W)
    (fun g => conjAut_proj A g) (fun g W => conj_stab A g W) W₁ W₂
  rw [← this]
  have hm : ∀ W : Submodule K (Fin n → K),
      Submodule.orderIsoMapComap (glLinEquiv A) W = W.map (glLinEquiv A : _ →ₗ[K] _) := fun W => by
    rw [Submodule.orderIsoMapComap_apply', Submodule.comap_equiv_eq_map_symm]
    rfl
  rw [hm, hm, he1, he2]

theorem exists_conj_XL (L L' : Subgroup (projectiveSL n K)) (h : typ L = typ L') :
    ∃ α : MulAut (projectiveSL n K), (XL L').map α.toMonoidHom = XL L := by
  simp only [typ, Prod.mk.injEq, Fin.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  exact exists_conj_XP _ _ _ _ h1.symm h2.symm h3.symm

end orbits

end Matrices

end NikolovSegal.MS.PSL
