module

public import LeanEval.FiveTransitive.HeisRad

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

attribute [local instance] commutatorElement

/-- Heisenberg radical data with root groups `x i : V i → K` over a finite-dimensional `F`-space
`V i` (the root groups of a σ-orbit of roots), paired by `b i : V i × V (par i) → F`. -/
structure HRV (K F I : Type) [Group K] [Field F] [DecidableEq I] (V : I → Type)
    [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)] where
  par : I → I
  hpar : ∀ i, par (par i) = i
  x : ∀ i, Multiplicative (V i) →* K
  z : Multiplicative F →* K
  hz : Function.Injective z
  b : ∀ i, V i →ₗ[F] V (par i) →ₗ[F] F
  hcomm : ∀ i (a : V i) (c : V (par i)),
    ⁅x i (Multiplicative.ofAdd a), x (par i) (Multiplicative.ofAdd c)⁆ =
      z (Multiplicative.ofAdd (b i a c))
  hcomm' : ∀ i j, j ≠ par i → ∀ (a : V i) (c : V j),
    ⁅x i (Multiplicative.ofAdd a), x j (Multiplicative.ofAdd c)⁆ = 1
  hzc : ∀ i a c, Commute (x i a) (z c)

namespace HRV

variable {K F I : Type} [Group K] [Field F] [DecidableEq I] {V : I → Type}
  [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)] (D : HRV K F I V)

abbrev X (k : I) (a : V k) : K := D.x k (Multiplicative.ofAdd a)
abbrev Zc (c : F) : K := D.z (Multiplicative.ofAdd c)

@[expose] def gens : Set K := Set.range D.z ∪ ⋃ i, Set.range (D.x i)
@[expose] def E : Subgroup K := Subgroup.closure D.gens
@[expose] def Z : Subgroup K := D.z.range

theorem Zc_add (a b : F) : D.Zc (a + b) = D.Zc a * D.Zc b := by
  simp [Zc, ofAdd_add]

theorem Zc_zero : D.Zc 0 = 1 := by simp [Zc]

theorem Zc_inj {a b : F} (h : D.Zc a = D.Zc b) : a = b :=
  Multiplicative.ofAdd.injective (D.hz h)

theorem Zc_neg (c : F) : D.Zc (-c) = (D.Zc c)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← D.Zc_add, neg_add_cancel, D.Zc_zero])

theorem Zc_mem_gens (c : F) : D.Zc c ∈ D.gens := Or.inl ⟨_, rfl⟩

theorem X_mem_gens (k : I) (a : V k) : D.X k a ∈ D.gens :=
  Or.inr (Set.mem_iUnion.2 ⟨k, ⟨_, rfl⟩⟩)

theorem Zc_mem_E (c : F) : D.Zc c ∈ D.E := Subgroup.subset_closure (D.Zc_mem_gens c)
theorem X_mem_E (k : I) (a : V k) : D.X k a ∈ D.E := Subgroup.subset_closure (D.X_mem_gens k a)
theorem Zc_mem_Z (c : F) : D.Zc c ∈ D.Z := ⟨_, rfl⟩

theorem Z_le_E : D.Z ≤ D.E := by
  rintro _ ⟨c, rfl⟩
  exact D.Zc_mem_E (Multiplicative.toAdd c)

theorem mem_Z_iff {g : K} : g ∈ D.Z ↔ ∃ c : F, g = D.Zc c := by
  constructor
  · rintro ⟨c, rfl⟩; exact ⟨Multiplicative.toAdd c, rfl⟩
  · rintro ⟨c, rfl⟩; exact D.Zc_mem_Z c

theorem comm_ZcZc (c d : F) : Commute (D.Zc c) (D.Zc d) := by
  show D.Zc c * D.Zc d = D.Zc d * D.Zc c
  rw [← D.Zc_add, ← D.Zc_add, add_comm]

theorem comm_gens_Zc {s : K} (hs : s ∈ D.gens) (c : F) : Commute s (D.Zc c) := by
  rcases hs with ⟨d, rfl⟩ | hs
  · exact D.comm_ZcZc (Multiplicative.toAdd d) c
  · obtain ⟨i, a, rfl⟩ := Set.mem_iUnion.1 hs
    exact D.hzc i a _

theorem central : ∀ e ∈ D.E, ∀ c ∈ D.Z, Commute e c := by
  rintro e he c hc
  obtain ⟨c, rfl⟩ := D.mem_Z_iff.1 hc
  refine Subgroup.closure_induction (p := fun e _ => Commute e (D.Zc c)) ?_ ?_ ?_ ?_ he
  · intro s hs; exact D.comm_gens_Zc hs c
  · exact Commute.one_left _
  · intro a b _ _ ha hb; exact ha.mul_left hb
  · intro a _ ha; exact ha.inv_left

theorem gens_comm : ∀ s ∈ D.gens, ∀ t ∈ D.gens, ⁅s, t⁆ ∈ D.Z := by
  intro s hs t ht
  by_cases ht' : t ∈ Set.range D.z
  · obtain ⟨d, rfl⟩ := ht'
    change ⁅s, D.Zc (Multiplicative.toAdd d)⁆ ∈ D.Z
    rw [comm_eq_one (D.comm_gens_Zc hs _)]; exact D.Z.one_mem
  by_cases hs' : s ∈ Set.range D.z
  · obtain ⟨d, rfl⟩ := hs'
    change ⁅D.Zc (Multiplicative.toAdd d), t⁆ ∈ D.Z
    rw [comm_eq_one (D.comm_gens_Zc ht _).symm]; exact D.Z.one_mem
  have hs := hs.resolve_left hs'
  have ht := ht.resolve_left ht'
  obtain ⟨i, a, rfl⟩ := Set.mem_iUnion.1 hs
  obtain ⟨j, c, rfl⟩ := Set.mem_iUnion.1 ht
  by_cases h : j = D.par i
  · subst h
    have := D.hcomm i (Multiplicative.toAdd a) (Multiplicative.toAdd c)
    simp only [ofAdd_toAdd] at this
    rw [this]; exact D.Zc_mem_Z _
  · have := D.hcomm' i j h (Multiplicative.toAdd a) (Multiplicative.toAdd c)
    simp only [ofAdd_toAdd] at this
    rw [this]; exact D.Z.one_mem

theorem hEZ : ∀ a ∈ D.E, ∀ b ∈ D.E, ⁅a, b⁆ ∈ D.Z :=
  hr_comm_mem (E := D.E) (Z := D.Z) (S := D.gens) rfl D.central D.gens_comm

theorem comm_mul_left {a a' b : K} (ha : a ∈ D.E) (ha' : a' ∈ D.E) (hb : b ∈ D.E) :
    ⁅a * a', b⁆ = ⁅a, b⁆ * ⁅a', b⁆ :=
  hr_comm_mul_left D.Z_le_E D.central D.hEZ ha ha' hb

theorem comm_mul_right {a b b' : K} (ha : a ∈ D.E) (hb : b ∈ D.E) (hb' : b' ∈ D.E) :
    ⁅a, b * b'⁆ = ⁅a, b⁆ * ⁅a, b'⁆ :=
  hr_comm_mul_right D.Z_le_E D.central D.hEZ ha hb hb'

theorem comm_inv_left {a b : K} (ha : a ∈ D.E) (hb : b ∈ D.E) : ⁅a⁻¹, b⁆ = (⁅a, b⁆)⁻¹ :=
  hr_comm_inv_left D.Z_le_E D.central D.hEZ ha hb

theorem comm_inv_right {a b : K} (ha : a ∈ D.E) (hb : b ∈ D.E) : ⁅a, b⁻¹⁆ = (⁅a, b⁆)⁻¹ :=
  hr_comm_inv_right D.Z_le_E D.central D.hEZ ha hb

/-! ### The quotient `E / Z` and coordinates -/

instance normalZs : (D.Z.subgroupOf D.E).Normal where
  conj_mem n hn g := by
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    have := (D.central g.1 g.2 n.1 hn).eq
    show g.1 * n.1 * g.1⁻¹ ∈ D.Z
    rw [this]; group; exact hn

abbrev Q : Type := D.E ⧸ D.Z.subgroupOf D.E

theorem quot_comm (u v : D.E) :
    (QuotientGroup.mk u : D.Q) * QuotientGroup.mk v = QuotientGroup.mk v * QuotientGroup.mk u := by
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq, Subgroup.mem_subgroupOf]
  have := D.hEZ (v.1⁻¹) (D.E.inv_mem v.2) (u.1⁻¹) (D.E.inv_mem u.2)
  simpa [commutatorElement_def, mul_assoc] using this

/-- the image of `V k` in `E / Z`. -/
@[expose] noncomputable def ιx (k : I) : Multiplicative (V k) →* D.Q :=
  (QuotientGroup.mk' (D.Z.subgroupOf D.E)).comp
    ((D.x k).codRestrict D.E (fun a => D.X_mem_E k (Multiplicative.toAdd a)))

variable [Fintype I]

/-- the map `∏ V i → E / Z`. -/
@[expose] noncomputable def θ : (∀ i, Multiplicative (V i)) →* D.Q :=
  MonoidHom.noncommPiCoprod D.ιx (by
    intro i j _ a c
    exact D.quot_comm _ _)

theorem θ_mulSingle (j : I) (a : Multiplicative (V j)) :
    D.θ (Pi.mulSingle j a) = QuotientGroup.mk ⟨D.x j a, D.X_mem_E j (Multiplicative.toAdd a)⟩ := by
  classical
  exact MonoidHom.noncommPiCoprod_mulSingle D.ιx j a


theorem θ_surj : Function.Surjective D.θ := by
  intro q
  obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨g, hg⟩ := e
  refine Subgroup.closure_induction
    (p := fun g hg => (QuotientGroup.mk ⟨g, hg⟩ : D.Q) ∈ D.θ.range) ?_ ?_ ?_ ?_ hg
  · intro s hs
    rcases hs with ⟨d, rfl⟩ | hs
    · refine ⟨1, ?_⟩
      rw [map_one]
      symm
      rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
      exact ⟨d, rfl⟩
    · obtain ⟨j, a, rfl⟩ := Set.mem_iUnion.1 hs
      classical
      exact ⟨Pi.mulSingle j a, D.θ_mulSingle j a⟩
  · refine ⟨1, ?_⟩
    rw [map_one]; rfl
  · intro a b ha hb ha' hb'
    have : (QuotientGroup.mk ⟨a * b, D.E.mul_mem ha hb⟩ : D.Q) =
        QuotientGroup.mk ⟨a, ha⟩ * QuotientGroup.mk ⟨b, hb⟩ := rfl
    rw [this]; exact D.θ.range.mul_mem ha' hb'
  · intro a ha ha'
    have : (QuotientGroup.mk ⟨a⁻¹, D.E.inv_mem ha⟩ : D.Q) = (QuotientGroup.mk ⟨a, ha⟩)⁻¹ := rfl
    rw [this]; exact D.θ.range.inv_mem ha'

theorem par_inj {a b : I} (h : D.par a = D.par b) : a = b := by
  have := congrArg D.par h
  rwa [D.hpar, D.hpar] at this

/-- commutator with a fixed element `y ∈ E`, a homomorphism `E → Z`. -/
noncomputable def commHomZ (y : D.E) : D.E →* D.Z where
  toFun g := ⟨⁅g.1, y.1⁆, D.hEZ g.1 g.2 y.1 y.2⟩
  map_one' := Subtype.ext (by simp [commutatorElement_def])
  map_mul' g g' := Subtype.ext (D.comm_mul_left g.2 g'.2 y.2)

/-- `Z ≃* F`. -/
noncomputable def zEquiv : Multiplicative F ≃* D.Z := MonoidHom.ofInjective D.hz

noncomputable def commHom (y : D.E) : D.E →* Multiplicative F :=
  D.zEquiv.symm.toMonoidHom.comp (D.commHomZ y)

theorem commHom_eq {y : D.E} {g : D.E} {c : F} (h : ⁅g.1, y.1⁆ = D.Zc c) :
    D.commHom y g = Multiplicative.ofAdd c := by
  change D.zEquiv.symm (D.commHomZ y g) = _
  rw [MulEquiv.symm_apply_eq]
  exact Subtype.ext h

/-- nondegeneracy of the pairings forces `θ : ∏ V i → E/Z` to be injective. -/
theorem θ_inj (hnd : ∀ i (v : V i), v ≠ 0 → ∃ w, D.b i v w ≠ 0) : Function.Injective D.θ := by
  classical
  rw [injective_iff_map_eq_one]
  intro u hu
  funext t
  by_contra hne
  have hne' : Multiplicative.toAdd (u t) ≠ 0 := fun h => hne (by simpa using h)
  obtain ⟨w, hw⟩ := hnd t _ hne'
  let y : D.E := ⟨D.X (D.par t) w, D.X_mem_E _ _⟩
  let Ψ : D.Q →* Multiplicative F := QuotientGroup.lift (D.Z.subgroupOf D.E) (D.commHom y) (by
    intro g hg
    rw [Subgroup.mem_subgroupOf] at hg
    have := comm_eq_one (D.central y.1 y.2 g.1 hg).symm
    exact D.commHom_eq (c := 0) (by rw [this, D.Zc_zero]))
  have h1 : (Ψ.comp D.θ) u = ∏ r, (Ψ.comp D.θ) (Pi.mulSingle r (u r)) := by
    conv_lhs => rw [← Finset.univ_prod_mulSingle u]
    rw [map_prod]
  change Ψ (D.θ u) = ∏ r, Ψ (D.θ (Pi.mulSingle r (u r))) at h1
  rw [hu, map_one, Finset.prod_eq_single t] at h1
  · have h2 : Ψ (D.θ (Pi.mulSingle t (u t))) =
        Multiplicative.ofAdd (D.b t (Multiplicative.toAdd (u t)) w) := by
      rw [D.θ_mulSingle]
      exact D.commHom_eq (D.hcomm t (Multiplicative.toAdd (u t)) w)
    rw [h2] at h1
    exact hw (Multiplicative.ofAdd.injective h1.symm)
  · intro r _ hr
    rw [D.θ_mulSingle]
    have h0 := D.hcomm' r (D.par t) (fun h => hr (D.par_inj h.symm)) (Multiplicative.toAdd (u r)) w
    simp only [ofAdd_toAdd] at h0
    exact D.commHom_eq (c := 0) (by
      change ⁅D.x r (u r), D.x (D.par t) (Multiplicative.ofAdd w)⁆ = _
      rw [h0, D.Zc_zero])
  · intro h; exact absurd (Finset.mem_univ t) h

section Fin

variable [Fintype F] [Finite K] [∀ i, Finite (V i)]

theorem Z_card : Nat.card D.Z = Fintype.card F := by
  change Nat.card D.z.range = _
  rw [← Nat.card_congr (MonoidHom.ofInjective D.hz).toEquiv,
    Nat.card_congr (Multiplicative.toAdd : Multiplicative F ≃ F), Nat.card_eq_fintype_card]

theorem card_E_ge (hnd : ∀ i (v : V i), v ≠ 0 → ∃ w, D.b i v w ≠ 0) :
    Fintype.card F * ∏ i, Nat.card (V i) ≤ Nat.card D.E := by
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (D.Z.subgroupOf D.E)
  have hz : Nat.card (D.Z.subgroupOf D.E) = Fintype.card F := by
    rw [← D.Z_card]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe D.Z_le_E).toEquiv
  have hq : Nat.card D.Q = ∏ i, Nat.card (V i) := by
    rw [← Nat.card_congr (Equiv.ofBijective D.θ ⟨D.θ_inj hnd, D.θ_surj⟩), Nat.card_pi]
    exact Finset.prod_congr rfl fun i _ => Nat.card_congr (Multiplicative.toAdd : Multiplicative (V i) ≃ V i)
  rw [hz, hq] at h
  rw [h, mul_comm]

theorem Q_card (hcard : Fintype.card F * ∏ i, Nat.card (V i) ≤ Nat.card D.E) :
    ∏ i, Nat.card (V i) ≤ Nat.card D.Q := by
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (D.Z.subgroupOf D.E)
  have hz : Nat.card (D.Z.subgroupOf D.E) = Fintype.card F := by
    rw [← D.Z_card]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe D.Z_le_E).toEquiv
  rw [hz] at h
  have h2 : Fintype.card F * ∏ i, Nat.card (V i) ≤ Fintype.card F * Nat.card D.Q :=
    calc _ ≤ Nat.card D.E := hcard
      _ = Nat.card D.Q * Fintype.card F := h
      _ = _ := mul_comm _ _
  exact Nat.le_of_mul_le_mul_left h2 Fintype.card_pos

theorem θ_bij (hcard : Fintype.card F * ∏ i, Nat.card (V i) ≤ Nat.card D.E) :
    Function.Bijective D.θ := by
  refine D.θ_surj.bijective_of_nat_card_le ?_
  rw [Nat.card_pi]
  refine le_trans (le_of_eq (Finset.prod_congr rfl fun i _ => ?_)) (D.Q_card hcard)
  exact Nat.card_congr (Multiplicative.toAdd : Multiplicative (V i) ≃ V i)

/-- the coordinate homomorphism `E → ∏ V i`. -/
@[expose] noncomputable def phi (hcard : Fintype.card F * ∏ i, Nat.card (V i) ≤ Nat.card D.E) :
    D.E →* (∀ i, Multiplicative (V i)) :=
  (MulEquiv.ofBijective D.θ (D.θ_bij hcard)).symm.toMonoidHom.comp
    (QuotientGroup.mk' (D.Z.subgroupOf D.E))

theorem phi_eq_iff (hcard : Fintype.card F * ∏ i, Nat.card (V i) ≤ Nat.card D.E) (e : D.E)
    (u : ∀ i, Multiplicative (V i)) :
    D.phi hcard e = u ↔ (QuotientGroup.mk e : D.Q) = D.θ u := by
  unfold phi
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, QuotientGroup.mk'_apply]
  rw [MulEquiv.symm_apply_eq]
  rfl


section Coord

variable (hcard : Fintype.card F * ∏ i, Nat.card (V i) ≤ Nat.card D.E)
include hcard

open Classical in
/-- additive coordinates of `g ∈ E` in `∏ V i = E / Z`; `0` off `E`. -/
@[expose] noncomputable def f (g : K) : ∀ i, V i :=
  if h : g ∈ D.E then fun i => Multiplicative.toAdd (D.phi hcard ⟨g, h⟩ i) else 0

theorem f_mul {a a' : K} (ha : a ∈ D.E) (ha' : a' ∈ D.E) :
    D.f hcard (a * a') = D.f hcard a + D.f hcard a' := by
  unfold f
  rw [dif_pos (D.E.mul_mem ha ha'), dif_pos ha, dif_pos ha']
  have : D.phi hcard ⟨a * a', D.E.mul_mem ha ha'⟩ = D.phi hcard ⟨a, ha⟩ * D.phi hcard ⟨a', ha'⟩ :=
    map_mul (D.phi hcard) ⟨a, ha⟩ ⟨a', ha'⟩
  funext i
  rw [this]; rfl

theorem f_one : D.f hcard 1 = 0 := by
  unfold f
  rw [dif_pos D.E.one_mem]
  have : D.phi hcard ⟨1, D.E.one_mem⟩ = 1 := map_one _
  funext i
  rw [this]; rfl

theorem f_inv {a : K} (ha : a ∈ D.E) : D.f hcard a⁻¹ = - D.f hcard a := by
  have := D.f_mul hcard (D.E.inv_mem ha) ha
  rw [inv_mul_cancel, D.f_one hcard] at this
  exact eq_neg_of_add_eq_zero_left this.symm

theorem f_X (j : I) (a : V j) : D.f hcard (D.X j a) = Pi.single j a := by
  classical
  unfold f
  rw [dif_pos (D.X_mem_E j a)]
  have : D.phi hcard ⟨D.X j a, D.X_mem_E j a⟩ =
      (Pi.mulSingle j (Multiplicative.ofAdd a) : ∀ i, Multiplicative (V i)) :=
    (D.phi_eq_iff hcard _ _).2 (D.θ_mulSingle j _).symm
  funext k
  rw [this]
  by_cases h : k = j
  · subst h; simp
  · simp [Pi.mulSingle_eq_of_ne h, Pi.single_eq_of_ne h]

theorem phi_Zc (c : F) : D.phi hcard ⟨D.Zc c, D.Zc_mem_E c⟩ = 1 := by
  rw [D.phi_eq_iff hcard, map_one, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  exact D.Zc_mem_Z c

theorem f_Zc (c : F) : D.f hcard (D.Zc c) = 0 := by
  unfold f
  rw [dif_pos (D.Zc_mem_E c), D.phi_Zc hcard]
  funext i; rfl

theorem f_eq_zero_iff {e : K} (he : e ∈ D.E) : D.f hcard e = 0 ↔ e ∈ D.Z := by
  constructor
  · intro h
    have h1 : D.phi hcard ⟨e, he⟩ = 1 := by
      unfold f at h
      rw [dif_pos he] at h
      funext i
      exact congrFun h i
    rw [D.phi_eq_iff hcard, map_one, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at h1
    exact h1
  · intro h
    obtain ⟨c, rfl⟩ := D.mem_Z_iff.1 h
    exact D.f_Zc hcard c

end Coord

end Fin

/-! ### The form `B` -/

/-- the form `B(v,w) = ∑ b_k (v k, w (par k))` on `∏ V i`. -/
@[expose] noncomputable def B (v w : ∀ i, V i) : F := ∑ k, D.b k (v k) (w (D.par k))

theorem B_add_right (v w w' : ∀ i, V i) : D.B v (w + w') = D.B v w + D.B v w' := by
  simp only [B, Pi.add_apply, map_add, Finset.sum_add_distrib]

theorem B_neg_right (v w : ∀ i, V i) : D.B v (-w) = - D.B v w := by
  simp only [B, Pi.neg_apply, map_neg, Finset.sum_neg_distrib]

theorem B_zero_right (v : ∀ i, V i) : D.B v 0 = 0 := by simp [B]

theorem B_add_left (v v' w : ∀ i, V i) : D.B (v + v') w = D.B v w + D.B v' w := by
  simp only [B, Pi.add_apply, map_add, LinearMap.add_apply, Finset.sum_add_distrib]

theorem B_zero_left (w : ∀ i, V i) : D.B 0 w = 0 := by simp [B]

theorem B_single_par (i : I) (a : V i) (c : V (D.par i)) :
    D.B (Pi.single i a) (Pi.single (D.par i) c) = D.b i a c := by
  unfold B
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    rw [Pi.single_eq_of_ne hk]; simp
  · simp

theorem B_single_ne (i j : I) (h : j ≠ D.par i) (a : V i) (c : V j) :
    D.B (Pi.single i a) (Pi.single j c) = 0 := by
  unfold B
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k = i
  · subst hk
    rw [Pi.single_eq_of_ne (Ne.symm h)]; simp
  · rw [Pi.single_eq_of_ne hk]; simp

section Comm

variable [Fintype F] [Finite K] [∀ i, Finite (V i)]

variable (hcard : Fintype.card F * ∏ i, Nat.card (V i) ≤ Nat.card D.E)
include hcard

theorem comm_gens_formula {s t : K} (hs : s ∈ D.gens) (ht : t ∈ D.gens) :
    ⁅s, t⁆ = D.Zc (D.B (D.f hcard s) (D.f hcard t)) := by
  by_cases ht' : t ∈ Set.range D.z
  · obtain ⟨d, rfl⟩ := ht'
    change ⁅s, D.Zc (Multiplicative.toAdd d)⁆ = D.Zc (D.B (D.f hcard s) (D.f hcard (D.Zc (Multiplicative.toAdd d))))
    rw [D.f_Zc hcard, D.B_zero_right, D.Zc_zero]
    exact comm_eq_one (D.comm_gens_Zc hs _)
  by_cases hs' : s ∈ Set.range D.z
  · obtain ⟨d, rfl⟩ := hs'
    change ⁅D.Zc (Multiplicative.toAdd d), t⁆ = D.Zc (D.B (D.f hcard (D.Zc (Multiplicative.toAdd d))) (D.f hcard t))
    rw [D.f_Zc hcard, D.B_zero_left, D.Zc_zero]
    exact comm_eq_one (D.comm_gens_Zc ht _).symm
  have hs := hs.resolve_left hs'
  have ht := ht.resolve_left ht'
  obtain ⟨i, a, rfl⟩ := Set.mem_iUnion.1 hs
  obtain ⟨j, c, rfl⟩ := Set.mem_iUnion.1 ht
  change ⁅D.X i (Multiplicative.toAdd a), D.X j (Multiplicative.toAdd c)⁆ =
    D.Zc (D.B (D.f hcard (D.X i (Multiplicative.toAdd a))) (D.f hcard (D.X j (Multiplicative.toAdd c))))
  rw [D.f_X hcard, D.f_X hcard]
  by_cases h : j = D.par i
  · subst h
    rw [D.B_single_par]
    exact D.hcomm i _ _
  · rw [D.B_single_ne i j h, D.Zc_zero]
    exact D.hcomm' i j h _ _

theorem comm_formula_gen {e t : K} (he : e ∈ D.E) (ht : t ∈ D.gens) :
    ⁅e, t⁆ = D.Zc (D.B (D.f hcard e) (D.f hcard t)) := by
  refine Subgroup.closure_induction
    (p := fun e _ => ⁅e, t⁆ = D.Zc (D.B (D.f hcard e) (D.f hcard t))) ?_ ?_ ?_ ?_ he
  · intro s hs; exact D.comm_gens_formula hcard hs ht
  · rw [D.f_one hcard, D.B_zero_left, D.Zc_zero]; simp
  · intro a b ha hb iha ihb
    rw [D.comm_mul_left ha hb (Subgroup.subset_closure ht), iha, ihb, D.f_mul hcard ha hb,
      D.B_add_left, D.Zc_add]
  · intro a ha iha
    have hneg : D.B (-D.f hcard a) (D.f hcard t) = - D.B (D.f hcard a) (D.f hcard t) := by
      have := D.B_add_left (D.f hcard a) (-D.f hcard a) (D.f hcard t)
      rw [add_neg_cancel, D.B_zero_left] at this
      linear_combination -this
    rw [D.comm_inv_left ha (Subgroup.subset_closure ht), iha, D.f_inv hcard ha, hneg, D.Zc_neg]

theorem comm_formula {e e' : K} (he : e ∈ D.E) (he' : e' ∈ D.E) :
    ⁅e, e'⁆ = D.Zc (D.B (D.f hcard e) (D.f hcard e')) := by
  refine Subgroup.closure_induction
    (p := fun e' _ => ⁅e, e'⁆ = D.Zc (D.B (D.f hcard e) (D.f hcard e'))) ?_ ?_ ?_ ?_ he'
  · intro s hs; exact D.comm_formula_gen hcard he hs
  · rw [D.f_one hcard, D.B_zero_right, D.Zc_zero]; simp
  · intro a b ha hb iha ihb
    rw [D.comm_mul_right he ha hb, iha, ihb, D.f_mul hcard ha hb, D.B_add_right, D.Zc_add]
  · intro a ha iha
    have hneg : D.B (D.f hcard e) (-D.f hcard a) = - D.B (D.f hcard e) (D.f hcard a) :=
      D.B_neg_right _ _
    rw [D.comm_inv_right he ha, iha, D.f_inv hcard ha, hneg, D.Zc_neg]

end Comm

end HRV

end CFSG.Applications.LeanEval.FiveTransitive
