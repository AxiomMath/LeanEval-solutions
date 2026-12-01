module

public import LeanEval.FiveTransitive.LieCGeoDefs
public import LeanEval.FiveTransitive.LieCIso

public section

/-!
# `hiso'` of the point-stabiliser parabolic (family C)
-/

namespace CFSG.Applications.LeanEval.FiveTransitive.SpGeo

open Matrix MulAction CFSG.Open CFSG.Applications.LeanEval.FiveTransitive.SpClass

set_option synthInstance.maxHeartbeats 200000

variable (k : ℕ)

/-- `W` as a `K`-subspace. -/
def Wsub (K : Type) [Field K] : Submodule K (Fin (k + 1) ⊕ Fin (k + 1) → K) where
  carrier := {u | IsW k u}
  add_mem' := fun {a b} ha hb => ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' := fun c a ha => ⟨by simp [ha.1], by simp [ha.2]⟩

/-- the matrix of an element of `P₁`. -/
@[expose] def mat {K : Type} [Field K] (g : ↥(P1g k K)) :
    Matrix (Fin (k + 1) ⊕ Fin (k + 1)) (Fin (k + 1) ⊕ Fin (k + 1)) K :=
  ((g : StatedSp (k + 1) K) : GL (Fin (k + 1) ⊕ Fin (k + 1)) K).val

theorem mat_mul {K : Type} [Field K] (g h : ↥(P1g k K)) : mat k (g * h) = mat k g * mat k h := rfl

theorem mat_one {K : Type} [Field K] : mat k (1 : ↥(P1g k K)) = 1 := rfl

theorem mat_inv_mul {K : Type} [Field K] (g : ↥(P1g k K)) : mat k g⁻¹ * mat k g = 1 := by
  rw [← mat_mul, inv_mul_cancel, mat_one]

theorem mat_inj {K : Type} [Field K] {g h : ↥(P1g k K)} (e : mat k g = mat k h) : g = h := by
  apply Subtype.ext; apply Subtype.ext; apply Units.ext; exact e

theorem mem_E'_iff {K : Type} [Field K] (g : ↥(P1g k K)) :
    g ∈ E' k K ↔ ∃ u c, IsW k u ∧ mat k g = tauMat k u c := Iff.rfl

theorem mem_Z'_iff {K : Type} [Field K] (g : ↥(P1g k K)) :
    g ∈ Z' k K ↔ ∃ c, mat k g = tauMat k 0 c := Iff.rfl

theorem isW_neg {K : Type} [Field K] {u : Fin (k + 1) ⊕ Fin (k + 1) → K} (h : IsW k u) : IsW k (-u) :=
  (Wsub k K).neg_mem (x := u) h

theorem isW_add {K : Type} [Field K] {u v : Fin (k + 1) ⊕ Fin (k + 1) → K} (h : IsW k u) (h' : IsW k v) :
    IsW k (u + v) := (Wsub k K).add_mem (x := u) (y := v) h h'

theorem exists_uc {K : Type} [Field K] (g : ↥(E' k K)) : ∃ u c, IsW k u ∧ mat k g.1 = tauMat k u c :=
  (mem_E'_iff k g.1).1 g.2

/-- the `W`-component. -/
noncomputable def psiW {K : Type} [Field K] (g : ↥(E' k K)) : Wsub k K :=
  ⟨(exists_uc k g).choose, (exists_uc k g).choose_spec.choose_spec.1⟩

theorem psiW_spec {K : Type} [Field K] (g : ↥(E' k K)) : ∃ c, mat k g.1 = tauMat k (psiW k g).1 c :=
  ⟨(exists_uc k g).choose_spec.choose, (exists_uc k g).choose_spec.choose_spec.2⟩

theorem psiW_eq {K : Type} [Field K] (g : ↥(E' k K)) {u : Fin (k + 1) ⊕ Fin (k + 1) → K}
    (hu : IsW k u) (h : ∃ c, mat k g.1 = tauMat k u c) : (psiW k g).1 = u := by
  obtain ⟨c', hc'⟩ := psiW_spec k g
  obtain ⟨c'', h⟩ := h
  exact (tauMat_injective k (psiW k g).2 hu (hc'.symm.trans h)).1

theorem psiW_mul {K : Type} [Field K] (g h : ↥(E' k K)) : psiW k (g * h) = psiW k g + psiW k h := by
  obtain ⟨c, hc⟩ := psiW_spec k g
  obtain ⟨c', hc'⟩ := psiW_spec k h
  apply Subtype.ext
  refine psiW_eq k (g * h) (isW_add k (psiW k g).2 (psiW k h).2) ?_
  refine ⟨c + c' + B (psiW k h).1 (psiW k g).1, ?_⟩
  show mat k (g.1 * h.1) = _
  rw [mat_mul, hc, hc', tauMat_mul k (psiW k g).2 (psiW k h).2]
  rfl

theorem psiW_one {K : Type} [Field K] : psiW k (1 : ↥(E' k K)) = 0 := by
  apply Subtype.ext
  refine psiW_eq k 1 (u := 0) (isW_zero k) ⟨0, ?_⟩
  show mat k (1 : ↥(P1g k K)) = _
  rw [mat_one, tauMat_zero]

/-- the projection `E' → W`. -/
noncomputable def psi (K : Type) [Field K] : ↥(E' k K) →* Multiplicative (Wsub k K) where
  toFun g := Multiplicative.ofAdd (psiW k g)
  map_one' := by rw [psiW_one]; rfl
  map_mul' g h := by rw [psiW_mul]; rfl

/-- the form on `W`. -/
@[expose] noncomputable def bW (K : Type) [Field K] : Wsub k K →ₗ[K] Wsub k K →ₗ[K] K :=
  LinearMap.mk₂ K (fun u v => B u.1 v.1) (fun _ _ _ => B_add_left _ _ _)
    (fun c _ _ => B_smul_left _ _ _) (fun _ _ _ => B_add_right _ _ _) (fun c _ _ => B_smul_right _ _ _)

theorem bW_apply {K : Type} [Field K] (u v : Wsub k K) : bW k K u v = B u.1 v.1 := rfl

theorem bW_nd {K : Type} [Field K] (u : Wsub k K) (hu : u ≠ 0) : ∃ v, bW k K u v ≠ 0 := by
  have hne : u.1 ≠ 0 := fun h => hu (Subtype.ext h)
  obtain ⟨t, ht⟩ : ∃ t, u.1 t ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hne (funext hcon)
  have hu1 : u.1 (Sum.inl 0) = 0 := u.2.1
  have hu2 : u.1 (Sum.inr 0) = 0 := u.2.2
  rcases t with i | i
  · have hi : i ≠ 0 := fun h => ht (h ▸ hu1)
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi
    refine ⟨⟨Pi.single (Sum.inr j.succ) 1, ?_, ?_⟩, ?_⟩
    · simp [Pi.single_apply]
    · simp [Pi.single_apply]
    · rw [bW_apply, B_eq]
      simpa [Pi.single_apply] using ht
  · have hi : i ≠ 0 := fun h => ht (h ▸ hu2)
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi
    refine ⟨⟨Pi.single (Sum.inl j.succ) 1, ?_, ?_⟩, ?_⟩
    · simp [Pi.single_apply]
    · simp [Pi.single_apply]
    · rw [bW_apply, B_eq]
      simpa [Pi.single_apply] using ht

theorem card_Wsub_le {K : Type} [Field K] [Finite K] : Nat.card (Wsub k K) ≤ Nat.card K ^ (2 * k) := by
  have hinj : Function.Injective (fun u : Wsub k K => fun s : Fin k ⊕ Fin k =>
      u.1 (Sum.map Fin.succ Fin.succ s)) := by
    intro u u' h
    apply Subtype.ext
    funext t
    rcases t with i | i
    · refine Fin.cases ?_ (fun j => ?_) i
      · rw [u.2.1, u'.2.1]
      · exact congrFun h (Sum.inl j)
    · refine Fin.cases ?_ (fun j => ?_) i
      · rw [u.2.2, u'.2.2]
      · exact congrFun h (Sum.inr j)
  have := Nat.card_le_card_of_injective _ hinj
  refine this.trans (le_of_eq ?_)
  rw [Nat.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
  ring_nf

theorem sub_card_le {K : Type} [Field K] [Finite K] (h2 : (2 : K) ≠ 0) (D : AddSubgroup K) (hD : D ≠ ⊤)
    (S : AddSubgroup (Wsub k K)) (hS : ∀ u ∈ S, ∀ v ∈ S, 2 * bW k K u v ∈ D) :
    Nat.card S ≤ Nat.card K ^ k := by
  have h := iso_bound h2 (bW k K) (fun u => B_self u.1) (bW_nd k) D hD S hS
  have h' := h.trans (card_Wsub_le k)
  rw [mul_comm, pow_mul] at h'
  exact (Nat.pow_le_pow_iff_left (by norm_num)).1 h'

theorem mat_inv_eq {K : Type} [Field K] (g : ↥(P1g k K)) {u : Fin (k + 1) ⊕ Fin (k + 1) → K} {c : K}
    (hu : IsW k u) (h : mat k g = tauMat k u c) : mat k g⁻¹ = tauMat k (-u) (-c) := by
  have h1 : tauMat k u c * tauMat k (-u) (-c) = 1 := by
    rw [tauMat_mul k hu (isW_neg k hu), B_neg_left, B_self]
    have : c + -c + -0 = 0 := by ring
    rw [this, add_neg_cancel, tauMat_zero]
  calc mat k g⁻¹ = mat k g⁻¹ * (mat k g * tauMat k (-u) (-c)) := by rw [h, h1, mul_one]
    _ = tauMat k (-u) (-c) := by rw [← mul_assoc, mat_inv_mul, one_mul]

theorem mat_comm {K : Type} [Field K] (a b : ↥(P1g k K)) {u v : Fin (k + 1) ⊕ Fin (k + 1) → K} {c c' : K}
    (hu : IsW k u) (hv : IsW k v) (ha : mat k a = tauMat k u c) (hb : mat k b = tauMat k v c') :
    mat k (a * b * a⁻¹ * b⁻¹) = tauMat k 0 (-(2 * B u v)) := by
  rw [mat_mul, mat_mul, mat_mul, mat_inv_eq k a hu ha, mat_inv_eq k b hv hb, ha, hb]
  rw [tauMat_mul k hu hv, tauMat_mul k (isW_add k hu hv) (isW_neg k hu),
    tauMat_mul k (isW_add k (isW_add k hu hv) (isW_neg k hu)) (isW_neg k hv)]
  have e1 : u + v + -u + -v = 0 := by abel
  rw [e1]
  congr 1
  simp only [B_add_left, B_add_right, B_neg_left, B_neg_right, B_self]
  have := B_skew v u
  linear_combination this

/-- the additive subgroup of `c` with `τ(0,c) ∈ Z0`. -/
def Dsub {K : Type} [Field K] (Z0 : Subgroup ↥(P1g k K)) : AddSubgroup K where
  carrier := {c | ∃ z ∈ Z0, mat k z = tauMat k 0 c}
  zero_mem' := ⟨1, Z0.one_mem, by rw [mat_one, tauMat_zero]⟩
  add_mem' := by
    rintro a b ⟨z, hz, hza⟩ ⟨w, hw, hwb⟩
    refine ⟨z * w, Z0.mul_mem hz hw, ?_⟩
    rw [mat_mul, hza, hwb, tauMat_mul k (isW_zero k) (isW_zero k), add_zero, B_self, add_zero]
  neg_mem' := by
    rintro a ⟨z, hz, hza⟩
    refine ⟨z⁻¹, Z0.inv_mem hz, ?_⟩
    rw [mat_inv_eq k z (isW_zero k) hza, neg_zero]

theorem psiW_inv {K : Type} [Field K] (g : ↥(E' k K)) : psiW k g⁻¹ = - psiW k g := by
  have := psiW_mul k g⁻¹ g
  rw [inv_mul_cancel, psiW_one] at this
  exact eq_neg_of_add_eq_zero_left this.symm

theorem hiso'' {K : Type} [Field K] [Finite K] (h2 : (2 : K) ≠ 0) :
    ∀ Z0 : Subgroup ↥(P1g k K), Z0 ≤ Z' k K → Z0 ≠ Z' k K → ∀ A : Subgroup ↥(P1g k K), A ≤ E' k K →
      (∀ a ∈ A, ∀ b ∈ A, a * b * a⁻¹ * b⁻¹ ∈ Z0) →
      Nat.card A ≤ Nat.card K ^ k * Nat.card ↥(A ⊓ Z' k K) := by
  intro Z0 hZ0 hne A hAE hcomm
  let φ : ↥A →* Multiplicative (Wsub k K) := (psi k K).comp (Subgroup.inclusion hAE)
  have hφ : ∀ a : ↥A, φ a = Multiplicative.ofAdd (psiW k ⟨a.1, hAE a.2⟩) := fun a => rfl
  have hD : Dsub k Z0 ≠ ⊤ := by
    intro hT
    apply hne
    refine le_antisymm hZ0 (fun z hz => ?_)
    obtain ⟨c, hc⟩ := (mem_Z'_iff k z).1 hz
    have hcD : c ∈ Dsub k Z0 := by rw [hT]; exact AddSubgroup.mem_top c
    obtain ⟨w, hw, hwc⟩ := hcD
    have : w = z := mat_inj k (hwc.trans hc.symm)
    exact this ▸ hw
  let S : AddSubgroup (Wsub k K) :=
    { carrier := {u | ∃ a : ↥A, psiW k ⟨a.1, hAE a.2⟩ = u}
      zero_mem' := ⟨1, psiW_one k⟩
      add_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨a * b, psiW_mul k ⟨a.1, hAE a.2⟩ ⟨b.1, hAE b.2⟩⟩
      neg_mem' := by
        rintro _ ⟨a, rfl⟩
        exact ⟨a⁻¹, psiW_inv k ⟨a.1, hAE a.2⟩⟩ }
  have hS : Nat.card S ≤ Nat.card K ^ k := by
    refine sub_card_le k h2 (Dsub k Z0) hD S ?_
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    obtain ⟨c, hc⟩ := psiW_spec k ⟨a.1, hAE a.2⟩
    obtain ⟨c', hc'⟩ := psiW_spec k ⟨b.1, hAE b.2⟩
    have hz := hcomm a.1 a.2 b.1 b.2
    have hm := mat_comm k a.1 b.1 (psiW k ⟨a.1, hAE a.2⟩).2 (psiW k ⟨b.1, hAE b.2⟩).2 hc hc'
    have hmem : -(2 * B (psiW k ⟨a.1, hAE a.2⟩).1 (psiW k ⟨b.1, hAE b.2⟩).1) ∈ Dsub k Z0 := ⟨_, hz, hm⟩
    have := (Dsub k Z0).neg_mem hmem
    rwa [neg_neg] at this
  have hrange : Nat.card φ.range = Nat.card S :=
    Nat.card_congr (Equiv.subtypeEquiv Multiplicative.toAdd (fun x => by
      constructor
      · rintro ⟨a, ha⟩
        exact ⟨a, by rw [← ha]; rfl⟩
      · rintro ⟨a, ha⟩
        exact ⟨a, by rw [hφ, ha]; rfl⟩))
  have h1 : Nat.card A = Nat.card φ.range * Nat.card φ.ker := by
    rw [φ.ker.card_eq_card_quotient_mul_card_subgroup,
      Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv]
  have hker_mem : ∀ x : φ.ker, x.1.1 ∈ Z' k K := by
    intro x
    have hx : psiW k ⟨x.1.1, hAE x.1.2⟩ = 0 := congrArg Multiplicative.toAdd x.2
    obtain ⟨c, hc⟩ := psiW_spec k ⟨x.1.1, hAE x.1.2⟩
    have h0 : (psiW k ⟨x.1.1, hAE x.1.2⟩).1 = 0 := by rw [hx]; rfl
    rw [h0] at hc
    exact (mem_Z'_iff k _).2 ⟨c, hc⟩
  have hker : Nat.card φ.ker ≤ Nat.card ↥(A ⊓ Z' k K) := by
    have hinj : Function.Injective
        (fun x : φ.ker => (⟨x.1.1, x.1.2, hker_mem x⟩ : ↥(A ⊓ Z' k K))) := by
      intro x y h
      have h' := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext h')
    exact Nat.card_le_card_of_injective _ hinj
  rw [h1, hrange]
  exact Nat.mul_le_mul hS hker

end CFSG.Applications.LeanEval.FiveTransitive.SpGeo
