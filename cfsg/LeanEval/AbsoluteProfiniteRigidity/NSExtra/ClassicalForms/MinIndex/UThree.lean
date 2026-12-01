module

public import Mathlib
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.MinIndex.UUnipotent
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.MinIndex.ScalarOrbits
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.MinIndex.UUnipotentFam

/-!
# Landazuri–Seitz for `PSU_n(K)` with a family of scalar automorphisms (used for `n = 3`)
-/

@[expose] public section

namespace RandomGeneration

open Matrix CFSG.Open

variable {K : Type} [Field K] [Fintype K] {σ : K →+* K}
variable {κ ε : Type} [Fintype κ] [DecidableEq κ] [Fintype ε] [DecidableEq ε]
variable {n q : ℕ}

theorem succ_le_minMaxIndex_of_scalar_family_U (W : WittSetup σ n q κ ε)
    [IsSimpleGroup (StatedProj (StatedSU n q K))]
    {V : Type} [AddCommGroup V] [Finite V] [Nontrivial V]
    (hV : ∀ v : V, ringChar K • v = 0)
    (S : V →+ Matrix κ κ K) (hS : ∀ x, adj σ (S x) = -S x)
    (hinj : Function.Injective S) (E : Set (V →+ V)) (hE : E.Finite)
    (hbij : ∀ f ∈ E, Function.Bijective f)
    (hreal : ∀ f ∈ E, ∃ (B : GL κ K) (μ : K) (hμ : σ μ * μ = 1)
      (_ : (B : Matrix κ κ K).det * σ ((B : Matrix κ κ K).det)⁻¹ * μ ^ Fintype.card ε = 1),
      ∀ v, (B : Matrix κ κ K) * S v * adj σ (B : Matrix κ κ K) = S (f v))
    (hsurj : ∀ f ∈ E, ∀ f' ∈ E, f ≠ f' → Function.Surjective (f - f')) :
    E.ncard + 1 ≤ minMaxIndex (StatedProj (StatedSU n q K)) := by
  classical
  haveI : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K _⟩
  set φ : Multiplicative V →* StatedProj (StatedSU n q K) :=
    W.toProj.comp (siegHom S hS) with hφdef
  have hφ : Function.Injective φ := WittSetup.toProj_siegHom_injective W S hS hinj
  apply le_minMaxIndex_of_faithful
  intro Ω _ _ _
  refine le_card_of_scalar_orbits (ringChar K) hV φ hφ E hE hbij ?_ hsurj
  intro f hf
  obtain ⟨B, μ, hμ, hdet, hB⟩ := hreal f hf
  refine ⟨W.toProj (levUnit W.hσ B μ hμ hdet), fun v => ?_⟩
  have hcomm := levUnit_mul_siegUnit W.hσ B μ hμ hdet (S v) (S (f v)) (hS v)
    (hS _) (hB v).symm
  rw [mul_inv_eq_iff_eq_mul]
  simp only [hφdef, MonoidHom.comp_apply, siegHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  rw [← map_mul, ← map_mul, hcomm]

section Skew

variable (σ)

/-- The additive group of `σ`-skew elements `{a | σ a = -a}`. -/
def skew : AddSubgroup K where
  carrier := {a | σ a = -a}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    rw [map_add, ha, hb, neg_add]
  neg_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at *
    rw [map_neg, ha]

variable {σ}

theorem mem_skew {a : K} : a ∈ skew σ ↔ σ a = -a := Iff.rfl

/-- There is a nonzero skew element, as long as `σ ≠ id`. -/
theorem exists_skew_ne_zero (hσ : ∀ x, σ (σ x) = x) (q : ℕ) (hq : Fintype.card K = q ^ 2) (hq2 : 2 ≤ q)
    (hσq : ∀ x, σ x = x ^ q) : ∃ a ∈ skew σ, a ≠ 0 := by
  classical
  by_cases h : ∃ t : K, σ t ≠ t
  · obtain ⟨t, ht⟩ := h
    refine ⟨t - σ t, ?_, sub_ne_zero.2 (Ne.symm ht)⟩
    rw [mem_skew, map_sub, hσ]; ring
  · exfalso
    push Not at h
    have h1 : ∀ x : Kˣ, x ^ (q - 1) = 1 := by
      intro x
      have h2 : (x : K) ^ q = x := by rw [← hσq]; exact h x
      have h3 : (x : K) ^ (q - 1) * x = x := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]; exact h2
      have h4 : (x : K) ^ (q - 1) = 1 := by
        have hx : (x : K) ≠ 0 := x.ne_zero
        exact mul_right_cancel₀ hx (by rw [h3, one_mul])
      exact Units.ext (by simpa using h4)
    have h5 := IsCyclic.card_pow_eq_one_le (α := Kˣ) (n := q - 1) (by omega)
    have h6 : (Finset.univ.filter (fun a : Kˣ => a ^ (q - 1) = 1)) = Finset.univ := by
      ext a; simp [h1 a]
    rw [h6, Finset.card_univ, Fintype.card_units, hq] at h5
    have : q ^ 2 = q * q := by ring
    have : q * q ≥ 2 * q := Nat.mul_le_mul_right q hq2
    omega

/-- Multiplication by a `σ`-fixed element preserves the skew elements. -/
def mulFx (ν : {ν : K // σ ν = ν}) : skew σ →+ skew σ where
  toFun a := ⟨ν.1 * a, by
    rw [mem_skew, map_mul, ν.2, (mem_skew.1 a.2), mul_neg]⟩
  map_zero' := by ext; simp
  map_add' a b := by ext; simp [mul_add]

@[simp] theorem mulFx_apply_coe (ν : {ν : K // σ ν = ν}) (a : skew σ) :
    ((mulFx ν a : skew σ) : K) = ν.1 * a := rfl

theorem mulFx_injective (a0 : skew σ) (ha0 : a0 ≠ 0) :
    Function.Injective (mulFx : {ν : K // σ ν = ν} → (skew σ →+ skew σ)) := by
  intro ν ν' h
  have := congrArg (fun f : skew σ →+ skew σ => ((f a0 : skew σ) : K)) h
  simp only [mulFx_apply_coe] at this
  have ha : (a0 : K) ≠ 0 := fun h0 => ha0 (Subtype.ext h0)
  exact Subtype.ext (mul_right_cancel₀ ha this)

theorem mulFx_bijective (ν : {ν : K // σ ν = ν}) (hν : ν.1 ≠ 0) :
    Function.Bijective (mulFx ν) := by
  constructor
  · intro a b h
    have := congrArg (fun x : skew σ => (x : K)) h
    simp only [mulFx_apply_coe] at this
    exact Subtype.ext (mul_left_cancel₀ hν this)
  · intro b
    refine ⟨⟨ν.1⁻¹ * b, ?_⟩, ?_⟩
    · rw [mem_skew, map_mul, map_inv₀, ν.2, mem_skew.1 b.2, mul_neg]
    · apply Subtype.ext
      simp [hν]

theorem mulFx_sub_surjective (ν ν' : {ν : K // σ ν = ν}) (h : ν ≠ ν') :
    Function.Surjective (mulFx ν - mulFx ν') := by
  have hne : ν.1 - ν'.1 ≠ 0 := sub_ne_zero.2 (fun h' => h (Subtype.ext h'))
  intro b
  have hfix : σ (ν.1 - ν'.1) = ν.1 - ν'.1 := by rw [map_sub, ν.2, ν'.2]
  refine ⟨⟨(ν.1 - ν'.1)⁻¹ * b, ?_⟩, ?_⟩
  · rw [mem_skew, map_mul, map_inv₀, hfix, mem_skew.1 b.2, mul_neg]
  · apply Subtype.ext
    simp [AddMonoidHom.sub_apply, ← sub_mul, hne]

end Skew

/-- The case `n = 3`: `q ≤ m(PSU_3(q))`. -/
theorem psu_three_le_minMaxIndex (q : ℕ) (hq : Fintype.card K = q ^ 2)
    [IsSimpleGroup (StatedProj (StatedSU 3 q K))] :
    q ≤ minMaxIndex (StatedProj (StatedSU 3 q K)) := by
  classical
  have hq2 : 2 ≤ q := by
    have : 1 < Fintype.card K := Fintype.one_lt_card
    nlinarith
  obtain ⟨σ, hσq, hσ⟩ := exists_sigma K q hq
  obtain ⟨t, s, ht, hs, hne⟩ := exists_two_norm_neg_one K q hq hq2
  have ht' : σ t * t = -1 := by rw [hσq, ← ht]; ring
  have hs' : σ s * s = -1 := by rw [hσq, ← hs]; ring
  let e : ((Unit ⊕ Unit) ⊕ Fin 1) ≃ Fin 3 := Fintype.equivOfCardEq (by simp)
  obtain ⟨P, hP⟩ := exists_witt_basis (κ := Unit) (ε := Fin 1) hσ t s ht' hs' hne
  let W : WittSetup σ 3 q Unit (Fin 1) := ⟨hσ, hσq, e, P, hP⟩
  obtain ⟨a0, ha0, ha0ne⟩ := exists_skew_ne_zero hσ q hq hq2 hσq
  let S : skew σ →+ Matrix Unit Unit K :=
    { toFun := fun a => Matrix.of fun _ _ => (a : K)
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp }
  have hS : ∀ x, adj σ (S x) = -S x := by
    intro x
    ext i j
    simp [S, adj, mem_skew.1 x.2]
  have hinj : Function.Injective S := by
    intro a b h
    exact Subtype.ext (by simpa [S] using congrFun (congrFun h ()) ())
  haveI : Nontrivial (skew σ) := ⟨⟨⟨a0, ha0⟩, 0, fun h => ha0ne (congrArg Subtype.val h)⟩⟩
  have hV : ∀ v : skew σ, ringChar K • v = 0 := by
    intro v
    apply Subtype.ext
    simp [nsmul_eq_mul, CharP.cast_eq_zero]
  let Nfx : Kˣ → {ν : K // σ ν = ν} := fun α => ⟨α * σ α, by rw [map_mul, hσ, mul_comm]⟩
  let E : Set (skew σ →+ skew σ) := Set.range (fun α => mulFx (Nfx α))
  have key := succ_le_minMaxIndex_of_scalar_family_U W hV S hS hinj E (Set.finite_range _)
    ?_ ?_ ?_
  · have hcount : q - 1 ≤ E.ncard := by
      have hinjm := mulFx_injective (σ := σ) ⟨a0, ha0⟩ (fun h => ha0ne (congrArg Subtype.val h))
      have h1 : E = mulFx '' Set.range Nfx := (Set.range_comp mulFx Nfx)
      have h2 : E.ncard = (Finset.univ.image Nfx : Finset _).card := by
        rw [h1, Set.ncard_image_of_injective _ hinjm, ← Set.ncard_coe_finset]
        congr 1
        simp
      rw [h2]
      have h3 : Fintype.card Kˣ ≤ (q + 1) * (Finset.univ.image Nfx : Finset _).card := by
        refine Finset.card_le_mul_card_image Finset.univ (q + 1) ?_
        intro y hy
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hy
        have hker := IsCyclic.card_pow_eq_one_le (α := Kˣ) (n := q + 1) (by omega)
        refine le_trans (Finset.card_le_card (t := (Finset.univ.filter
          (fun ζ : Kˣ => ζ ^ (q + 1) = 1)).image (fun ζ => ζ * a)) ?_) (Finset.card_image_le.trans hker)
        intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨b * a⁻¹, ?_, by simp⟩
        have hb' : ((b : K)) ^ (q + 1) = (a : K) ^ (q + 1) := by
          have := congrArg Subtype.val hb
          simpa [Nfx, hσq, pow_succ, mul_comm] using this
        have : b ^ (q + 1) = a ^ (q + 1) := Units.ext hb'
        rw [mul_pow, this, inv_pow, mul_inv_cancel]
      rw [Fintype.card_units, hq] at h3
      have hid : (q + 1) * (q - 1) = q ^ 2 - 1 := by
        have : q ^ 2 = (q + 1) * (q - 1) + 1 := by
          obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
          simp only [Nat.add_sub_cancel]; ring
        omega
      rw [← hid] at h3
      exact Nat.le_of_mul_le_mul_left h3 (by omega)
    omega
  · rintro _ ⟨α, rfl⟩
    exact mulFx_bijective _ (mul_ne_zero α.ne_zero ((map_ne_zero σ).2 α.ne_zero))
  · rintro _ ⟨α, rfl⟩
    have hα : (α : K) ≠ 0 := α.ne_zero
    have hσα : σ (α : K) ≠ 0 := (map_ne_zero σ).2 hα
    let B : GL Unit K := ⟨Matrix.of fun _ _ => (α : K), Matrix.of fun _ _ => (α : K)⁻¹,
      by ext i j; simp [Matrix.mul_apply, hα], by ext i j; simp [Matrix.mul_apply, hα]⟩
    refine ⟨B, σ α * (α : K)⁻¹, ?_, ?_, ?_⟩
    · simp only [map_mul, map_inv₀, hσ]
      field_simp
    · simp [B, Matrix.det_unique]
      field_simp
    · intro v
      ext i j
      simp [B, S, adj, Matrix.mul_apply, Nfx]
      ring
  · rintro _ ⟨α, rfl⟩ _ ⟨α', rfl⟩ hne
    exact mulFx_sub_surjective _ _ (fun h => hne (by simp only [h]))

end RandomGeneration
