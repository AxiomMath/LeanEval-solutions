module

public import CFSG.LieType.Chevalley.ParabolicGradedAction
public import Mathlib.Tactic.NoncommRing

/-!
# Leading term of a product of root elements

Filtered-ring bookkeeping for `RadicalFpf`: matrix entries of shift `≥ k` with respect to a degree
function `φ` on labels, and the leading term of a product of `pinnedX` factors.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcSmall.Fpf

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

/-- Axioms of a (descending) ring filtration. -/
structure Filt (R : Type*) [Ring R] (T : ℤ → R → Prop) : Prop where
  zero : ∀ k, T k 0
  add : ∀ {k x y}, T k x → T k y → T k (x + y)
  neg : ∀ {k x}, T k x → T k (-x)
  mono : ∀ {j k x}, j ≤ k → T k x → T j x
  mul : ∀ {j k x y}, T j x → T k y → T (j + k) (x * y)

theorem Filt.sub {R : Type*} [Ring R] {T : ℤ → R → Prop} (F : Filt R T) {k x y}
    (hx : T k x) (hy : T k y) : T k (x - y) := by
  rw [sub_eq_add_neg]; exact F.add hx (F.neg hy)

theorem Filt.prod_expand {R : Type*} [Ring R] {T : ℤ → R → Prop} (F : Filt R T) {h : ℤ}
    (hh : 0 ≤ h) (L : List R) (hL : ∀ x ∈ L, T h x) :
    T h L.sum ∧ T (2 * h) ((L.map (fun x => 1 + x)).prod - 1 - L.sum) := by
  induction L with
  | nil => simpa using ⟨F.zero h, F.zero (2 * h)⟩
  | cons x L ih =>
    obtain ⟨hS, hR⟩ := ih fun y hy => hL y (List.mem_cons_of_mem _ hy)
    have hx := hL x (List.mem_cons_self ..)
    refine ⟨by rw [List.sum_cons]; exact F.add hx hS, ?_⟩
    have e : (((x :: L).map (fun x => 1 + x)).prod - 1 - (x :: L).sum) =
        x * L.sum + ((L.map (fun x => 1 + x)).prod - 1 - L.sum) +
          x * ((L.map (fun x => 1 + x)).prod - 1 - L.sum) := by
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      noncomm_ring
    rw [e]
    have h1 : T (2 * h) (x * L.sum) := by
      have := F.mul hx hS
      rwa [two_mul]
    have h2 : T (2 * h) (x * ((L.map (fun x => 1 + x)).prod - 1 - L.sum)) :=
      F.mono (by omega) (F.mul hx hR)
    exact F.add (F.add h1 hR) h2

variable {τ : Tag} {K : Type} [Field K]

/-- The shift filtration on endomorphisms of the root module, for a degree `φ` on labels. -/
@[expose] def Sh (φ : Label τ → ℤ) (k : ℤ) (f : Module.End K (RootModule τ K)) : Prop :=
  ∀ a b, f (Finsupp.single b 1) a ≠ 0 → φ b + k ≤ φ a

theorem filt_Sh (φ : Label τ → ℤ) : Filt (Module.End K (RootModule τ K)) (Sh φ) where
  zero k := fun a b h => absurd (by simp) h
  add {k x y} hx hy := fun a b h => by
    rw [LinearMap.add_apply, Finsupp.add_apply] at h
    by_cases h1 : x (Finsupp.single b 1) a = 0
    · rw [h1, zero_add] at h; exact hy a b h
    · exact hx a b h1
  neg {k x} hx := fun a b h => by
    rw [LinearMap.neg_apply, Finsupp.neg_apply] at h
    exact hx a b (neg_ne_zero.1 h)
  mono {j k x} hjk hx := fun a b h => by have := hx a b h; omega
  mul {j k x y} hx hy := fun a b h => by
    rw [Module.End.mul_apply, ← Finsupp.sum_single (y (Finsupp.single b 1)), Finsupp.sum, map_sum,
      Finsupp.finsetSum_apply] at h
    obtain ⟨c, hc, hc'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul] at hc'
    have h1 := hx a c (right_ne_zero_of_mul hc')
    have h2 := hy c b (Finsupp.mem_support_iff.mp hc)
    omega

theorem Sh_smul (φ : Label τ → ℤ) {k : ℤ} {f : Module.End K (RootModule τ K)} (c : K)
    (hf : Sh φ k f) : Sh φ k (c • f) := fun a b h => by
  rw [LinearMap.smul_apply, Finsupp.smul_apply, smul_eq_mul] at h
  exact hf a b (right_ne_zero_of_mul h)

theorem Filt.sum_mem {R : Type*} [Ring R] {T : ℤ → R → Prop} (F : Filt R T) {k : ℤ}
    (L : List R) (hL : ∀ x ∈ L, T k x) : T k L.sum := by
  induction L with
  | nil => simpa using F.zero k
  | cons x L ih =>
    rw [List.sum_cons]
    exact F.add (hL x (List.mem_cons_self ..)) (ih fun y hy => hL y (List.mem_cons_of_mem _ hy))

theorem list_sum_apply {ι : Type*} (L : List ι) (F : ι → Module.End K (RootModule τ K))
    (b a : Label τ) :
    ((L.map F).sum) (Finsupp.single b 1) a = (L.map fun p => F p (Finsupp.single b 1) a).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp [List.sum_cons, ih]

theorem pinnedE_entry {α : Fin τ.rank → ℤ} (hα : IsRoot τ α) {a b : Label τ}
    (h : pinnedE τ K α (Finsupp.single b 1) a ≠ 0) : labelWt τ a = labelWt τ b + α := by
  have := mapsLabelWt_pinnedCoeff (τ := τ) (K := K) hα (k := 1) le_rfl a b
    (by rwa [pinnedCoeff_one])
  simpa using this

theorem pinnedE_ne_zero (α : Fin τ.rank → ℤ) :
    ∃ a b : Label τ, pinnedE τ K α (Finsupp.single b 1) a ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have h0 : pinnedE τ K α = 0 := by
    refine LinearMap.ext fun x => ?_
    have : ∀ b, pinnedE τ K α (Finsupp.single b 1) = 0 := fun b => Finsupp.ext fun a => hcon a b
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single b r => rw [← Finsupp.smul_single_one, map_smul, this, smul_zero]; rfl
  have := smul_pinnedE_injective (τ := τ) (R := K) α (a₁ := 1) (a₂ := 0) (by simp [h0])
  exact one_ne_zero this

section Lead

variable (ρ : (Fin τ.rank → ℤ) → ℤ) (hρ : ∀ u v, ρ (u + v) = ρ u + ρ v)
include hρ

theorem rho_nsmul (k : ℕ) (v : Fin τ.rank → ℤ) : ρ (k • v) = k * ρ v := by
  have h0 : ρ 0 = 0 := by
    have := hρ 0 0
    rw [add_zero] at this; omega
  induction k with
  | zero => simp [h0]
  | succ k ih => rw [succ_nsmul, hρ, ih]; push_cast; ring

theorem sh_of_maps {f : Module.End K (RootModule τ K)} {α : Fin τ.rank → ℤ} {k : ℕ}
    (hf : MapsLabelWt f (· + k • α)) : Sh (fun a => ρ (labelWt τ a)) (k * ρ α) f := by
  intro a b h
  have := hf a b h
  simp only [this, hρ, rho_nsmul ρ hρ]
  exact le_of_eq rfl

theorem pinned_parts {α : Fin τ.rank → ℤ} (hα : IsRoot τ α) (h1 : 1 ≤ ρ α) (c : K) :
    Sh (fun a => ρ (labelWt τ a)) (ρ α) ((pinnedX τ K α c : Module.End K (RootModule τ K)) - 1) ∧
    Sh (fun a => ρ (labelWt τ a)) (ρ α + 1)
      ((pinnedX τ K α c : Module.End K (RootModule τ K)) - 1 - c • pinnedE τ K α) := by
  set F := filt_Sh (τ := τ) (K := K) (fun a => ρ (labelWt τ a))
  have hP : ∀ k : ℕ, 1 ≤ k → Sh (fun a => ρ (labelWt τ a)) (k * ρ α) (pinnedCoeff τ K α k) :=
    fun k hk => sh_of_maps ρ hρ (mapsLabelWt_pinnedCoeff hα hk)
  have hsum : (pinnedX τ K α c : Module.End K (RootModule τ K)) - 1 - c • pinnedE τ K α =
      c ^ 2 • pinnedCoeff τ K α 2 + c ^ 3 • pinnedCoeff τ K α 3 := by
    rw [pinnedX_eq_sum]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_smul,
      pinnedCoeff_zero, pow_one, pinnedCoeff_one]
    abel
  have h2 : Sh (fun a => ρ (labelWt τ a)) (ρ α + 1)
      (c ^ 2 • pinnedCoeff τ K α 2 + c ^ 3 • pinnedCoeff τ K α 3) := by
    refine F.add (Sh_smul _ _ (F.mono ?_ (hP 2 (by norm_num)))) (Sh_smul _ _ (F.mono ?_
      (hP 3 (by norm_num)))) <;> push_cast <;> omega
  refine ⟨?_, hsum ▸ h2⟩
  have hE : Sh (fun a => ρ (labelWt τ a)) (ρ α) (c • pinnedE τ K α) := by
    refine Sh_smul _ _ (F.mono ?_ (pinnedCoeff_one (τ := τ) (R := K) α ▸ hP 1 le_rfl))
    push_cast; omega
  have : (pinnedX τ K α c : Module.End K (RootModule τ K)) - 1 =
      (pinnedX τ K α c - 1 - c • pinnedE τ K α) + c • pinnedE τ K α := by abel
  rw [this]
  exact F.add (F.mono (by omega) (hsum ▸ h2)) hE

theorem lead (m : ℤ) (L : List ((Fin τ.rank → ℤ) × K)) (hnd : (L.map Prod.fst).Nodup)
    (hroot : ∀ p ∈ L, IsRoot τ p.1 ∧ 1 ≤ ρ p.1 ∧ ρ p.1 ≤ m)
    (hne : ∃ p ∈ L, p.2 ≠ 0) :
    ∃ a b : Label τ, ∃ h : ℤ, 1 ≤ h ∧ h ≤ m ∧ ρ (labelWt τ a) = ρ (labelWt τ b) + h ∧
      (((L.map fun p => (pinnedX τ K p.1 p.2 : Module.End K (RootModule τ K))).prod) - 1)
        (Finsupp.single b 1) a ≠ 0 := by
  classical
  set φ : Label τ → ℤ := fun a => ρ (labelWt τ a) with hφ
  set F := filt_Sh (τ := τ) (K := K) φ
  obtain ⟨h, ⟨p0, hp0, hp0c, hp0h⟩, hmin⟩ := Int.exists_least_of_bdd
    (P := fun z => ∃ p ∈ L, p.2 ≠ 0 ∧ ρ p.1 = z)
    ⟨1, fun z ⟨p, hp, _, hz⟩ => hz ▸ (hroot p hp).2.1⟩ (by
      obtain ⟨p, hp, hc⟩ := hne
      exact ⟨_, p, hp, hc, rfl⟩)
  have hmin' : ∀ p ∈ L, p.2 ≠ 0 → h ≤ ρ p.1 := fun p hp hc => hmin _ ⟨p, hp, hc, rfl⟩
  have h1 : 1 ≤ h := hp0h ▸ (hroot p0 hp0).2.1
  have hhm : h ≤ m := hp0h ▸ (hroot p0 hp0).2.2
  set X : (Fin τ.rank → ℤ) × K → Module.End K (RootModule τ K) :=
    fun p => (pinnedX τ K p.1 p.2 : Module.End K (RootModule τ K)) - 1 with hX
  set Y : (Fin τ.rank → ℤ) × K → Module.End K (RootModule τ K) :=
    fun p => X p - p.2 • pinnedE τ K p.1 with hY
  have hXY : ∀ p ∈ L, Sh φ h (X p) ∧ Sh φ (h + 1) (Y p) := by
    intro p hp
    by_cases hc : p.2 = 0
    · have : X p = 0 := by simp [hX, hc, pinnedX_zero]
      have hY0 : Y p = 0 := by simp [hY, this, hc]
      exact ⟨this ▸ F.zero _, hY0 ▸ F.zero _⟩
    · obtain ⟨hr, hl, -⟩ := hroot p hp
      obtain ⟨hA, hB⟩ := pinned_parts ρ hρ hr hl p.2
      have := hmin' p hp hc
      exact ⟨F.mono this hA, F.mono (by omega) hB⟩
  have hexp := (F.prod_expand (h := h) (by omega) (L.map X) (by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact (hXY p hp).1)).2
  have hprod : ((L.map X).map (fun x => 1 + x)).prod =
      (L.map fun p => (pinnedX τ K p.1 p.2 : Module.End K (RootModule τ K))).prod := by
    rw [List.map_map]
    congr 1
    exact List.map_congr_left fun p _ => by simp [hX]
  rw [hprod] at hexp
  set n := (L.map fun p => (pinnedX τ K p.1 p.2 : Module.End K (RootModule τ K))).prod - 1
    with hn
  have hsplit : n = (L.map fun p => p.2 • pinnedE τ K p.1).sum + (L.map Y).sum +
      (n - (L.map X).sum) := by
    have : (L.map X).sum = (L.map fun p => p.2 • pinnedE τ K p.1).sum + (L.map Y).sum := by
      rw [← List.sum_map_add]
      exact congrArg List.sum (List.map_congr_left fun p _ => by simp [hY])
    rw [this]; abel
  have hY' : Sh φ (h + 1) ((L.map Y).sum) :=
    F.sum_mem _ fun x hx => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      exact (hXY p hp).2
  have hR : Sh φ (h + 1) (n - (L.map X).sum) := by
    refine F.mono (k := 2 * h) (by omega) ?_
    have e : n - (L.map X).sum = (L.map fun p =>
        (pinnedX τ K p.1 p.2 : Module.End K (RootModule τ K))).prod - 1 - (L.map X).sum := rfl
    rw [e]; exact hexp
  obtain ⟨a, b, hab⟩ := pinnedE_ne_zero (τ := τ) (K := K) p0.1
  have hwt : labelWt τ a = labelWt τ b + p0.1 := pinnedE_entry (hroot p0 hp0).1 hab
  have hφa : φ a = φ b + h := by
    simp only [hφ, hwt, hρ, hp0h]
  refine ⟨a, b, h, h1, hhm, hφa, ?_⟩
  have hrest : ((L.map Y).sum + (n - (L.map X).sum)) (Finsupp.single b 1) a = 0 := by
    by_contra hne'
    have := (F.add hY' hR) a b hne'
    omega
  have h1 : n (Finsupp.single b 1) a =
      ((L.map fun p => p.2 • pinnedE τ K p.1).sum) (Finsupp.single b 1) a +
      ((L.map Y).sum + (n - (L.map X).sum)) (Finsupp.single b 1) a := by
    calc n (Finsupp.single b 1) a
        = (((L.map fun p => p.2 • pinnedE τ K p.1).sum) + ((L.map Y).sum + (n - (L.map X).sum)))
            (Finsupp.single b 1) a := by
          rw [← add_assoc, ← hsplit]
      _ = _ := by rw [LinearMap.add_apply, Finsupp.add_apply]
  rw [h1, hrest, add_zero, list_sum_apply]
  simp only [LinearMap.smul_apply, Finsupp.smul_apply, smul_eq_mul]
  set t : (Fin τ.rank → ℤ) × K → K := fun p => p.2 * pinnedE τ K p.1 (Finsupp.single b 1) a with ht
  have hL : L.Nodup := List.Nodup.of_map _ hnd
  have hzero : ∀ q ∈ L.erase p0, t q = 0 := by
    intro q hq
    rw [hL.mem_erase_iff] at hq
    by_contra htq
    have hE : pinnedE τ K q.1 (Finsupp.single b 1) a ≠ 0 := right_ne_zero_of_mul htq
    have hw := pinnedE_entry (hroot q hq.2).1 hE
    have : q.1 = p0.1 := add_left_cancel (hw.symm.trans hwt)
    exact hq.1 (List.inj_on_of_nodup_map hnd hq.2 hp0 this)
  have hperm := (List.perm_cons_erase hp0).map t
  show ((L.map t).sum) ≠ 0
  rw [hperm.sum_eq, List.map_cons, List.sum_cons,
    (List.sum_eq_zero fun x hx => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
      exact hzero q hq : ((L.erase p0).map t).sum = 0), add_zero]
  exact mul_ne_zero hp0c hab

end Lead

end CFSG.LeanEval.Ore.ExcSmall.Fpf
