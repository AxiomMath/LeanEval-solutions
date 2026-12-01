module

public import LeanEval.Ore.Lie.ExcSmall.RadicalFpfCore
public import LeanEval.Ore.Lie.ExcSmall.RadicalFpfLead

/-!
# Leading homogeneous component of a product of root elements

Refines `Fpf.lead`: the shift-`h` part of `∏ pinnedX - 1` is an element of the span of the
`pinnedE α` with `ρ α = h`, and is non-zero.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcSmall.Fpf

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

variable {τ : Tag} {K : Type} [Field K]

/-- `f` is homogeneous of degree `k` for the labelling `φ`. -/
@[expose] def HomDeg (φ : Label τ → ℤ) (k : ℤ) (f : Module.End K (RootModule τ K)) : Prop :=
  ∀ a b, f (Finsupp.single b 1) a ≠ 0 → φ a = φ b + k

theorem homDeg_of_mem_span (ρ : (Fin τ.rank → ℤ) → ℤ)
    (hρ : ∀ u v : Fin τ.rank → ℤ, ρ (u + v) = ρ u + ρ v) (h : ℤ)
    {B : Module.End K (RootModule τ K)}
    (hB : B ∈ Submodule.span K {B | ∃ α, IsRoot τ α ∧ ρ α = h ∧ B = pinnedE τ K α}) :
    HomDeg (fun a => ρ (labelWt τ a)) h B := by
  induction hB using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨α, hα, hρα, rfl⟩ := hx
    intro a b hab
    have := pinnedE_entry hα hab
    simp only [this, hρ, hρα]
  | zero => intro a b hab; simp at hab
  | add x y _ _ hx hy =>
    intro a b hab
    rw [LinearMap.add_apply, Finsupp.add_apply] at hab
    by_cases h1 : x (Finsupp.single b 1) a = 0
    · rw [h1, zero_add] at hab; exact hy a b hab
    · exact hx a b h1
  | smul r x _ hx =>
    intro a b hab
    rw [LinearMap.smul_apply, Finsupp.smul_apply, smul_eq_mul] at hab
    exact hx a b (right_ne_zero_of_mul hab)

theorem lead_gen (ρ : (Fin τ.rank → ℤ) → ℤ)
    (hρ : ∀ u v : Fin τ.rank → ℤ, ρ (u + v) = ρ u + ρ v) (m : ℤ)
    (L : List ((Fin τ.rank → ℤ) × K)) (hnd : (L.map Prod.fst).Nodup)
    (hroot : ∀ p ∈ L, IsRoot τ p.1 ∧ 1 ≤ ρ p.1 ∧ ρ p.1 ≤ m)
    (hne : ∃ p ∈ L, p.2 ≠ 0) :
    ∃ h : ℤ, 1 ≤ h ∧ h ≤ m ∧ ∃ A : Module.End K (RootModule τ K),
      A ∈ Submodule.span K {B | ∃ α, IsRoot τ α ∧ ρ α = h ∧ B = pinnedE τ K α} ∧
      Sh (fun a => ρ (labelWt τ a)) (h + 1)
        (((L.map fun p => (pinnedX τ K p.1 p.2 : Module.End K (RootModule τ K))).prod - 1) - A) ∧
      ∃ a b : Label τ, A (Finsupp.single b 1) a ≠ 0 := by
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
  -- the leading component
  set E : (Fin τ.rank → ℤ) × K → Module.End K (RootModule τ K) :=
    fun p => p.2 • pinnedE τ K p.1 with hE
  set I : (Fin τ.rank → ℤ) × K → Module.End K (RootModule τ K) :=
    fun p => if ρ p.1 = h then E p else 0 with hI
  set D : (Fin τ.rank → ℤ) × K → Module.End K (RootModule τ K) :=
    fun p => if ρ p.1 = h then 0 else E p with hD
  have hED : ∀ p, E p = I p + D p := by
    intro p; by_cases hp : ρ p.1 = h <;> simp [hI, hD, hp]
  have hEsh : ∀ p ∈ L, p.2 ≠ 0 → Sh φ (ρ p.1) (E p) := by
    intro p hp _
    obtain ⟨hr, -, -⟩ := hroot p hp
    have hP : Sh φ (1 * ρ p.1) (pinnedCoeff τ K p.1 1) :=
      sh_of_maps ρ hρ (mapsLabelWt_pinnedCoeff hr le_rfl)
    refine Sh_smul _ _ (F.mono ?_ (pinnedCoeff_one (τ := τ) (R := K) p.1 ▸ hP))
    omega
  have hDsh : Sh φ (h + 1) (L.map D).sum := by
    refine F.sum_mem _ fun x hx => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    by_cases hph : ρ p.1 = h
    · simp only [hD, hph, if_true]; exact F.zero _
    · by_cases hc : p.2 = 0
      · have : E p = 0 := by simp [hE, hc]
        simp only [hD, hph, if_false, this]; exact F.zero _
      · have := hmin' p hp hc
        simp only [hD, hph, if_false]
        exact F.mono (by omega) (hEsh p hp hc)
  have hsplit : n = (L.map I).sum + (L.map D).sum + (L.map Y).sum + (n - (L.map X).sum) := by
    have : (L.map X).sum = (L.map E).sum + (L.map Y).sum := by
      rw [← List.sum_map_add]
      exact congrArg List.sum (List.map_congr_left fun p _ => by simp [hY, hE])
    have h2 : (L.map E).sum = (L.map I).sum + (L.map D).sum := by
      rw [← List.sum_map_add]
      exact congrArg List.sum (List.map_congr_left fun p _ => hED p)
    rw [this, h2]; abel
  have hY' : Sh φ (h + 1) ((L.map Y).sum) :=
    F.sum_mem _ fun x hx => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      exact (hXY p hp).2
  have hR : Sh φ (h + 1) (n - (L.map X).sum) := by
    refine F.mono (k := 2 * h) (by omega) ?_
    exact hexp
  refine ⟨h, h1, hhm, (L.map I).sum, ?_, ?_, ?_⟩
  · refine list_sum_mem fun x hx => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    by_cases hph : ρ p.1 = h
    · simp only [hI, hph, if_true, hE]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p.1, (hroot p hp).1, hph, rfl⟩)
    · simp only [hI, hph, if_false]; exact Submodule.zero_mem _
  · have : n - (L.map I).sum = (L.map D).sum + (L.map Y).sum + (n - (L.map X).sum) := by
      conv_lhs => rw [hsplit]
      abel
    rw [this]
    exact F.add (F.add hDsh hY') hR
  · obtain ⟨a, b, hab⟩ := pinnedE_ne_zero (τ := τ) (K := K) p0.1
    have hwt : labelWt τ a = labelWt τ b + p0.1 := pinnedE_entry (hroot p0 hp0).1 hab
    refine ⟨a, b, ?_⟩
    rw [list_sum_apply]
    set t : (Fin τ.rank → ℤ) × K → K := fun p => I p (Finsupp.single b 1) a with ht
    have hL : L.Nodup := List.Nodup.of_map _ hnd
    have hzero : ∀ q ∈ L.erase p0, t q = 0 := by
      intro q hq
      rw [hL.mem_erase_iff] at hq
      by_contra htq
      have hqh : ρ q.1 = h := by
        by_contra hqh; apply htq; simp [ht, hI, hqh]
      have htq' : q.2 * pinnedE τ K q.1 (Finsupp.single b 1) a ≠ 0 := by
        simpa [ht, hI, hqh, hE] using htq
      have hE' : pinnedE τ K q.1 (Finsupp.single b 1) a ≠ 0 := right_ne_zero_of_mul htq'
      have hw := pinnedE_entry (hroot q hq.2).1 hE'
      have : q.1 = p0.1 := add_left_cancel (hw.symm.trans hwt)
      exact hq.1 (List.inj_on_of_nodup_map hnd hq.2 hp0 this)
    have hperm := (List.perm_cons_erase hp0).map t
    show ((L.map t).sum) ≠ 0
    rw [hperm.sum_eq, List.map_cons, List.sum_cons,
      (List.sum_eq_zero fun x hx => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
        exact hzero q hq : ((L.erase p0).map t).sum = 0), add_zero]
    have : t p0 = p0.2 * pinnedE τ K p0.1 (Finsupp.single b 1) a := by
      simp [ht, hI, hp0h, hE]
    rw [this]
    exact mul_ne_zero hp0c hab

end CFSG.LeanEval.Ore.ExcSmall.Fpf
