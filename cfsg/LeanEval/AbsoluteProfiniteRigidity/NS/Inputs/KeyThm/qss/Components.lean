module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.Interface
public import Mathlib.GroupTheory.NoncommPiCoprod
public import Mathlib.GroupTheory.Commutator.Basic

/-! # Components of a quasi-semisimple chief section (node `kt-qss`)

`N / Z` a non-abelian minimal normal subgroup of `G / Z`, `Z` central, `N` perfect.  Then `N` is
the central product of `n` conjugate quasisimple subgroups ("components"), permuted transitively
by `G`.  We package this as a surjection `π : S^I → N` from the direct power of one quasisimple
group `S`, under which conjugation by any `g ∈ G` corresponds to a *twisted permutation* of the
coordinates. -/

public section

namespace NikolovSegal.KeyThm.QSS

universe u

namespace Comp

open Subgroup
open scoped commutatorElement

variable {G : Type u} [Group G]

/-- The conjugate subgroup `g H g⁻¹`. -/
def cj (g : G) (H : Subgroup G) : Subgroup G := H.map (MulAut.conj g)

theorem mem_cj {g x : G} {H : Subgroup G} : x ∈ cj g H ↔ g⁻¹ * x * g ∈ H := by
  simp only [cj, Subgroup.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [mul_assoc] using hy
  · intro h
    exact ⟨_, h, by simp [mul_assoc]⟩

theorem cj_cj (a b : G) (H : Subgroup G) : cj a (cj b H) = cj (a * b) H := by
  ext x; simp [mem_cj, mul_assoc]

theorem cj_one (H : Subgroup G) : cj 1 H = H := by
  ext x; simp [mem_cj]

theorem cj_inv_cj (g : G) (H : Subgroup G) : cj g⁻¹ (cj g H) = H := by
  rw [cj_cj, inv_mul_cancel, cj_one]

theorem cj_cj_inv (g : G) (H : Subgroup G) : cj g (cj g⁻¹ H) = H := by
  rw [cj_cj, mul_inv_cancel, cj_one]

theorem cj_normal (g : G) (H : Subgroup G) [hH : H.Normal] : cj g H = H := by
  ext x
  rw [mem_cj]
  constructor
  · intro h
    simpa [mul_assoc] using hH.conj_mem _ h g
  · intro h
    simpa using hH.conj_mem _ h g⁻¹

theorem cj_mono {g : G} {A B : Subgroup G} (h : A ≤ B) : cj g A ≤ cj g B :=
  Subgroup.map_mono h

theorem cj_le_cj_iff {g : G} {A B : Subgroup G} : cj g A ≤ cj g B ↔ A ≤ B :=
  ⟨fun h => by simpa [cj_inv_cj] using cj_mono (g := g⁻¹) h, cj_mono⟩

theorem cj_commutator (g : G) (A B : Subgroup G) : cj g ⁅A, B⁆ = ⁅cj g A, cj g B⁆ :=
  Subgroup.map_commutator _ _ _

theorem cj_sup (g : G) (A B : Subgroup G) : cj g (A ⊔ B) = cj g A ⊔ cj g B :=
  Subgroup.map_sup _ _ _

theorem cj_iSup {ι : Sort*} (g : G) (f : ι → Subgroup G) : cj g (⨆ i, f i) = ⨆ i, cj g (f i) :=
  Subgroup.map_iSup _ _

theorem cj_eq_iff {g : G} {H : Subgroup G} : cj g H = H ↔ g ∈ normalizer (H : Set G) :=
  Subgroup.mem_normalizer_iff_map_conj_eq.symm

theorem cj_normalizer (g : G) (H : Subgroup G) :
    normalizer (cj g H : Set G) = cj g (normalizer (H : Set G)) := by
  ext x
  rw [mem_cj, ← cj_eq_iff, ← cj_eq_iff, cj_cj]
  constructor
  · intro h
    have := congrArg (cj g⁻¹) h
    simpa [cj_cj, cj_inv_cj, cj_one, mul_assoc] using this
  · intro h
    have := congrArg (cj g) h
    rw [cj_cj] at this
    simpa [mul_assoc] using this

theorem normal_of_cj {J : Subgroup G} (h : ∀ g, cj g J ≤ J) : J.Normal :=
  ⟨fun n hn g => h g (by rw [mem_cj]; simpa [mul_assoc] using hn)⟩

theorem le_normalizer_of_conj {A K : Subgroup G} (h : ∀ y ∈ A, ∀ k ∈ K, y * k * y⁻¹ ∈ K) :
    A ≤ normalizer (K : Set G) :=
  Subgroup.le_normalizer_iff.mpr h

/-- Central factors do not change commutators. -/
theorem comm_central {a b c d : G} (hc : c ∈ center G) (hd : d ∈ center G) :
    ⁅c * a, d * b⁆ = ⁅a, b⁆ := by
  rw [Subgroup.mem_center_iff] at hc hd
  have h1 : ∀ w, c * w * c⁻¹ = w := fun w => by rw [← hc w]; group
  have h2 : ∀ w, d * w * d⁻¹ = w := fun w => by rw [← hd w]; group
  have h3 : ∀ x, x * d * x⁻¹ = d := fun x => by rw [hd x]; group
  calc ⁅c * a, d * b⁆ = c * (a * (d * b) * a⁻¹) * c⁻¹ * (d * b)⁻¹ := by
        simp only [commutatorElement_def]; group
    _ = (a * d * a⁻¹) * (a * b * a⁻¹ * b⁻¹) * d⁻¹ := by rw [h1]; group
    _ = ⁅a, b⁆ := by rw [h3, h2, commutatorElement_def]

/-- The subgroup of elements commuting modulo `Z` with all of `A`. -/
def zc (Z : Subgroup G) [Z.Normal] (A : Subgroup G) : Subgroup G where
  carrier := {g | ∀ h ∈ A, ⁅g, h⁆ ∈ Z}
  one_mem' := by intro h _; simp [Z.one_mem]
  mul_mem' := by
    intro g₁ g₂ h₁ h₂ h hh
    have e : ⁅g₁ * g₂, h⁆ = g₁ * ⁅g₂, h⁆ * g₁⁻¹ * ⁅g₁, h⁆ := by
      simp only [commutatorElement_def]; group
    rw [e]
    exact Z.mul_mem (Subgroup.Normal.conj_mem inferInstance _ (h₂ h hh) g₁) (h₁ h hh)
  inv_mem' := by
    intro g h₁ h hh
    have e : ⁅g⁻¹, h⁆ = g⁻¹ * ⁅g, h⁆⁻¹ * g⁻¹⁻¹ := by
      simp only [commutatorElement_def]; group
    rw [e]
    exact Subgroup.Normal.conj_mem inferInstance _ (Z.inv_mem (h₁ h hh)) g⁻¹

theorem le_zc_iff {Z : Subgroup G} [Z.Normal] {A B : Subgroup G} : B ≤ zc Z A ↔ ⁅B, A⁆ ≤ Z := by
  rw [Subgroup.commutator_le]; rfl

theorem commutator_sup_le {Z : Subgroup G} [Z.Normal] (hZc : Z ≤ center G) (A B : Subgroup G) :
    ⁅A ⊔ Z, B ⊔ Z⁆ ≤ ⁅A, B⁆ := by
  rw [Subgroup.commutator_le]
  intro x hx y hy
  rw [← SetLike.mem_coe, Subgroup.mul_normal, Set.mem_mul] at hx hy
  obtain ⟨a, ha, z, hz, rfl⟩ := hx
  obtain ⟨b, hb, w, hw, rfl⟩ := hy
  rw [Subgroup.mem_center_iff.mp (hZc hz) a, Subgroup.mem_center_iff.mp (hZc hw) b,
    comm_central (hZc hz) (hZc hw)]
  exact Subgroup.commutator_mem_commutator ha hb

/-- `M` is a minimal subgroup strictly above `Z`, contained in `N` and normalised by `N`. -/
@[expose] def IsMinS (N Z M : Subgroup G) : Prop :=
  Z < M ∧ M ≤ N ∧ N ≤ normalizer (M : Set G) ∧
    ∀ K : Subgroup G, Z ≤ K → K ≤ M → N ≤ normalizer (K : Set G) → K = Z ∨ K = M

section
variable {N Z : Subgroup G} [N.Normal] [Z.Normal]

theorem exists_minS [Finite G] (hZN : Z < N) : ∃ M, IsMinS N Z M := by
  haveI : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
  obtain ⟨M, ⟨hZM, hMN, hMn⟩, hmin⟩ := (wellFounded_lt (α := Subgroup G)).has_min
    {K | Z < K ∧ K ≤ N ∧ N ≤ normalizer (K : Set G)} ⟨N, hZN, le_rfl, Subgroup.le_normalizer⟩
  refine ⟨M, hZM, hMN, hMn, fun K hZK hKM hKn => ?_⟩
  rcases eq_or_lt_of_le hZK with h | h
  · exact Or.inl h.symm
  · right
    by_contra hne
    exact hmin K ⟨h, hKM.trans hMN, hKn⟩ (lt_of_le_of_ne hKM hne)

theorem IsMinS.conj {M : Subgroup G} (hM : IsMinS N Z M) (g : G) : IsMinS N Z (cj g M) := by
  obtain ⟨hZM, hMN, hMn, hmin⟩ := hM
  have hZ : cj g Z = Z := cj_normal g Z
  have hN : cj g N = N := cj_normal g N
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hZ]
    exact lt_of_le_not_ge (cj_mono hZM.le) (fun h => hZM.not_ge (cj_le_cj_iff.mp h))
  · rw [← hN]; exact cj_mono hMN
  · rw [cj_normalizer, ← hN]; exact cj_mono hMn
  · intro K hZK hKM hKn
    have h1 : Z ≤ cj g⁻¹ K := by rw [← cj_normal g⁻¹ Z]; exact cj_mono hZK
    have h2 : cj g⁻¹ K ≤ M := by rw [← cj_inv_cj g M]; exact cj_mono hKM
    have h3 : N ≤ normalizer (cj g⁻¹ K : Set G) := by
      rw [cj_normalizer, ← cj_normal g⁻¹ N]; exact cj_mono hKn
    rcases hmin _ h1 h2 h3 with h | h
    · left; rw [← cj_cj_inv g K, h, hZ]
    · right; rw [← cj_cj_inv g K, h]

theorem IsMinS.inf_eq {M₁ M₂ : Subgroup G} (h1 : IsMinS N Z M₁) (h2 : IsMinS N Z M₂)
    (hne : M₁ ≠ M₂) : M₁ ⊓ M₂ = Z := by
  have hn : N ≤ normalizer ((M₁ ⊓ M₂ : Subgroup G) : Set G) := by
    rw [le_normalizer_iff]
    intro n hn k hk
    exact ⟨le_normalizer_iff.mp h1.2.2.1 n hn k hk.1, le_normalizer_iff.mp h2.2.2.1 n hn k hk.2⟩
  rcases h1.2.2.2 _ (le_inf h1.1.le h2.1.le) inf_le_left hn with h | h
  · exact h
  · exfalso
    rcases h2.2.2.2 M₁ h1.1.le (inf_eq_left.mp h) h1.2.2.1 with h' | h'
    · exact h1.1.ne h'.symm
    · exact hne h'

theorem IsMinS.comm_le {M₁ M₂ : Subgroup G} (h1 : IsMinS N Z M₁) (h2 : IsMinS N Z M₂)
    (hne : M₁ ≠ M₂) : ⁅M₁, M₂⁆ ≤ Z := by
  rw [← h1.inf_eq h2 hne, Subgroup.commutator_le]
  intro x hx y hy
  refine ⟨?_, ?_⟩
  · have : y * x⁻¹ * y⁻¹ ∈ M₁ := le_normalizer_iff.mp h1.2.2.1 y (h2.2.1 hy) _ (inv_mem hx)
    simpa [commutatorElement_def, mul_assoc] using mul_mem hx this
  · have : x * y * x⁻¹ ∈ M₂ := le_normalizer_iff.mp h2.2.2.1 x (h1.2.1 hx) _ hy
    simpa [commutatorElement_def] using mul_mem this (inv_mem hy)

theorem IsMinS.normalizer_comm {M : Subgroup G} (hM : IsMinS N Z M) :
    N ≤ normalizer ((⁅M, M⁆ ⊔ Z : Subgroup G) : Set G) := by
  intro n hn
  rw [← cj_eq_iff, cj_sup, cj_commutator, cj_eq_iff.mpr (hM.2.2.1 hn), cj_normal]

/-- `N` fixes each component under conjugation. -/
theorem IsMinS.cj_eq {M : Subgroup G} (hM : IsMinS N Z M) {n : G} (hn : n ∈ N) : cj n M = M :=
  cj_eq_iff.mpr (hM.2.2.1 hn)

/-- Commutators in one member commute with every other member. -/
theorem IsMinS.commute_comm {M₁ M₂ : Subgroup G} (h1 : IsMinS N Z M₁) (h2 : IsMinS N Z M₂)
    (hne : M₁ ≠ M₂) (hZc : Z ≤ center G) {x y : G} (hx : x ∈ ⁅M₁, M₁⁆) (hy : y ∈ M₂) :
    Commute x y := by
  have : ⁅M₁, M₁⁆ ≤ centralizer (M₂ : Set G) := by
    rw [Subgroup.commutator_le]
    intro a ha b hb
    rw [Subgroup.mem_centralizer_iff]
    intro c hc
    have hca : ⁅c, a⁆ ∈ Z := h2.comm_le h1 (Ne.symm hne) (commutator_mem_commutator hc ha)
    have hcb : ⁅c, b⁆ ∈ Z := h2.comm_le h1 (Ne.symm hne) (commutator_mem_commutator hc hb)
    have e : c * ⁅a, b⁆ * c⁻¹ = ⁅⁅c, a⁆ * a, ⁅c, b⁆ * b⁆ := by
      simp only [commutatorElement_def]; group
    rw [comm_central (hZc hca) (hZc hcb)] at e
    calc c * ⁅a, b⁆ = c * ⁅a, b⁆ * c⁻¹ * c := by group
      _ = ⁅a, b⁆ * c := by rw [e]
  exact (Subgroup.mem_centralizer_iff.mp (this hx) y hy).symm

variable (hZN : Z < N) (hZc : Z ≤ center G) (hperf : ⁅N, N⁆ = N)
  (hmin : ∀ M : Subgroup G, M.Normal → Z ≤ M → M ≤ N → M = Z ∨ M = N)
include hZN hZc hperf hmin

/-- No subgroup strictly above `Z` in `N` commutes with `N` modulo `Z`. -/
theorem no_zcomm {M : Subgroup G} (hZM : Z < M) (hMN : M ≤ N) (hc : ⁅M, N⁆ ≤ Z) : False := by
  let Z₂ := N ⊓ zc Z N
  have hnorm : Z₂.Normal := ⟨fun n hn g => ⟨Normal.conj_mem inferInstance n hn.1 g, fun h hh => by
    have e : ⁅g * n * g⁻¹, h⁆ = g * ⁅n, g⁻¹ * h * g⁆ * g⁻¹ := by
      simp only [commutatorElement_def]; group
    rw [e]
    have hh' : g⁻¹ * h * g ∈ N := by simpa using Normal.conj_mem inferInstance h hh g⁻¹
    exact Normal.conj_mem inferInstance _ (hn.2 _ hh') g⟩⟩
  have hZZ : Z ≤ Z₂ := fun z hz => ⟨hZN.le hz, fun h _ => by
    rw [commutatorElement_eq_one_iff_mul_comm.mpr ((Subgroup.mem_center_iff.mp (hZc hz) h).symm)]
    exact Z.one_mem⟩
  rcases hmin Z₂ hnorm hZZ inf_le_left with h | h
  · have : M ≤ Z₂ := le_inf hMN (le_zc_iff.mpr hc)
    exact hZM.not_ge (this.trans h.le)
  · have : ⁅N, N⁆ ≤ Z := le_zc_iff.mp (h.symm.le.trans inf_le_right)
    rw [hperf] at this
    exact hZN.not_ge this

theorem iSup_minS [Finite G] : ⨆ M : {M // IsMinS N Z M}, (M : Subgroup G) = N := by
  obtain ⟨M₀, h₀⟩ := exists_minS hZN
  set J := ⨆ M : {M // IsMinS N Z M}, (M : Subgroup G)
  have hJ : J.Normal := normal_of_cj fun g => by
    rw [cj_iSup]; exact iSup_le fun M => le_iSup_of_le ⟨_, M.2.conj g⟩ le_rfl
  have hM₀ : M₀ ≤ J := le_iSup_of_le ⟨M₀, h₀⟩ le_rfl
  rcases hmin J hJ (h₀.1.le.trans hM₀) (iSup_le fun M => M.2.2.1) with h | h
  · exact absurd (hM₀.trans h.le) h₀.1.not_ge
  · exact h

theorem IsMinS.not_comm [Finite G] {M : Subgroup G} (hM : IsMinS N Z M) : ¬ ⁅M, M⁆ ≤ Z := by
  intro hc
  refine no_zcomm hZN hZc hperf hmin hM.1 hM.2.1 ?_
  rw [Subgroup.commutator_comm, ← le_zc_iff, ← iSup_minS hZN hZc hperf hmin]
  refine iSup_le fun M' => ?_
  by_cases h : (M' : Subgroup G) = M
  · rw [h, le_zc_iff]; exact hc
  · rw [le_zc_iff]; exact M'.2.comm_le hM h

theorem IsMinS.exists_cj [Finite G] {M₀ M : Subgroup G} (h₀ : IsMinS N Z M₀)
    (hM : IsMinS N Z M) : ∃ g, cj g M₀ = M := by
  by_contra hne
  push Not at hne
  set J := ⨆ g : G, cj g M₀
  have hJ : J.Normal := normal_of_cj fun h => by
    rw [cj_iSup]; exact iSup_le fun g => le_iSup_of_le (h * g) (by rw [cj_cj])
  have hM₀ : M₀ ≤ J := le_iSup_of_le 1 (by rw [cj_one])
  rcases hmin J hJ (h₀.1.le.trans hM₀) (iSup_le fun g => (h₀.conj g).2.1) with h | h
  · exact absurd (hM₀.trans h.le) h₀.1.not_ge
  · refine no_zcomm hZN hZc hperf hmin hM.1 hM.2.1 ?_
    rw [Subgroup.commutator_comm, ← le_zc_iff, ← h]
    exact iSup_le fun g => le_zc_iff.mpr ((h₀.conj g).comm_le hM (hne g))

theorem IsMinS.sup_eq [Finite G] {M : Subgroup G} (hM : IsMinS N Z M) : ⁅M, M⁆ ⊔ Z = M := by
  rcases hM.2.2.2 _ le_sup_right (sup_le (Subgroup.commutator_le_self M) hM.1.le)
    hM.normalizer_comm with h | h
  · exact absurd (le_sup_left.trans h.le) (hM.not_comm hZN hZc hperf hmin)
  · exact h

theorem IsMinS.perfect [Finite G] {M : Subgroup G} (hM : IsMinS N Z M) :
    ⁅⁅M, M⁆, ⁅M, M⁆⁆ = ⁅M, M⁆ := by
  refine le_antisymm (Subgroup.commutator_le_self _) ?_
  calc ⁅M, M⁆ = ⁅⁅M, M⁆ ⊔ Z, ⁅M, M⁆ ⊔ Z⁆ := by rw [hM.sup_eq hZN hZc hperf hmin]
    _ ≤ _ := commutator_sup_le hZc _ _

theorem IsMinS.normal_sub [Finite G] {M : Subgroup G} (hM : IsMinS N Z M)
    (H : Subgroup ↥⁅M, M⁆) (hH : H.Normal) (hCH : center ↥⁅M, M⁆ ≤ H) :
    H = center ↥⁅M, M⁆ ∨ H = ⊤ := by
  have hsup := hM.sup_eq hZN hZc hperf hmin
  set H' := H.map ⁅M, M⁆.subtype with hH'
  have hH'Q : H' ≤ ⁅M, M⁆ := Subgroup.map_subtype_le H
  have hQM : ⁅M, M⁆ ≤ M := Subgroup.commutator_le_self M
  have hQn : ⁅M, M⁆ ≤ normalizer (H' : Set G) := by
    have := Subgroup.le_normalizer_map (H := H) ⁅M, M⁆.subtype
    rwa [normalizer_eq_top_iff.mpr hH, ← MonoidHom.range_eq_map, ⁅M, M⁆.range_subtype] at this
  set K := H' ⊔ Z with hK
  have hKM : K ≤ M := sup_le (hH'Q.trans hQM) hM.1.le
  have hKn : N ≤ normalizer (K : Set G) := by
    rw [← iSup_minS hZN hZc hperf hmin]
    refine iSup_le fun M' => ?_
    by_cases hMM : (M' : Subgroup G) = M
    · rw [hMM, ← hsup]
      refine sup_le (fun q hq => ?_) (fun z hz => ?_)
      · rw [← cj_eq_iff, hK, cj_sup, cj_eq_iff.mpr (hQn hq), cj_normal]
      · rw [← cj_eq_iff]
        ext k
        rw [mem_cj]
        have := Subgroup.mem_center_iff.mp (hZc hz) k
        rw [show z⁻¹ * k * z = k by rw [mul_assoc, this]; simp]
    · refine le_normalizer_of_conj fun y hy k hk => ?_
      have e : y * k * y⁻¹ = ⁅y, k⁆ * k := by simp only [commutatorElement_def]; group
      rw [e]
      exact K.mul_mem (le_sup_right (a := H')
        ((M'.2.comm_le hM hMM) (commutator_mem_commutator hy (hKM hk)))) hk
  rcases hM.2.2.2 K le_sup_right hKM hKn with h | h
  · left
    refine le_antisymm (fun x hx => ?_) hCH
    rw [Subgroup.mem_center_iff]
    intro y
    have hxK : (x : G) ∈ K := (le_sup_left : H' ≤ K) ⟨x, hx, rfl⟩
    rw [h] at hxK
    exact Subtype.ext (Subgroup.mem_center_iff.mp (hZc hxK) y)
  · right
    have hQH' : ⁅M, M⁆ ≤ H' := by
      calc ⁅M, M⁆ = ⁅K, K⁆ := by rw [h]
        _ ≤ ⁅H', H'⁆ := commutator_sup_le hZc _ _
        _ ≤ H' := Subgroup.commutator_le_self _
    refine eq_top_iff.mpr fun x _ => ?_
    obtain ⟨y, hy, hyx⟩ := hQH' x.2
    rwa [show y = x from Subtype.ext hyx] at hy

theorem IsMinS.isQuasisimple [Finite G] {M : Subgroup G} (hM : IsMinS N Z M) :
    IsQuasisimple ↥⁅M, M⁆ := by
  have hperfQ := hM.perfect hZN hZc hperf hmin
  have hQZ := hM.not_comm hZN hZc hperf hmin
  have key := hM.normal_sub hZN hZc hperf hmin
  set Q := ⁅M, M⁆ with hQ
  refine ⟨?_, ?_⟩
  · rw [commutator_def]
    apply Subgroup.map_injective (Subgroup.subtype_injective Q)
    rw [Subgroup.map_commutator, ← MonoidHom.range_eq_map, Q.range_subtype, hperfQ]
  · obtain ⟨x, hx, y, hy, hxy⟩ : ∃ x ∈ Q, ∃ y ∈ Q, x * y ≠ y * x := by
      by_contra h
      push Not at h
      apply hQZ
      rw [← hperfQ, Subgroup.commutator_le]
      intro x hx y hy
      rw [commutatorElement_eq_one_iff_mul_comm.mpr (h x hx y hy)]
      exact Z.one_mem
    have hxC : (⟨x, hx⟩ : Q) ∉ center Q := by
      intro h
      apply hxy
      exact (congrArg Subtype.val (Subgroup.mem_center_iff.mp h ⟨y, hy⟩)).symm
    haveI : Nontrivial (Q ⧸ center Q) :=
      ⟨⟨((⟨x, hx⟩ : Q) : Q ⧸ center Q), 1, by rw [Ne, QuotientGroup.eq_one_iff]; exact hxC⟩⟩
    refine { toNontrivial := inferInstance, eq_bot_or_eq_top_of_normal := fun Hb hHb => ?_ }
    have hsurj := QuotientGroup.mk'_surjective (center Q)
    have hCH : center Q ≤ Hb.comap (QuotientGroup.mk' (center Q)) := fun c hc => by
      show (c : Q ⧸ center Q) ∈ Hb
      rw [(QuotientGroup.eq_one_iff c).mpr hc]
      exact Hb.one_mem
    rcases key _ (hHb.comap _) hCH with h | h
    · left
      rw [← Subgroup.map_comap_eq_self_of_surjective hsurj Hb, h, QuotientGroup.map_mk'_self]
    · right
      rw [← Subgroup.map_comap_eq_self_of_surjective hsurj Hb, h,
        Subgroup.map_top_of_surjective _ hsurj]

end

/-- Conjugation by `h`, restricted to a subgroup it normalises. -/
@[expose] def conjAut (Q : Subgroup G) (h : G) (e : cj h Q = Q) : MulAut Q where
  toFun x := ⟨h * x * h⁻¹, by
    have : h * (x : G) * h⁻¹ ∈ cj h Q := mem_cj.mpr (by simp [mul_assoc])
    rw [e] at this; exact this⟩
  invFun x := ⟨h⁻¹ * x * h, by
    have h2 : (x : G) ∈ cj h Q := by rw [e]; exact x.2
    exact mem_cj.mp h2⟩
  left_inv x := by ext; simp [mul_assoc]
  right_inv x := by ext; simp [mul_assoc]
  map_mul' x y := by ext; simp [mul_assoc]

theorem conjAut_apply (Q : Subgroup G) (h : G) (e : cj h Q = Q) (x : Q) :
    ((conjAut Q h e x : Q) : G) = h * x * h⁻¹ := rfl

end Comp


/-- **Components.**  There are a finite quasisimple group `S`, a finite index type `I` and a
homomorphism `π : (I → S) →* G` with image `N` such that for every `g ∈ G`, conjugation by `g`
acts on `I → S` by a twisted permutation: `g⁻¹ π(x) g = π(s ↦ a_s (x (σ s)))`. -/
theorem components_data {G : Type u} [Group G] [Finite G] (N Z : Subgroup G) [N.Normal]
    [Z.Normal] (hZN : Z < N) (hZc : Z ≤ Subgroup.center G) (hperf : ⁅N, N⁆ = N)
    (hmin : ∀ M : Subgroup G, M.Normal → Z ≤ M → M ≤ N → M = Z ∨ M = N) :
    ∃ (S : Type u) (_ : Group S) (_ : Finite S) (I : Type u) (_ : Fintype I) (_ : DecidableEq I)
      (π : (I → S) →* G),
      IsQuasisimple S ∧ (∀ x, π x ∈ N) ∧ (∀ n ∈ N, ∃ x, π x = n) ∧
      ∀ g : G, ∃ (σ : Equiv.Perm I) (a : I → MulAut S),
        ∀ x : I → S, g⁻¹ * π x * g = π (fun s => a s (x (σ s))) := by
  classical
  obtain ⟨M₀, h₀⟩ := Comp.exists_minS hZN
  haveI : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
  let I := {M : Subgroup G // Comp.IsMinS N Z M}
  letI : Fintype I := Fintype.ofFinite I
  have hex : ∀ M : I, ∃ g, Comp.cj g M₀ = M := fun M => h₀.exists_cj hZN hZc hperf hmin M.2
  choose gM hgM using hex
  have hQ : ∀ M : I, Comp.cj (gM M) ⁅M₀, M₀⁆ = ⁅(M : Subgroup G), (M : Subgroup G)⁆ := fun M => by
    rw [Comp.cj_commutator, hgM M]
  let φ : ∀ _ : I, ↥⁅M₀, M₀⁆ →* G := fun M => (MulAut.conj (gM M)).toMonoidHom.comp
    ⁅M₀, M₀⁆.subtype
  have hφ : ∀ (M : I) x, φ M x = gM M * x * (gM M)⁻¹ := fun M x => by simp [φ, MulAut.conj_apply]
  have hφmem : ∀ (M : I) x, φ M x ∈ ⁅(M : Subgroup G), (M : Subgroup G)⁆ := fun M x => by
    rw [← hQ, Comp.mem_cj, hφ]; simp [mul_assoc]
  have hcomm : Pairwise fun i j : I => ∀ x y, Commute (φ i x) (φ j y) := by
    intro i j hij x y
    exact i.2.commute_comm j.2 (fun h => hij (Subtype.ext h)) hZc (hφmem i x)
      ((Subgroup.commutator_le_self _) (hφmem j y))
  let π := MonoidHom.noncommPiCoprod φ hcomm
  have hπ1 : ∀ M s, π (Pi.mulSingle M s) = φ M s := fun M s =>
    MonoidHom.noncommPiCoprod_mulSingle _ _ _
  have hrange : π.range = ⨆ M : I, (φ M).range := MonoidHom.noncommPiCoprod_range φ
  have hπN : π.range ≤ N := by
    rw [hrange]
    exact iSup_le fun M => by
      rintro _ ⟨x, rfl⟩
      exact M.2.2.1 ((Subgroup.commutator_le_self _) (hφmem M x))
  have hNπ : N ≤ π.range := by
    have h1 : N ≤ π.range ⊔ Z := by
      rw [← Comp.iSup_minS hZN hZc hperf hmin]
      refine iSup_le fun M => ?_
      rw [← M.2.sup_eq hZN hZc hperf hmin]
      refine sup_le_sup_right ?_ Z
      intro x hx
      rw [hrange]
      rw [← hQ M, Comp.mem_cj] at hx
      refine Subgroup.mem_iSup_of_mem M ⟨⟨(gM M)⁻¹ * x * gM M, hx⟩, ?_⟩
      rw [hφ]; simp [mul_assoc]
    calc N = ⁅N, N⁆ := hperf.symm
      _ ≤ ⁅π.range ⊔ Z, π.range ⊔ Z⁆ := Subgroup.commutator_mono h1 h1
      _ ≤ ⁅π.range, π.range⁆ := Comp.commutator_sup_le hZc _ _
      _ ≤ π.range := Subgroup.commutator_le_self _
  refine ⟨↥⁅M₀, M₀⁆, inferInstance, inferInstance, I, inferInstance, inferInstance, π,
    h₀.isQuasisimple hZN hZc hperf hmin, fun x => hπN ⟨x, rfl⟩, fun n hn => hNπ hn, ?_⟩
  intro g
  let σ : Equiv.Perm I :=
    { toFun := fun M => ⟨Comp.cj g M, M.2.conj g⟩
      invFun := fun M => ⟨Comp.cj g⁻¹ M, M.2.conj g⁻¹⟩
      left_inv := fun M => Subtype.ext (Comp.cj_inv_cj g M)
      right_inv := fun M => Subtype.ext (Comp.cj_cj_inv g M) }
  have hσ : ∀ M : I, (σ M : Subgroup G) = Comp.cj g M := fun M => rfl
  have hnorm : ∀ M : I, Comp.cj ((gM M)⁻¹ * g⁻¹ * gM (σ M)) ⁅M₀, M₀⁆ = ⁅M₀, M₀⁆ := fun M => by
    have : Comp.cj ((gM M)⁻¹ * g⁻¹ * gM (σ M)) M₀ = M₀ := by
      rw [← Comp.cj_cj, ← Comp.cj_cj, hgM (σ M), hσ, Comp.cj_inv_cj, ← hgM M, Comp.cj_inv_cj]
    rw [Comp.cj_commutator, this]
  let a : I → MulAut ↥⁅M₀, M₀⁆ := fun M => Comp.conjAut _ _ (hnorm M)
  refine ⟨σ, a, fun x => ?_⟩
  let T : (I → ↥⁅M₀, M₀⁆) →* (I → ↥⁅M₀, M₀⁆) :=
    { toFun := fun x s => a s (x (σ s))
      map_one' := by funext s; simp
      map_mul' := by intro x y; funext s; simp }
  have key : (MulAut.conj g⁻¹).toMonoidHom.comp π = π.comp T := by
    refine MonoidHom.pi_ext fun M s => ?_
    have hT : T (Pi.mulSingle M s) = Pi.mulSingle (σ.symm M) (a (σ.symm M) s) := by
      funext M'
      simp only [T, MonoidHom.coe_mk, OneHom.coe_mk, Pi.mulSingle_apply]
      by_cases hM' : M' = σ.symm M
      · subst hM'; simp
      · have : σ M' ≠ M := fun h => hM' (by rw [← h, Equiv.symm_apply_apply])
        simp [hM', this]
    have hval : ∀ M'' : I, φ M'' (a M'' s) = g⁻¹ * φ (σ M'') s * g := fun M'' => by
      rw [hφ, hφ, Comp.conjAut_apply]
      group
    simp only [MonoidHom.coe_comp, Function.comp_apply, hT, hπ1]
    rw [hval, Equiv.apply_symm_apply]
    simp [MulAut.conj_apply]
  have := DFunLike.congr_fun key x
  simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply, inv_inv] at this
  exact this

end NikolovSegal.KeyThm.QSS
