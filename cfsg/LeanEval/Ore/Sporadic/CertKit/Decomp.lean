module

public import LeanEval.Ore.Sporadic.CertKit.Chain

/-!
# CertKit: `orb`, `base` and `card` from `|Gp| ≤ ∏ |T_i|`

If the level-`i` transversals `T_i ⊆ Gp` fix the base points `< i`, have pairwise distinct images
of point `i`, and `|Gp| ≤ ∏ |T_i|`, then the product map is a bijection, which yields the chain
facts (`GpFacts.orb`, `GpFacts.base`) and `|Gp| = ∏ |T_i|`.  Consumers therefore only need
`Nat.card Gp ≤ D.order` (e.g. from a presentation / the corpus order bound).
-/

public section

namespace CFSG.LeanEval.Ore.CertKit

open Equiv CFSG.LeanEval.Ore.Sporadic

variable {D : CertData} {Gp : Subgroup (P D.n)} {A B : P D.n}

open Classical in
/-- Elements of `Gp` fixing the base points `< i`. -/
noncomputable def Hset (D : CertData) (Gp : Subgroup (P D.n)) (i : ℕ) : Finset (P D.n) :=
  Finset.univ.filter fun x => x ∈ Gp ∧ ∀ j < i, app x j = j

/-- Membership in the pointwise-stabiliser chain: `x ∈ Hset D Gp i` iff `x ∈ Gp` and `x` fixes the points `< i`. -/
theorem mem_Hset {i : ℕ} {x : P D.n} :
    x ∈ Hset D Gp i ↔ x ∈ Gp ∧ ∀ j < i, app x j = j := by
  unfold Hset; simp

attribute [irreducible] Hset

/-- A chosen group element for a transversal code. -/
@[expose] noncomputable def tauOf (D : CertData) (Gp : Subgroup (P D.n)) (t : ℕ) : P D.n :=
  open Classical in if h : ∃ τ ∈ Gp, D.E.PR t τ then h.choose else 1

/-- Any code of an element of `Gp` is decoded by `tauOf` to such an element. -/
theorem tauOf_spec {t : ℕ} (h : ∃ τ ∈ Gp, D.E.PR t τ) :
    tauOf D Gp t ∈ Gp ∧ D.E.PR t (tauOf D Gp t) := by
  unfold tauOf
  rw [dif_pos h]
  exact h.choose_spec

/-- The map `(e, h) ↦ τ_e * h` of the level-`i` decomposition. -/
@[expose] noncomputable def fmap (D : CertData) (Gp : Subgroup (P D.n)) (i : ℕ) (p : ℕ × P D.n) : P D.n :=
  tauOf D Gp ((D.TsOf i).getD p.1 0) * p.2

section
variable (G : GenFacts D Gp A B) (hd : D.decompOK = true)
include G hd

/-- Consequences of `decompOK`: the orbit lists are the digits of the transversal codes, duplicate-free, and transversal elements fix the earlier points. -/
theorem decomp_parts :
    (∀ i < D.m, D.Olit.getD i [] = (D.TsOf i).map (fun t => D.E.dg t i)) ∧
    (∀ i < D.m, ((D.TsOf i).map fun t => D.E.dg t i).Nodup) ∧
    (∀ i < D.m, ∀ t ∈ D.TsOf i, ∀ j < i, D.E.dg t j = j) ∧
    D.prodA 0 D.m = D.order := by
  unfold CertData.decompOK at hd
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, decide_eq_true_eq]
    at hd
  obtain ⟨h1, h2⟩ := hd
  refine ⟨fun i hi => (h1 i hi).1.1, fun i hi => (h1 i hi).1.2, fun i hi t ht j hj => ?_, h2⟩
  have := (h1 i hi).2 t ht j hj
  simpa using this

/-- The factorisation map `(t, h) ↦ τ_t h` is injective on `range |TsOf i| × H_{i+1}` and lands in `H_i`. -/
theorem Hset_map (i : ℕ) (hi : i < D.m) :
    Set.MapsTo (fmap D Gp i) ↑((Finset.range (D.TsOf i).length) ×ˢ Hset D Gp (i + 1))
      ↑(Hset D Gp i) ∧
    Set.InjOn (fmap D Gp i) ↑((Finset.range (D.TsOf i).length) ×ˢ Hset D Gp (i + 1)) := by
  classical
  obtain ⟨hO, hNd, hfix, -⟩ := decomp_parts G hd
  have hmn := G.hmn
  have hT : ∀ t ∈ D.TsOf i, tauOf D Gp t ∈ Gp ∧ D.E.PR t (tauOf D Gp t) :=
    fun t ht => tauOf_spec (TsOf_mem G t i ht)
  have hlen : (D.Olit.getD i []).length = (D.TsOf i).length := by rw [hO i hi]; simp
  have hmem : ∀ e < (D.TsOf i).length, (D.TsOf i).getD e 0 ∈ D.TsOf i := by
    intro e he
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he]
    exact List.getElem_mem he
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hp
    obtain ⟨he, hh⟩ := hp
    rw [mem_Hset] at hh
    obtain ⟨hτG, hτc⟩ := hT _ (hmem p.1 he)
    simp only [Finset.mem_coe]
    rw [mem_Hset]
    refine ⟨Gp.mul_mem hτG hh.1, fun j hj => ?_⟩
    show app (tauOf D Gp ((D.TsOf i).getD p.1 0) * p.2) j = j
    rw [app_mul, hh.2 j (by omega), ← D.E.dg_pr hτc (by omega)]
    exact hfix i hi _ (hmem p.1 he) j hj
  · intro p hp q hq hpq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hp hq
    obtain ⟨he, hh⟩ := hp
    obtain ⟨he', hh'⟩ := hq
    rw [mem_Hset] at hh hh'
    obtain ⟨hτG, hτc⟩ := hT _ (hmem p.1 he)
    obtain ⟨hτG', hτc'⟩ := hT _ (hmem q.1 he')
    have hpt := congrArg (fun y => app y i) hpq
    simp only [fmap, app_mul, hh.2 i (by omega), hh'.2 i (by omega)] at hpt
    rw [← D.E.dg_pr hτc (by omega), ← D.E.dg_pr hτc' (by omega)] at hpt
    have hl1 : p.1 < ((D.TsOf i).map fun t => D.E.dg t i).length := by simpa using he
    have hl2 : q.1 < ((D.TsOf i).map fun t => D.E.dg t i).length := by simpa using he'
    have hge : ∀ e (h : e < (D.TsOf i).length), (D.TsOf i).getD e 0 = (D.TsOf i)[e] := by
      intro e h
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl
    have hidx : p.1 = q.1 := by
      have := (hNd i hi).getElem_inj_iff (i := p.1) (j := q.1) (hi := hl1) (hj := hl2)
      apply this.1
      simp only [List.getElem_map]
      rw [hge _ he, hge _ he'] at hpt
      exact hpt
    have hq1 : tauOf D Gp ((D.TsOf i).getD p.1 0) = tauOf D Gp ((D.TsOf i).getD q.1 0) := by
      rw [hidx]
    exact Prod.ext hidx (by
      simp only [fmap] at hpq
      rw [hq1] at hpq
      exact mul_left_cancel hpq)
  
/-- Orbit-stabiliser step: `|O_i| · |H_{i+1}| ≤ |H_i|`. -/
theorem Hset_step (i : ℕ) (hi : i < D.m) :
    (D.Olit.getD i []).length * (Hset D Gp (i + 1)).card ≤ (Hset D Gp i).card := by
  classical
  obtain ⟨hO, -, -, -⟩ := decomp_parts G hd
  have hlen : (D.Olit.getD i []).length = (D.TsOf i).length := by rw [hO i hi]; simp
  have hcard : ((Finset.range (D.TsOf i).length) ×ˢ Hset D Gp (i + 1)).card =
      (D.Olit.getD i []).length * (Hset D Gp (i + 1)).card := by
    rw [Finset.card_product, Finset.card_range, hlen]
  rw [← hcard]
  obtain ⟨h1, h2⟩ := Hset_map G hd i hi
  exact Finset.card_le_card_of_injOn _ h1 h2

omit G hd in
/-- The identity lies in every `Hset`. -/
theorem Hset_one (i : ℕ) : (1 : P D.n) ∈ Hset D Gp i := by
  rw [mem_Hset]; exact ⟨Gp.one_mem, fun j _ => app_one j⟩

omit G hd in
/-- `Hset D Gp 0` is all of `Gp`. -/
theorem Hset_zero_card : (Hset D Gp 0).card = Nat.card Gp := by
  classical
  have : Hset D Gp 0 = (Gp : Set (P D.n)).toFinset := by
    ext x; rw [mem_Hset]; simp
  rw [this, Set.toFinset_card, Nat.card_eq_fintype_card]
  rfl

/-- Lower bound on `|H_i|` by the product of the orbit lengths from level `i` on. -/
theorem prodA_low : ∀ d i, i + d = D.m → D.prodA i d ≤ (Hset D Gp i).card := by
  intro d
  induction d with
  | zero =>
    intro i _
    simp only [CertData.prodA]
    exact Finset.card_pos.2 ⟨1, Hset_one i⟩
  | succ d ih =>
    intro i hi
    have h1 := Hset_step G hd i (by omega)
    have h2 := ih (i + 1) (by omega)
    calc D.prodA i (d + 1) = (D.Olit.getD i []).length * D.prodA (i + 1) d := rfl
      _ ≤ (D.Olit.getD i []).length * (Hset D Gp (i + 1)).card := Nat.mul_le_mul_left _ h2
      _ ≤ _ := h1

/-- Upper bound on `|H_i|` by the product of the orbit lengths, given `|Gp| ≤ D.order`. -/
theorem prodA_up (hle : Nat.card Gp ≤ D.order) :
    ∀ i, i ≤ D.m → (Hset D Gp i).card ≤ D.prodA i (D.m - i) := by
  obtain ⟨-, -, -, hprod⟩ := decomp_parts G hd
  intro i
  induction i with
  | zero =>
    intro _
    rw [Hset_zero_card, Nat.sub_zero, hprod]; exact hle
  | succ i ih =>
    intro hi
    have h0 := ih (by omega)
    have h1 := Hset_step G hd i (by omega)
    have hm : D.m - i = (D.m - (i + 1)) + 1 := by omega
    rw [hm] at h0
    have h0' : (Hset D Gp i).card ≤ (D.Olit.getD i []).length * D.prodA (i + 1) (D.m - (i + 1)) := h0
    have hpos : 0 < (Hset D Gp i).card := Finset.card_pos.2 ⟨1, Hset_one i⟩
    have hlen : 0 < (D.Olit.getD i []).length := by
      rcases Nat.eq_zero_or_pos (D.Olit.getD i []).length with h | h
      · rw [h, zero_mul] at h0'; omega
      · exact h
    exact Nat.le_of_mul_le_mul_left (le_trans h1 h0') hlen

/-- If `|Gp| ≤ D.order`, then `|H_i|` equals the product of the orbit lengths from level `i` on. -/
theorem Hset_eq (hle : Nat.card Gp ≤ D.order) (i : ℕ) (hi : i ≤ D.m) :
    (Hset D Gp i).card = D.prodA i (D.m - i) :=
  le_antisymm (prodA_up G hd hle i hi) (prodA_low G hd _ i (by omega))

/-- Surjectivity of the factorisation map onto `H_i` (every element is `τ_t h`), given `|Gp| ≤ D.order`. -/
theorem Hset_surj (hle : Nat.card Gp ≤ D.order) (i : ℕ) (hi : i < D.m) :
    ∀ x ∈ Hset D Gp i, ∃ p ∈ (Finset.range (D.TsOf i).length) ×ˢ Hset D Gp (i + 1),
      x = fmap D Gp i p := by
  classical
  obtain ⟨hO, -, -, -⟩ := decomp_parts G hd
  have hlen : (D.Olit.getD i []).length = (D.TsOf i).length := by rw [hO i hi]; simp
  obtain ⟨h1, h2⟩ := Hset_map G hd i hi
  have e1 := Hset_eq G hd hle i hi.le
  have e2 := Hset_eq G hd hle (i + 1) hi
  have hm : D.m - i = (D.m - (i + 1)) + 1 := by omega
  rw [hm] at e1
  have hcard : ((Finset.range (D.TsOf i).length) ×ˢ Hset D Gp (i + 1)).card =
      (Hset D Gp i).card := by
    rw [Finset.card_product, Finset.card_range, ← hlen, e1, e2]; rfl
  have := Finset.surj_on_of_inj_on_of_card_le (s := (Finset.range (D.TsOf i).length) ×ˢ Hset D Gp (i + 1))
    (t := Hset D Gp i) (fun p _ => fmap D Gp i p) (fun p hp => h1 (Finset.mem_coe.2 hp))
    (fun a b ha hb h => h2 (Finset.mem_coe.2 ha) (Finset.mem_coe.2 hb) h) (by rw [hcard])
  intro x hx
  obtain ⟨p, hp, hxp⟩ := this x hx
  exact ⟨p, hp, hxp⟩

end

/-- **`orb`, `base`, `card` from `|Gp| ≤ order`.** -/
theorem GpFacts.ofDecomp (G : GenFacts D Gp A B) (hd : D.decompOK = true)
    (hle : Nat.card Gp ≤ D.order) : GpFacts D Gp A B where
  toGenFacts := G
  orb := by
    intro i hi x hx hfix
    obtain ⟨hO, -, -, -⟩ := decomp_parts G hd
    have hmn := G.hmn
    obtain ⟨p, hp, hxp⟩ := Hset_surj G hd hle i hi x (by rw [mem_Hset]; exact ⟨hx, hfix⟩)
    simp only [Finset.mem_product, Finset.mem_range] at hp
    obtain ⟨he, hh⟩ := hp
    rw [mem_Hset] at hh
    have hmem : (D.TsOf i).getD p.1 0 ∈ D.TsOf i := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he]
      exact List.getElem_mem he
    obtain ⟨hτG, hτc⟩ := tauOf_spec (TsOf_mem G _ i hmem)
    have : app x i = D.E.dg ((D.TsOf i).getD p.1 0) i := by
      rw [hxp]
      show app (tauOf D Gp ((D.TsOf i).getD p.1 0) * p.2) i = _
      rw [app_mul, hh.2 i (by omega), ← D.E.dg_pr hτc (by omega)]
    rw [this, hO i hi]
    exact List.mem_map.2 ⟨_, hmem, rfl⟩
  base := by
    intro x hx hfix
    have hc := Hset_eq G hd hle D.m le_rfl
    have h1 : (Hset D Gp D.m).card ≤ 1 := by rw [hc]; simp [CertData.prodA]
    have hx' : x ∈ Hset D Gp D.m := by rw [mem_Hset]; exact ⟨hx, hfix⟩
    exact Finset.card_le_one.1 h1 x hx' 1 (Hset_one D.m)
  card := by
    obtain ⟨-, -, -, hprod⟩ := decomp_parts G hd
    have hc := Hset_eq G hd hle 0 (Nat.zero_le _)
    rw [Hset_zero_card, Nat.sub_zero, hprod] at hc
    exact hc

end CFSG.LeanEval.Ore.CertKit
