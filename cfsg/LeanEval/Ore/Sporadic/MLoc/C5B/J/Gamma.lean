module

public import LeanEval.Ore.Sporadic.MLoc.C5B.Final
public import LeanEval.Ore.Sporadic.MLoc.C5B.Act
public import LeanEval.Ore.Sporadic.MLoc.C5B.Cent

/-!
# C5B-J: the group `C(z) ⊓ C(w) = ⟨a, b, z⟩` acts on `Q/Z` with kernel `⟨z⟩`

Generic over `D : HeisData G` (so `z` is central in `G`).  `Cs := C_G(w)`.  From `lb_abz` and `|Cs| ≤ 6048000`
we get `Cs = ⟨a,b⟩ ⊔ ⟨z⟩`; from `card_lower` with `N := K` (the elements of `Cs` acting trivially on `Q/Z`) we get
`K = ⟨z⟩`.  Hence two elements of `Cs` with the same action matrix differ by a power of `z`.
-/

public section

namespace CFSG.LeanEval.Ore.M.C5B

open HeisData

/-- the setup: `a, b` act on `Q/Z` by `MA, MB` (with inverses), the chain certificate has product `1209600`,
`w` commutes with `a, b` -/
structure JSetup {G : Type*} [Group G] (D : HeisData G) where
  a : G
  b : G
  w : G
  MA : List (List ℕ)
  MAi : List (List ℕ)
  MB : List (List ℕ)
  MBi : List (List ℕ)
  lvls : List Level
  hω : ∀ v w : List ℕ, Norm v → Norm w →
    (∀ i : Fin 6, D.phi (vec v) i % 5 = D.phi (vec w) i % 5) → v = w
  ha : Act D a MA
  hb : Act D b MB
  hai : mmul MAi MA = idM
  hbi : mmul MBi MB = idM
  hc : chainCheck [mv MA, mv MB] lvls = true
  hprod : (lvls.map (fun lv => lv.T.length)).prod = 1209600
  haw : a * w = w * a
  hbw : b * w = w * b

namespace JSetup

variable {G : Type*} [Group G] {D : HeisData G} (S : JSetup D)

/-- `C_G(w)` -/
@[expose] def Cs : Subgroup G := Subgroup.centralizer ({S.w} : Set G)

/-- elements of `Cs` acting trivially on the points of `Q/Z` -/
@[expose] def K : Subgroup G where
  carrier := {g | g ∈ S.Cs ∧ ∀ v, g • pt D v = pt D v}
  mul_mem' := by
    rintro g h ⟨hg, hgv⟩ ⟨hh, hhv⟩
    refine ⟨mul_mem hg hh, fun v => ?_⟩
    rw [mul_smul, hhv, hgv]
  one_mem' := ⟨one_mem _, fun v => one_smul _ _⟩
  inv_mem' := by
    rintro g ⟨hg, hgv⟩
    refine ⟨inv_mem hg, fun v => ?_⟩
    conv_lhs => rw [← hgv v]
    rw [inv_smul_smul]

theorem mem_K {g : G} : g ∈ S.K ↔ g ∈ S.Cs ∧ ∀ v, g • pt D v = pt D v := Iff.rfl

theorem a_mem_Cs : S.a ∈ S.Cs := Subgroup.mem_centralizer_singleton_iff.2 S.haw
theorem b_mem_Cs : S.b ∈ S.Cs := Subgroup.mem_centralizer_singleton_iff.2 S.hbw
theorem z_mem_Cs : D.z ∈ S.Cs := Subgroup.mem_centralizer_singleton_iff.2 (D.hzc S.w).symm

theorem le_Cs : Subgroup.closure ({S.a, S.b} : Set G) ⊔ Subgroup.zpowers D.z ≤ S.Cs := by
  refine sup_le ?_ ?_
  · rw [Subgroup.closure_le]
    rintro x (rfl | rfl)
    exacts [S.a_mem_Cs, S.b_mem_Cs]
  · rw [Subgroup.zpowers_le]; exact S.z_mem_Cs

theorem lb_Cs [Finite G] : 6048000 ≤ Nat.card ↥(Subgroup.closure ({S.a, S.b} : Set G) ⊔ Subgroup.zpowers D.z) := by
  obtain ⟨ca, ha'⟩ := conj_of_Act D S.ha
  obtain ⟨cb, hb'⟩ := conj_of_Act D S.hb
  have := lb_abz D S.hω S.a S.b S.MA S.MB ca cb ha' hb' S.lvls S.hc
  rw [S.hprod] at this
  omega

theorem Cs_eq [Finite G] (hCs : Nat.card S.Cs ≤ 6048000) :
    S.Cs = Subgroup.closure ({S.a, S.b} : Set G) ⊔ Subgroup.zpowers D.z := by
  symm
  refine Subgroup.eq_of_le_of_card_ge S.le_Cs ?_
  have := S.lb_Cs
  omega

theorem card_Cs [Finite G] (hCs : Nat.card S.Cs ≤ 6048000) : Nat.card S.Cs = 6048000 :=
  le_antisymm hCs (by rw [S.Cs_eq hCs]; exact S.lb_Cs)

theorem zpowers_le_K : Subgroup.zpowers D.z ≤ S.K := by
  rw [Subgroup.zpowers_le]
  refine ⟨S.z_mem_Cs, fun v => ?_⟩
  exact zsub_triv D D.z (Subgroup.mem_zpowers _) v

/-- **`K = ⟨z⟩`** -/
theorem K_eq [Finite G] (hCs : Nat.card S.Cs ≤ 6048000) : S.K = Subgroup.zpowers D.z := by
  obtain ⟨ca, ha'⟩ := conj_of_Act D S.ha
  obtain ⟨cb, hb'⟩ := conj_of_Act D S.hb
  have h1 := card_lower D S.hω S.a S.b S.MA S.MB ca cb ha' hb' S.K (fun n hn v => hn.2 v) S.lvls S.hc
  rw [S.hprod] at h1
  have h2 : Nat.card ↥(Subgroup.closure ({S.a, S.b} : Set G) ⊔ S.K) ≤ 6048000 := by
    refine le_trans (Subgroup.card_le_of_le ?_) hCs
    refine sup_le ?_ (fun g hg => hg.1)
    exact le_trans le_sup_left S.le_Cs
  have h3 : Nat.card S.K ≤ 5 := by omega
  have h5 : Nat.card (Subgroup.zpowers D.z) = 5 := by rw [Nat.card_zpowers, D.orderOf_z]
  symm
  exact Subgroup.eq_of_le_of_card_ge S.zpowers_le_K (by omega)

/-! ### words -/

theorem wordElt_append (W1 W2 : List ℕ) :
    wordElt S.a S.b (W1 ++ W2) = wordElt S.a S.b W1 * wordElt S.a S.b W2 := by
  unfold wordElt
  have : ∀ (W : List ℕ) (acc : G), W.foldl (fun acc s => acc * letter S.a S.b s) acc =
      acc * W.foldl (fun acc s => acc * letter S.a S.b s) 1 := by
    intro W
    induction W with
    | nil => intro acc; simp
    | cons s t ih => intro acc; simp only [List.foldl_cons, one_mul]; rw [ih, ih (letter S.a S.b s)]; group
  rw [List.foldl_append, this W2]

/-- letter inverse -/
@[expose] def flipL (s : ℕ) : ℕ := if s = 0 then 1 else if s = 1 then 0 else if s = 2 then 3 else 2

theorem letter_flip (s : ℕ) : letter S.a S.b (flipL s) = (letter S.a S.b s)⁻¹ := by
  unfold flipL letter
  split_ifs with h0 h1 h2 <;> subst_vars <;> simp_all

theorem wordElt_inv (W : List ℕ) :
    wordElt S.a S.b (W.reverse.map flipL) = (wordElt S.a S.b W)⁻¹ := by
  induction W with
  | nil => simp [wordElt]
  | cons s t ih =>
    have e : (s :: t) = [s] ++ t := rfl
    rw [e, wordElt_append, List.reverse_append, List.map_append, wordElt_append, ih, mul_inv_rev]
    simp [wordElt, letter_flip]

theorem mem_closure_ab {n : G} (hn : n ∈ Subgroup.closure ({S.a, S.b} : Set G)) :
    ∃ W : List ℕ, wordElt S.a S.b W = n := by
  induction hn using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact ⟨[0], by simp [wordElt, letter]⟩
    · exact ⟨[2], by simp [wordElt, letter]⟩
  | one => exact ⟨[], rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨W1, rfl⟩ := hx; obtain ⟨W2, rfl⟩ := hy
    exact ⟨W1 ++ W2, S.wordElt_append W1 W2⟩
  | inv x _ hx =>
    obtain ⟨W, rfl⟩ := hx
    exact ⟨W.reverse.map flipL, S.wordElt_inv W⟩

theorem _root_.CFSG.LeanEval.Ore.M.C5B.Act_zpow {G : Type*} [Group G] {D : HeisData G} (g : G) (M : List (List ℕ)) (k : ℕ) (h : Act D g M) : Act D (g * D.z ^ k) M := by
  intro i
  rw [map_mul, map_pow, piQ_z D, one_pow, mul_one]
  exact h i

/-- every element of `Cs` has an action matrix, namely that of a word -/
theorem exists_word [Finite G] (hCs : Nat.card S.Cs ≤ 6048000) {g : G} (hg : g ∈ S.Cs) :
    ∃ W : List ℕ, Act D g (wordMat S.MA S.MAi S.MB S.MBi W) := by
  rw [S.Cs_eq hCs] at hg
  have key : ∃ n ∈ Subgroup.closure ({S.a, S.b} : Set G), ∃ k : ℤ, g = n * D.z ^ k := by
    rw [Subgroup.sup_eq_closure] at hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · exact ⟨x, hx, 0, by simp⟩
      · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
        exact ⟨1, one_mem _, k, by simp⟩
    | one => exact ⟨1, one_mem _, 0, by simp⟩
    | mul x y _ _ hx hy =>
      obtain ⟨n, hn, k, rfl⟩ := hx
      obtain ⟨n', hn', k', rfl⟩ := hy
      refine ⟨n * n', mul_mem hn hn', k + k', ?_⟩
      have hc : D.z ^ k * n' = n' * D.z ^ k := (Commute.zpow_left (D.hzc n').symm k).eq
      rw [zpow_add, mul_assoc, ← mul_assoc (D.z ^ k), hc]; group
    | inv x _ hx =>
      obtain ⟨n, hn, k, rfl⟩ := hx
      refine ⟨n⁻¹, inv_mem hn, -k, ?_⟩
      have hc : Commute (D.z ^ k) n⁻¹ := Commute.zpow_left (D.hzc n⁻¹).symm k
      rw [mul_inv_rev, zpow_neg]
      exact hc.inv_left.eq
  obtain ⟨n, hn, k, rfl⟩ := key
  obtain ⟨W, rfl⟩ := S.mem_closure_ab hn
  obtain ⟨m, hm⟩ := D.zpow_exists_nat k
  refine ⟨W, ?_⟩
  rw [hm]
  exact Act_zpow _ _ _ (Act_word D S.a S.b S.MA S.MAi S.MB S.MBi S.ha S.hb S.hai S.hbi W)

/-- two elements of `Cs` with the same action matrix differ by a power of `z` -/
theorem eq_zpow_of_Act [Finite G] (hCs : Nat.card S.Cs ≤ 6048000) {g h : G} (hg : g ∈ S.Cs) (hh : h ∈ S.Cs)
    {M : List (List ℕ)} (hgM : Act D g M) (hhM : Act D h M) : ∃ k : ℕ, h = g * D.z ^ k := by
  have hK : g⁻¹ * h ∈ S.K := by
    refine ⟨mul_mem (inv_mem hg) hh, fun v => ?_⟩
    rw [mul_smul, (rep_of_Act D hhM) v, ← (rep_of_Act D hgM) v, inv_smul_smul]
  rw [S.K_eq hCs] at hK
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hK
  obtain ⟨m, hm⟩ := D.zpow_exists_nat k
  refine ⟨m, ?_⟩
  rw [← hm, hk]; group

end JSetup

end CFSG.LeanEval.Ore.M.C5B
