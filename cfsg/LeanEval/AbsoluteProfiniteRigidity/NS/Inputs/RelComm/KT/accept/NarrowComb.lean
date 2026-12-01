module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Assemble
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.FourFactors
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.Interface
import Mathlib.Tactic.Group

/-! # Combining narrow pieces (NS12 Lemmas 3.7, 3.8)

A *swapped pair* `T = S₁ ⊔ S₂` (two commuting quasisimple groups interchanged by `α`) is covered by
`8c` twisted commutators `[m, α]`, `m ∈ T` (`FourFactors` and the commutator width `c` of quasisimple
groups).  Pairwise commuting normal subgroups with this property are covered *simultaneously*
by the same number of rounds `∏ₖ ∏ᵢ [hₖᵢ, yᵢ]`. -/

@[expose] public section

namespace NikolovSegal.RelComm.AcceptSeries

universe u

open KeyThm

section Comb

variable {Q : Type u} [Group Q] {r : ℕ}

/-- `∏ₖ ∏ᵢ [hₖᵢ, yᵢ]` with `[h,y] = h⁻¹ y⁻¹ h y`. -/
def rnd {e : ℕ} (y : Fin r → Q) (h : Fin e → Fin r → Q) : Q :=
  prodFin fun k => prodFin fun i => (h k i)⁻¹ * (y i)⁻¹ * h k i * y i

/-- Every element of `T` is a product of `e` rounds with entries in `T`. -/
def TwR (T : Subgroup Q) (y : Fin r → Q) (e : ℕ) : Prop :=
  ∀ t ∈ T, ∃ h : Fin e → Fin r → Q, (∀ k i, h k i ∈ T) ∧ t = rnd y h

theorem prodFin_commute {L : ℕ} (a : Fin L → Q) (z : Q) (h : ∀ l, Commute (a l) z) :
    Commute (prodFin a) z :=
  Commute.list_prod_left _ _ (fun x hx => by
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hx
    exact h l)

theorem prodFin_commute_prodFin {L L' : ℕ} (a : Fin L → Q) (b : Fin L' → Q)
    (h : ∀ l l', Commute (a l) (b l')) : Commute (prodFin a) (prodFin b) :=
  Commute.list_prod_left _ _ (fun x hx => by
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hx
    exact Commute.list_prod_right _ _ (fun z hz => by
      obtain ⟨l', rfl⟩ := List.mem_ofFn.mp hz
      exact h l l'))

theorem prodFin_mem' {L : ℕ} (A : Subgroup Q) (a : Fin L → Q) (h : ∀ l, a l ∈ A) :
    prodFin a ∈ A :=
  A.list_prod_mem (fun x hx => by
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hx
    exact h l)

theorem prodFin_mul_prodFin {L : ℕ} (a v : Fin L → Q) (h : ∀ l l', Commute (a l) (v l')) :
    prodFin a * prodFin v = prodFin fun l => a l * v l := by
  induction L with
  | zero => simp [prodFin]
  | succ L ih =>
    rw [prodFin_succ', prodFin_succ', prodFin_succ',
      ← ih (fun l => a l.succ) (fun l => v l.succ) (fun l l' => h _ _)]
    have hc : Commute (prodFin fun l : Fin L => a l.succ) (v 0) :=
      prodFin_commute _ _ (fun l => h _ _)
    rw [mul_assoc, ← mul_assoc (prodFin fun l : Fin L => a l.succ) (v 0), hc.eq, mul_assoc,
      ← mul_assoc]

theorem rnd_merge {A B : Subgroup Q} (hAB : ∀ a ∈ A, ∀ b ∈ B, Commute a b) {e : ℕ}
    (y : Fin r → Q) (hA : ∀ a ∈ A, ∀ i, (y i)⁻¹ * a * y i ∈ A)
    (hB : ∀ b ∈ B, ∀ i, (y i)⁻¹ * b * y i ∈ B)
    (u v : Fin e → Fin r → Q) (hu : ∀ k i, u k i ∈ A) (hv : ∀ k i, v k i ∈ B) :
    rnd y u * rnd y v = rnd y (fun k i => u k i * v k i) := by
  have tu : ∀ k i, (u k i)⁻¹ * (y i)⁻¹ * u k i * y i ∈ A := fun k i => by
    have := A.mul_mem (A.inv_mem (hu k i)) (hA _ (hu k i) i)
    simpa [mul_assoc] using this
  have tv : ∀ k i, (v k i)⁻¹ * (y i)⁻¹ * v k i * y i ∈ B := fun k i => by
    have := B.mul_mem (B.inv_mem (hv k i)) (hB _ (hv k i) i)
    simpa [mul_assoc] using this
  have hsplit : ∀ k i, (u k i * v k i)⁻¹ * (y i)⁻¹ * (u k i * v k i) * y i =
      ((u k i)⁻¹ * (y i)⁻¹ * u k i * y i) * ((v k i)⁻¹ * (y i)⁻¹ * v k i * y i) := by
    intro k i
    have hc : Commute ((u k i)⁻¹ * (y i)⁻¹ * u k i * y i) (v k i) :=
      hAB _ (tu k i) _ (hv k i)
    calc (u k i * v k i)⁻¹ * (y i)⁻¹ * (u k i * v k i) * y i
        = (v k i)⁻¹ * ((u k i)⁻¹ * (y i)⁻¹ * u k i * y i) * v k i *
          ((v k i)⁻¹ * (y i)⁻¹ * v k i * y i) := by group
      _ = _ := by
        have : (v k i)⁻¹ * ((u k i)⁻¹ * (y i)⁻¹ * u k i * y i) * v k i =
            (u k i)⁻¹ * (y i)⁻¹ * u k i * y i := by
          rw [mul_assoc, hc.eq, ← mul_assoc, inv_mul_cancel, one_mul]
        rw [this]
  unfold rnd
  rw [prodFin_mul_prodFin]
  · congr 1
    funext k
    rw [prodFin_mul_prodFin]
    · congr 1; funext i; rw [hsplit]
    · intro i i'
      exact hAB _ (tu k i) _ (tv k i')
  · intro k k'
    exact prodFin_commute_prodFin _ _ (fun i i' => hAB _ (tu k i) _ (tv k' i'))


theorem rnd_one {e : ℕ} (y : Fin r → Q) : rnd y (fun (_ : Fin e) (_ : Fin r) => (1 : Q)) = 1 := by
  simp [rnd, prodFin_one']

/-- Combining pairwise commuting normal subgroups, each covered by `e` rounds. -/
theorem twR_iSup {J : Type*} [DecidableEq J] [Fintype J] (T : J → Subgroup Q) [∀ j, (T j).Normal]
    (y : Fin r → Q) (e : ℕ) (hc : ∀ j j', j ≠ j' → ∀ a ∈ T j, ∀ b ∈ T j', Commute a b)
    (hT : ∀ j, TwR (T j) y e) : TwR (⨆ j, T j) y e := by
  have key : ∀ s : Finset J, TwR (⨆ j ∈ s, T j) y e := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro t ht
      simp only [Finset.notMem_empty, iSup_false, iSup_bot, Subgroup.mem_bot] at ht
      subst ht
      exact ⟨fun _ _ => 1, fun _ _ => Subgroup.one_mem _, (rnd_one y).symm⟩
    | insert a s ha ih =>
      intro t ht
      rw [Finset.iSup_insert] at ht
      obtain ⟨t₀, ht₀, b, hb, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp ht
      obtain ⟨u, hu, rfl⟩ := hT a t₀ ht₀
      obtain ⟨v, hv, rfl⟩ := ih b hb
      have hBc : ∀ x ∈ T a, ∀ z ∈ (⨆ j ∈ s, T j), Commute x z := by
        intro x hx z hz
        have : (⨆ j ∈ s, T j) ≤ Subgroup.centralizer {x} := by
          refine iSup₂_le fun j hj => ?_
          intro w hw
          rw [Subgroup.mem_centralizer_iff]
          intro q hq
          rw [Set.mem_singleton_iff] at hq
          subst hq
          exact (hc a j (fun h => ha (h ▸ hj)) _ hx w hw).eq
        exact (Subgroup.mem_centralizer_singleton_iff.mp (this hz)).symm
      haveI : (⨆ j ∈ s, T j).Normal := Subgroup.biSup_normal _ _ (fun j _ => inferInstance)
      refine ⟨fun k i => u k i * v k i, fun k i => ?_, (rnd_merge hBc y ?_ ?_ u v hu ?_).symm ▸ rfl⟩
      · rw [Finset.iSup_insert]
        exact Subgroup.mul_mem _ (Subgroup.mem_sup_left (hu k i)) (Subgroup.mem_sup_right (hv k i))
      · intro a' ha' i; simpa [mul_assoc] using (inferInstance : (T a).Normal).conj_mem a' ha' (y i)⁻¹
      · intro b' hb' i; simpa [mul_assoc] using (inferInstance : (⨆ j ∈ s, T j).Normal).conj_mem b' hb' (y i)⁻¹
      · exact hv
  simpa using key Finset.univ

end Comb


section Swap

variable {Q : Type u} [Group Q] {r : ℕ}

/-- `T = S₁ ⊔ S₂` with `S₁, S₂` commuting quasisimple subgroups interchanged by conjugation
with `α`. -/
def IsSwapPair (T : Subgroup Q) (α : Q) : Prop :=
  ∃ S₁ S₂ : Subgroup Q, IsQuasisimple S₁ ∧ IsQuasisimple S₂ ∧
    (∀ s ∈ S₁, ∀ t ∈ S₂, s * t = t * s) ∧ T = S₁ ⊔ S₂ ∧
    (∀ s ∈ S₁, α⁻¹ * s * α ∈ S₂) ∧ (∀ t ∈ S₂, α⁻¹ * t * α ∈ S₁)

theorem prodFin_blocks' {K' L : ℕ} (f : Fin (K' * L) → Q) :
    prodFin f = prodFin fun k : Fin K' => prodFin fun j : Fin L => f (finProdFinEquiv (k, j)) := by
  have h := List.ofFn_mul f
  unfold prodFin
  rw [h, List.prod_flatten, List.map_ofFn]
  congr 1
  apply List.ofFn_inj.mpr
  funext k
  simp only [Function.comp]
  congr 2
  funext j
  congr 1
  ext
  simp [finProdFinEquiv, add_comm, mul_comm]

theorem mem_sup_of_commute {S₁ S₂ : Subgroup Q} (hcomm : ∀ s ∈ S₁, ∀ t ∈ S₂, s * t = t * s)
    {t : Q} (ht : t ∈ S₁ ⊔ S₂) : ∃ s₁ ∈ S₁, ∃ s₂ ∈ S₂, s₁ * s₂ = t := by
  let K : Subgroup Q :=
    { carrier := {x | ∃ s₁ ∈ S₁, ∃ s₂ ∈ S₂, s₁ * s₂ = x}
      one_mem' := ⟨1, S₁.one_mem, 1, S₂.one_mem, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, d, hd, rfl⟩
        refine ⟨a * c, S₁.mul_mem ha hc, b * d, S₂.mul_mem hb hd, ?_⟩
        have := hcomm c hc b hb
        calc a * c * (b * d) = a * (c * b) * d := by group
          _ = a * (b * c) * d := by rw [this]
          _ = _ := by group
      inv_mem' := by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        refine ⟨a⁻¹, S₁.inv_mem ha, b⁻¹, S₂.inv_mem hb, ?_⟩
        have := hcomm a ha b hb
        calc a⁻¹ * b⁻¹ = (b * a)⁻¹ := by group
          _ = (a * b)⁻¹ := by rw [this] }
  have : S₁ ⊔ S₂ ≤ K := sup_le (fun a ha => ⟨a, ha, 1, S₂.one_mem, by simp⟩)
    (fun b hb => ⟨1, S₁.one_mem, b, hb, by simp⟩)
  exact this ht

/-- One quasisimple half: elements of `S₁` are products of `4c` twist elements. -/
theorem half_twist [Finite Q] {c : ℕ}
    (hc : ∀ (G : Type u) [Group G] [Finite G], IsQuasisimple G →
      ∀ g : G, ∃ a b : Fin c → G, g = prodFin fun k => a k * b k * (a k)⁻¹ * (b k)⁻¹)
    {S₁ S₂ : Subgroup Q} (h1 : IsQuasisimple S₁)
    (hcomm : ∀ s ∈ S₁, ∀ t ∈ S₂, s * t = t * s) {α : Q}
    (hα : ∀ s ∈ S₁, α⁻¹ * s * α ∈ S₂) (hα' : ∀ t ∈ S₂, α⁻¹ * t * α ∈ S₁) {s : Q} (hs : s ∈ S₁) :
    ∃ m : Fin (c * 4) → Q, (∀ l, m l ∈ S₁ ⊔ S₂) ∧
      s = prodFin fun l => (m l)⁻¹ * α⁻¹ * m l * α := by
  obtain ⟨a, b, hab⟩ := hc S₁ h1 ⟨s, hs⟩
  have hs' : s = prodFin fun k => ((a k : Q))⁻¹⁻¹ * ((b k : Q))⁻¹⁻¹ * ((a k : Q))⁻¹ * ((b k : Q))⁻¹ := by
    have := congrArg (fun x : S₁ => (x : Q)) hab
    simp only at this
    rw [this]
    have hm : (S₁.subtype (prodFin fun k => a k * b k * (a k)⁻¹ * (b k)⁻¹) : Q) =
        prodFin fun k => (S₁.subtype (a k * b k * (a k)⁻¹ * (b k)⁻¹) : Q) := by
      simp [prodFin, map_list_prod, List.map_ofFn, Function.comp_def]
    simpa using hm
  have hk : ∀ k, ∃ p : Fin 4 → Q, (∀ i, p i ∈ twistSet (S₁ ⊔ S₂) α) ∧
      ((a k : Q))⁻¹⁻¹ * ((b k : Q))⁻¹⁻¹ * ((a k : Q))⁻¹ * ((b k : Q))⁻¹ = prodFin p := fun k =>
    comm_mem_twistSet_four S₁ S₂ hcomm α hα hα' _ _ (S₁.inv_mem (a k).2) (S₁.inv_mem (b k).2)
  choose p hp hpe using hk
  have hq : ∀ k i, ∃ m ∈ S₁ ⊔ S₂, p k i = m⁻¹ * α⁻¹ * m * α := fun k i => by
    obtain ⟨m, hm, e⟩ := hp k i
    exact ⟨m, hm, e⟩
  choose M hM hMe using hq
  refine ⟨fun l => M (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2, fun l => hM _ _, ?_⟩
  rw [prodFin_blocks']
  rw [hs']
  congr 1
  funext k
  rw [hpe k]
  congr 1
  funext j
  simp [hMe]

theorem twR_swapPair [Finite Q] {c : ℕ}
    (hc : ∀ (G : Type u) [Group G] [Finite G], IsQuasisimple G →
      ∀ g : G, ∃ a b : Fin c → G, g = prodFin fun k => a k * b k * (a k)⁻¹ * (b k)⁻¹)
    {T : Subgroup Q} {α : Q} (hT : IsSwapPair T α) (y : Fin r → Q) (i : Fin r) (hy : y i = α) :
    TwR T y (c * 4 + c * 4) := by
  classical
  obtain ⟨S₁, S₂, h1, h2, hcomm, rfl, hα, hα'⟩ := hT
  intro t ht
  have hex : ∀ s₁ ∈ S₁, ∀ s₂ ∈ S₂, ∃ m : Fin (c * 4 + c * 4) → Q, (∀ l, m l ∈ S₁ ⊔ S₂) ∧
      s₁ * s₂ = prodFin fun l => (m l)⁻¹ * α⁻¹ * m l * α := by
    intro s₁ hs₁ s₂ hs₂
    obtain ⟨m₁, hm₁, e₁⟩ := half_twist hc h1 hcomm hα hα' hs₁
    obtain ⟨m₂, hm₂, e₂⟩ := half_twist hc h2 (fun s hs t ht => (hcomm t ht s hs).symm) hα' hα hs₂
    refine ⟨Fin.append m₁ m₂, fun l => ?_, ?_⟩
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) l
      · rw [Fin.append_left]; exact hm₁ j
      · rw [Fin.append_right]; rw [sup_comm]; exact hm₂ j
    · rw [e₁, e₂]
      refine Eq.trans ?_ (prodFin_add' _).symm
      simp only [Fin.append_left, Fin.append_right]
  obtain ⟨s₁, hs₁, s₂, hs₂, rfl⟩ : ∃ s₁ ∈ S₁, ∃ s₂ ∈ S₂, s₁ * s₂ = t := by
    exact mem_sup_of_commute hcomm ht
  obtain ⟨m, hm, e⟩ := hex s₁ hs₁ s₂ hs₂
  refine ⟨fun k i' => if i' = i then m k else 1, fun k i' => ?_, ?_⟩
  · by_cases h : i' = i
    · simp only [h, if_true]; exact hm k
    · simp only [h, if_false]; exact Subgroup.one_mem _
  · rw [e]
    unfold rnd
    congr 1
    funext k
    rw [prodFin_eq_of_eq_one _ i]
    · simp [hy]
    · intro i' hi'; simp [hi']

end Swap

end NikolovSegal.RelComm.AcceptSeries
