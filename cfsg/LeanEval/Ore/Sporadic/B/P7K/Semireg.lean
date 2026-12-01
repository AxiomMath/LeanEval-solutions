module

public import LeanEval.Ore.Sporadic.B.P7K.Check
public import LeanEval.Ore.Sporadic.B.P7K.SemiregW0
public import LeanEval.Ore.Sporadic.B.P7K.SemiregW1
public import LeanEval.Ore.Sporadic.B.P7K.SemiregW2
public import LeanEval.Ore.Sporadic.B.P7K.SemiregW3
public import LeanEval.Ore.Sporadic.B.P7K.SemiregW4
public import LeanEval.Ore.Sporadic.B.P7K.SemiregW5
public import LeanEval.Ore.Sporadic.B.P7K.SemiregW6
public import LeanEval.Ore.Sporadic.B.P7K.SemiregW7
public import LeanEval.Ore.Sporadic.B.P7K.SemiregW8
public import LeanEval.Ore.Sporadic.B.P7K.SemiregW9
public import LeanEval.Ore.Sporadic.B.P7K.SemiregW10
public import LeanEval.Ore.Sporadic.B.P7K.SemiregW11
public import LeanEval.Ore.Sporadic.B.P7K.SemiregW12
public import LeanEval.Ore.Sporadic.B.P7K.SemiregW13
public import LeanEval.Ore.Sporadic.B.P7K.SemiregW14
public import LeanEval.Ore.Sporadic.B.P7K.SemiregW15

/-!
# P7K: `⟨s⟩` is semiregular, so `|⟨s⟩| = 80640`

The permutations `t_l` (`TtN l`) commute with the letters `LtN i` and satisfy `t_l 0 = LtN l 0`.  The
monoid they generate is therefore transitive on the `80640` points, and an element of `⟨s⟩` fixing `0`
commutes with all of it, hence fixes every point.
-/

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CFSG.LeanEval.Ore.P7K

open CFSG.LeanEval.Ore.CertKitBig Equiv

theorem allCom : (List.range 80640).all chkCom = true := by
  refine all_of_cover (List.range 80640) chkCom [(0, 5040), (5040, 5040), (10080, 5040), (15120, 5040), (20160, 5040), (25200, 5040), (30240, 5040), (35280, 5040), (40320, 5040), (45360, 5040), (50400, 5040), (55440, 5040), (60480, 5040), (65520, 5040), (70560, 5040), (75600, 5040)] (by decide +kernel) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact semiregW0
  · exact semiregW1
  · exact semiregW2
  · exact semiregW3
  · exact semiregW4
  · exact semiregW5
  · exact semiregW6
  · exact semiregW7
  · exact semiregW8
  · exact semiregW9
  · exact semiregW10
  · exact semiregW11
  · exact semiregW12
  · exact semiregW13
  · exact semiregW14
  · exact semiregW15

theorem com_all : ∀ k < 80640, chkCom k = true := fun k hk =>
  List.all_eq_true.1 allCom k (List.mem_range.2 hk)

theorem base_ok : chkBase = true := by decide +kernel

variable {s : Fin 5 → P 80640}

/-- `⟨s⟩` is transitive on the `80640` points. -/
theorem gps_transitive (hc : Chk) (hs : ∀ i : Fin 5, ∀ x < 80640, app (s i) x = LtN i x) :
    ∀ p < 80640, ∃ y ∈ GpS s, app y 0 = p := by
  have hL := letters_of hc hs
  have F : TreeFacts (GpS s) 1 D :=
    ⟨hL, fun i hi k hk hk0 => by
      have h := hc.shape k hk
      unfold chkShape at h
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with h | h
      · omega
      · exact h⟩
  have he : ∀ k < 80640, D.tau (GpS s) 0 k ∈ GpS s ∧ ∀ p < 80640,
      tv k p = app (D.tau (GpS s) 0 k) p := fun k hk => by
    have := D.tauF_mem F (i := 0) (by norm_num) k k hk le_rfl
    exact ⟨this.1, this.2.1⟩
  have hlt : ∀ k < 80640, tv k 0 < 80640 := fun k hk => by
    rw [(he k hk).2 0 (by norm_num)]; exact app_lt _ (by norm_num)
  have hpos : ∀ k < 80640, tg 17 POSt (tv k 0) = k := fun k hk => by
    have h := hc.pos k hk
    unfold chkPos at h
    exact beq_iff_eq.1 h
  let f : Fin 80640 → Fin 80640 := fun k => ⟨tv k.1 0, hlt k.1 k.2⟩
  have finj : Function.Injective f := fun a b hab => by
    apply Fin.ext
    have h1 : tv a.1 0 = tv b.1 0 := congrArg Fin.val hab
    rw [← hpos a.1 a.2, ← hpos b.1 b.2, h1]
  intro p hp
  obtain ⟨k, hk⟩ := (Finite.injective_iff_surjective.1 finj) ⟨p, hp⟩
  refine ⟨D.tau (GpS s) 0 k.1, (he k.1 k.2).1, ?_⟩
  rw [← (he k.1 k.2).2 0 (by norm_num)]
  exact congrArg Fin.val hk

theorem maps_inv_of_maps {α : Type*} [Finite α] (y : Perm α) (R : Set α)
    (h : Set.MapsTo y R R) : Set.MapsTo (y⁻¹ : Perm α) R R := by
  have hn : 0 < orderOf y := orderOf_pos y
  have e : (y⁻¹ : Perm α) = y ^ (orderOf y - 1) := by
    rw [inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel hn, pow_orderOf_eq_one]
  rw [e, ← Equiv.Perm.iterate_eq_pow]
  exact h.iterate _

/-- the `t_l` as self-maps of `Fin 80640` -/
def tF (hT : ∀ l < 5, ∀ k < 80640, TtN l k < 80640) (l : Fin 5) (k : Fin 80640) : Fin 80640 :=
  ⟨TtN l k.1, hT l l.2 k.1 k.2⟩

theorem semiregular (hc : Chk) (hs : ∀ i : Fin 5, ∀ x < 80640, app (s i) x = LtN i x) :
    ∀ g ∈ GpS s, app g 0 = 0 → g = 1 := by
  have hcom : ∀ k < 80640, ∀ l < 5, TtN l k < 80640 ∧ ∀ i < 5, LtN i (TtN l k) = TtN l (LtN i k) := by
    intro k hk l hl
    have h := com_all k hk
    unfold chkCom at h
    simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h
    exact h l hl
  have hT : ∀ l < 5, ∀ k < 80640, TtN l k < 80640 := fun l hl k hk => (hcom k hk l hl).1
  have hbase : ∀ l < 5, TtN l 0 = LtN l 0 := by
    intro l hl
    have h := base_ok
    unfold chkBase at h
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
    exact h l hl
  have hL : ∀ i < 5, ∀ k < 80640, LtN i k < 80640 := by
    intro i hi k hk
    have h := hc.let_ k hk
    unfold chkLet at h
    simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h
    exact (h i hi).1.1.1
  -- the self-maps `t_l` and the monoid they generate
  let t : Fin 5 → Function.End (Fin 80640) := fun l => tF hT l
  let M : Submonoid (Function.End (Fin 80640)) := Submonoid.closure (Set.range t)
  -- `s i` commutes with `t l`, as functions on `Fin 80640`
  have hsc : ∀ (i l : Fin 5) (k : Fin 80640), s i (t l k) = t l (s i k) := by
    intro i l k
    apply Fin.ext
    have h1 : (s i (t l k)).1 = LtN i (TtN l k.1) := by
      have := hs i (TtN l k.1) (hT l l.2 k.1 k.2)
      change (s i ⟨TtN l k.1, hT l l.2 k.1 k.2⟩).1 = _
      simpa [app, hT l l.2 k.1 k.2] using this
    have h2 : (s i k).1 = LtN i k.1 := by
      have := hs i k.1 k.2
      simpa [app, k.2] using this
    show (s i (t l k)).1 = TtN l (s i k).1
    rw [h1, h2]
    exact (hcom k.1 k.2 l l.2).2 i i.2
  -- every `g ∈ ⟨s⟩` commutes with every `t l`
  have hgc : ∀ g ∈ GpS s, ∀ (l : Fin 5) (k : Fin 80640), g (t l k) = t l (g k) := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem z hz => obtain ⟨i, rfl⟩ := hz; exact fun l k => hsc i l k
    | one => intro l k; rfl
    | mul a b _ _ ha hb => intro l k; show a (b (t l k)) = t l (a (b k)); rw [hb, ha]
    | inv a _ ha =>
      intro l k
      have h3 : a (a⁻¹ k) = k := by simp
      apply a.injective
      show a (a⁻¹ (t l k)) = a (t l (a⁻¹ k))
      rw [ha l (a⁻¹ k), h3]
      simp
  have hgM : ∀ g ∈ GpS s, ∀ τ ∈ M, ∀ k, g (τ k) = τ (g k) := by
    intro g hg τ hτ
    induction hτ using Submonoid.closure_induction with
    | mem z hz => obtain ⟨l, rfl⟩ := hz; exact fun k => hgc g hg l k
    | one => intro k; rfl
    | mul a b _ _ ha hb => intro k; show g (a (b k)) = a (b (g k)); rw [← hb, ha]
  -- the orbit `R` of `0` under `M`
  let R : Set (Fin 80640) := {k | ∃ τ ∈ M, τ ⟨0, by norm_num⟩ = k}
  have hs0 : ∀ i : Fin 5, s i ⟨0, by norm_num⟩ = t i ⟨0, by norm_num⟩ := by
    intro i
    apply Fin.ext
    have h2 : (s i ⟨0, by norm_num⟩).1 = LtN i 0 := by
      have := hs i 0 (by norm_num)
      simpa [app] using this
    show _ = TtN i 0
    rw [h2, hbase i i.2]
  have hRs : ∀ i : Fin 5, Set.MapsTo (s i) R R := by
    rintro i _ ⟨τ, hτ, rfl⟩
    refine ⟨τ * t i, M.mul_mem hτ (Submonoid.subset_closure ⟨i, rfl⟩), ?_⟩
    show τ (t i _) = _
    rw [← hs0 i, ← hgM (s i) (Subgroup.subset_closure ⟨i, rfl⟩) τ hτ]
  have hRg : ∀ y ∈ GpS s, Set.MapsTo y R R := by
    intro y hy
    induction hy using Subgroup.closure_induction with
    | mem z hz => obtain ⟨i, rfl⟩ := hz; exact hRs i
    | one => exact Set.mapsTo_id R
    | mul a b _ _ ha hb => exact ha.comp hb
    | inv a _ ha => exact maps_inv_of_maps a R ha
  have hRall : ∀ k : Fin 80640, k ∈ R := by
    intro k
    obtain ⟨y, hy, hyk⟩ := gps_transitive hc hs k.1 k.2
    have h0 : (⟨0, by norm_num⟩ : Fin 80640) ∈ R := ⟨1, M.one_mem, rfl⟩
    have := hRg y hy h0
    have e : y ⟨0, by norm_num⟩ = k := by
      apply Fin.ext
      simpa [app] using hyk
    rwa [e] at this
  intro g hg h0
  apply Equiv.ext
  intro k
  obtain ⟨τ, hτ, rfl⟩ := hRall k
  have hg0 : g ⟨0, by norm_num⟩ = ⟨0, by norm_num⟩ := by
    apply Fin.ext
    simpa [app] using h0
  rw [hgM g hg τ hτ, hg0]
  rfl

/-- `|⟨s⟩| ≤ 80640`. -/
theorem card_gps_le (hc : Chk) (hs : ∀ i : Fin 5, ∀ x < 80640, app (s i) x = LtN i x) :
    Nat.card (GpS s) ≤ 80640 := by
  have hinj : Function.Injective (fun g : GpS s => (g.1 ⟨0, by norm_num⟩ : Fin 80640)) := by
    intro a b hab
    have h : (b.1⁻¹ * a.1) ⟨0, by norm_num⟩ = ⟨0, by norm_num⟩ := by
      show b.1⁻¹ (a.1 ⟨0, by norm_num⟩) = _
      have : a.1 ⟨0, by norm_num⟩ = b.1 ⟨0, by norm_num⟩ := hab
      rw [this]; simp
    have h1 := semiregular hc hs (b.1⁻¹ * a.1) ((GpS s).mul_mem ((GpS s).inv_mem b.2) a.2)
      (by simpa [app] using congrArg Fin.val h)
    exact Subtype.ext (inv_mul_eq_one.1 h1).symm
  simpa using Nat.card_le_card_of_injective _ hinj

/-- `|⟨s⟩| ≥ 80640`. -/
theorem card_gps_ge (hc : Chk) (hs : ∀ i : Fin 5, ∀ x < 80640, app (s i) x = LtN i x) :
    80640 ≤ Nat.card (GpS s) := by
  have hsurj : Function.Surjective (fun g : GpS s => (g.1 ⟨0, by norm_num⟩ : Fin 80640)) := by
    intro p
    obtain ⟨y, hy, hyp⟩ := gps_transitive hc hs p.1 p.2
    exact ⟨⟨y, hy⟩, Fin.ext (by simpa [app] using hyp)⟩
  have := Nat.card_le_card_of_surjective _ hsurj
  simpa using this

end CFSG.LeanEval.Ore.P7K
