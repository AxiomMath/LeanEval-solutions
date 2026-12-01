module

public import LeanEval.Ore.Sporadic.HS.Chain
public import LeanEval.Ore.Sporadic.HS.DataLab
public import LeanEval.Ore.Sporadic.Class.Dfs

/-!
# HS: the pruned search and its soundness

`pruneC prs s` is the necessary condition on a node `s` (a reversed list of transversal items).
-/

public section

namespace CFSG.LeanEval.Ore.HS

open CFSG.Sporadic.SmallF2 CFSG.Sporadic.SmallF2.Native Matrix CFSG.LeanEval.Ore.Class

attribute [local irreducible] ELS0 ELS1 ELS2 LAB1C LAB2C PTSC alphaC alphaiC betaC betaiC

@[expose] def labv (C x : ℕ) : ℕ := C / 32 ^ x % 32

/-- Label of a point w.r.t. the orbits of the `lam`-th chain subgroup. -/
@[expose] def labF (lam x : ℕ) : ℕ :=
  if lam = 1 then labv LAB1C x else if lam = 2 then labv LAB2C x else x

@[expose] def apPath : List TE → ℕ → ℕ
  | [], x => x
  | e :: s, x => apPath s (ev e.F x)

@[expose] def apInv : List TE → ℕ → ℕ
  | [], x => x
  | e :: s, x => ev e.I (apInv s x)

@[expose] def pruneC (prs : List (ℕ × ℕ)) (s : List TE) : Bool :=
  prs.all fun p => (List.range s.length).all fun i =>
    labF s.length (apInv s (ev p.2 (apPath s i))) == labF s.length (ev p.1 i)

theorem apPath_spec : ∀ (s : List TE), (∀ x ∈ s, ValidTE x) → ∀ x < 1100,
    apPath s x < 1100 ∧ PV (apPath s x) = pathElt eltTE s • PV x := by
  intro s
  induction s with
  | nil => intro _ x hx; exact ⟨hx, by simp [apPath, pathElt]⟩
  | cons e s ih =>
    intro hs x hx
    obtain ⟨h1, -⟩ := eltTE_spec (hs e (List.mem_cons_self ..))
    obtain ⟨h2, h3⟩ := h1 x hx
    obtain ⟨h4, h5⟩ := ih (fun y hy => hs y (List.mem_cons_of_mem _ hy)) _ h2
    refine ⟨h4, ?_⟩
    simp only [apPath, pathElt]
    rw [h5, ← h3, mul_smul]

theorem apInv_spec : ∀ (s : List TE), (∀ x ∈ s, ValidTE x) → ∀ x < 1100,
    apInv s x < 1100 ∧ PV (apInv s x) = (pathElt eltTE s)⁻¹ • PV x := by
  intro s
  induction s with
  | nil => intro _ x hx; exact ⟨hx, by simp [apInv, pathElt]⟩
  | cons e s ih =>
    intro hs x hx
    obtain ⟨-, h1⟩ := eltTE_spec (hs e (List.mem_cons_self ..))
    obtain ⟨h4, h5⟩ := ih (fun y hy => hs y (List.mem_cons_of_mem _ hy)) _ hx
    obtain ⟨h2, h3⟩ := h1 _ h4
    refine ⟨h2, ?_⟩
    simp only [apInv, pathElt]
    rw [← h3, h5, _root_.mul_inv_rev, ← mul_smul]

theorem lab_inv (hC : ChainChecks) (lam : ℕ) (hlam : lam ≤ 3)
    (hinv : ∀ j, lam ≤ j → j < 3 → ∀ e ∈ ELS j, ∀ x < 1100, labF lam (ev e.F x) = labF lam x) :
    ∀ h ∈ chainL (G := G0) PV lam, ∀ x < 1100,
      ∃ y < 1100, h • PV x = PV y ∧ labF lam y = labF lam x := by
  obtain ⟨C, hm, hT, helt, hL⟩ := chain_data hC
  have key : ∀ d j, j + d = 3 → lam ≤ j → ∀ h ∈ chainL (G := G0) PV j, ∀ x < 1100,
      ∃ y < 1100, h • PV x = PV y ∧ labF lam y = labF lam x := by
    intro d
    induction d with
    | zero =>
      intro j hj _ h hh x hx
      have hj3 : j = 3 := by omega
      subst hj3
      have := C.last h (by rw [hL, hm]; exact hh)
      exact ⟨x, hx, by rw [this, one_smul], rfl⟩
    | succ d ih =>
      intro j hj hlj h hh x hx
      have hjm : j < C.m := by omega
      obtain ⟨e, he, hh'⟩ := C.cover j hjm h (by rw [hL]; exact hh)
      rw [hT, helt, hL] at *
      obtain ⟨y, hy, hy1, hy2⟩ := ih (j + 1) (by omega) (by omega) _ hh' x hx
      obtain ⟨h1, -⟩ := eltTE_spec (hC.valid j (by omega) e he)
      obtain ⟨h2, h3⟩ := h1 y hy
      refine ⟨ev e.F y, h2, ?_, ?_⟩
      · rw [← h3, ← hy1, ← mul_smul, mul_inv_cancel_left]
      · rw [hinv j hlj (by omega) e he y hy, hy2]
  exact key (3 - lam) lam (by omega) le_rfl

theorem conj_pow' {G : Type*} [Group G] (a b : G) (k : ℕ) : (a * b * a⁻¹) ^ k = a * b ^ k * a⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, pow_succ]; group

theorem act_aux {G X : Type*} [Group G] [MulAction G X] (W h g g0 : G) (k : ℕ) (x : X)
    (hfix : h • x = x) (hh : h * g * h⁻¹ = W⁻¹ * g0 * W) :
    W⁻¹ • (g0 ^ k • (W • x)) = h • (g ^ k • x) := by
  have h1 : (h * g * h⁻¹) ^ k = h * g ^ k * h⁻¹ := conj_pow' h g k
  have h2 : (W⁻¹ * g0 * W⁻¹⁻¹) ^ k = W⁻¹ * g0 ^ k * W⁻¹⁻¹ := conj_pow' W⁻¹ g0 k
  rw [inv_inv] at h2
  have h3 : W⁻¹ * g0 ^ k * W = h * g ^ k * h⁻¹ := by
    rw [← h2, ← h1, hh]
  have h4 : h⁻¹ • x = x := by rw [inv_smul_eq_iff, hfix]
  calc W⁻¹ • (g0 ^ k • (W • x)) = (W⁻¹ * g0 ^ k * W) • x := by simp only [mul_smul]
    _ = (h * g ^ k * h⁻¹) • x := by rw [h3]
    _ = h • (g ^ k • x) := by simp only [mul_smul, h4]

/-- Label invariance for all chain levels `1..3`, the hypothesis of the pruning lemma. -/
@[expose] def LabInv : Prop :=
  ∀ lam, 1 ≤ lam → lam ≤ 3 → ∀ h ∈ chainL (G := G0) PV lam, ∀ x < 1100,
    ∃ y < 1100, h • PV x = PV y ∧ labF lam y = labF lam x

theorem prune_sound (hC : ChainChecks) (hL : LabInv) (g g0 : G0) (prs : List (ℕ × ℕ))
    (hprs : ∀ p ∈ prs, ∃ k : ℕ, Act (g ^ k) p.1 ∧ Act (g0 ^ k) p.2)
    (C : ChainData G0 TE) (hm : C.m = 3) (hT : C.T = ELS) (helt : C.elt = eltTE)
    (hLC : ∀ j, C.L j = chainL PV j)
    (s : List TE) (e : TE) (hs : ∀ x ∈ s, ValidTE x) (he : ValidTE e) (hlen : s.length < C.m)
    (hp : pruneC prs (e :: s) = false) : nodeSet C g g0 (e :: s) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro h hh
  simp only [nodeSet, Finset.mem_filter, Finset.mem_univ, true_and, List.length_cons] at hh
  obtain ⟨hh1, hh2⟩ := hh
  rw [hLC] at hh1
  have hv : ∀ x ∈ e :: s, ValidTE x := by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact he
    · exact hs x hx
  rw [helt] at hh2
  set W := pathElt eltTE (e :: s) with hW
  have hlam3 : s.length + 1 ≤ 3 := by omega
  have hpr : pruneC prs (e :: s) = true := by
    unfold pruneC
    rw [List.all_eq_true]
    intro p hp
    rw [List.all_eq_true]
    intro i hi
    rw [List.mem_range] at hi
    simp only [List.length_cons] at hi ⊢
    obtain ⟨k, hk1, hk2⟩ := hprs p hp
    have hi' : i < 1100 := by omega
    obtain ⟨a1, a2⟩ := apPath_spec (e :: s) hv i hi'
    obtain ⟨b1, b2⟩ := hk2 _ a1
    obtain ⟨c1, c2⟩ := apInv_spec (e :: s) hv _ b1
    obtain ⟨d1, d2⟩ := hk1 i hi'
    have hfix : h • PV i = PV i := (mem_chainL PV _ h).1 hh1 i (by simpa using hi)
    obtain ⟨y, hy, hy1, hy2⟩ := hL (s.length + 1) (by omega) hlam3 h hh1 _ d1
    have hX : PV (apInv (e :: s) (ev p.2 (apPath (e :: s) i))) = PV y := by
      rw [c2, ← b2, a2, act_aux W h g g0 k (PV i) hfix hh2, d2, hy1]
    have hXy := PV_inj ptsOK_true c1 hy hX
    rw [beq_iff_eq, hXy, hy2]
  rw [hpr] at hp
  exact absurd hp (by simp)

open Classical in
theorem search_bound (hC : ChainChecks) (hL : LabInv) (g g0 : G0) (prs : List (ℕ × ℕ))
    (hprs : ∀ p ∈ prs, ∃ k : ℕ, Act (g ^ k) p.1 ∧ Act (g0 ^ k) p.2) :
    (Finset.univ.filter fun h : G0 => h * g * h⁻¹ = g0).card ≤
      cntC ELS (pruneC prs) 3 [] := by
  obtain ⟨C, hm, hT, helt, hLC⟩ := chain_data hC
  have hTv : ∀ j e, e ∈ C.T j → ValidTE e := by
    intro j e he
    rw [hT] at he
    rcases Nat.lt_or_ge j 3 with hj | hj
    · exact hC.valid j hj e he
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 3 := ⟨j - 3, by omega⟩
      simp [ELS] at he
  have := nodeSet_card_le C g g0 (pruneC prs) ValidTE hTv
    (fun s e hs he hlen hp => prune_sound hC hL g g0 prs hprs C hm hT helt hLC s e hs he hlen hp)
    3 [] (fun x hx => by simp at hx) (by rw [hm]; rfl)
  rw [hT] at this
  have hsub : (Finset.univ.filter fun h : G0 => h * g * h⁻¹ = g0) ⊆ nodeSet C g g0 [] := by
    intro h hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
    simp only [nodeSet, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rw [hLC, List.length_nil, mem_chainL]
      intro i hi; omega
    · simpa [pathElt] using hh
  exact (Finset.card_le_card hsub).trans this

end CFSG.LeanEval.Ore.HS
