module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.abelian.Count
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.Basic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.Datum
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.LiftAb
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.zerochange.Assembly

/-! # Zero-change lift on the `u`-side (soluble case of the fixed-generator Key Theorem)

For `N` quasi-minimal normal with `[N,N] ≤ Z` (so `N/Z` is an abelian chief factor and `Z` is
central), perturbing a block `u` by `a ∈ N^L` changes `c(u, r)` by `∏ⱼ [γⱼ, xⱼ]` where
`γⱼ = aⱼ^{τⱼ}` and `xⱼ` are the directions.  The zeros of this map are many (`KeyThm.sol_card`),
the perturbations whose directions do not generate are few (`card_nongen_conj_lifts_le`), so
(with `k > 2m+2`) some zero perturbation generates. -/

@[expose] public section

namespace NikolovSegal.RelComm.SolKT

universe u

open NikolovSegal.KeyThm hiding tau

section
variable {G : Type u} [Group G]

theorem prodFin_rev_inv {L : ℕ} (F : Fin L → G) :
    prodFin (fun i => (F (Fin.rev i))⁻¹) = (prodFin F)⁻¹ := by
  unfold prodFin
  rw [List.prod_inv_reverse]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getElem_reverse, Fin.rev]
    congr 2
    omega

theorem pcomm_inv' (a b : G) : (pcomm a b)⁻¹ = pcomm b a := by
  simp only [pcomm]; group

theorem pconj_memN (N : Subgroup G) [N.Normal] {n : G} (hn : n ∈ N) (w : G) : pconj n w ∈ N := by
  have := Subgroup.Normal.conj_mem inferInstance n hn w⁻¹
  simpa [pconj] using this

/-- conjugation `n ↦ w⁻¹ n w` on `N`. -/
def cNf (N : Subgroup G) [N.Normal] (w : G) (n : N) : N := ⟨pconj (n : G) w, pconj_memN N n.2 w⟩

@[simp] theorem coe_cNf (N : Subgroup G) [N.Normal] (w : G) (n : N) :
    ((cNf N w n : N) : G) = pconj (n : G) w := rfl

theorem cNf_injective (N : Subgroup G) [N.Normal] (w : G) : Function.Injective (cNf N w) := by
  intro a b h
  have := congrArg Subtype.val h
  simp only [coe_cNf, pconj] at this
  exact Subtype.ext (by simpa using this)

/-- if `s` generates `G` modulo `N`, `[N,N] ≤ S` and `S` contains the commutators `[a, s i]`,
then `N ≤ S` (non-abelian version of `gen_comm`). -/
theorem gen_comm_sol (N : Subgroup G) [N.Normal] {ι : Type*} (s : ι → G)
    (hs : Subgroup.closure (Set.range s) ⊔ N = ⊤)
    (hN1 : ⁅N, (⊤ : Subgroup G)⁆ = N) (S : Subgroup G)
    (hNS : ∀ a ∈ N, ∀ b ∈ N, pcomm a b ∈ S)
    (hS : ∀ a ∈ N, ∀ i, pcomm a (s i) ∈ S) : N ≤ S := by
  let T : Subgroup G :=
    { carrier := {w | ∀ a ∈ N, pcomm a w ∈ S}
      one_mem' := by intro a ha; simpa [pcomm] using S.one_mem
      mul_mem' := by
        intro v w hv hw a ha
        have e : pcomm a (v * w) = pcomm a v * pcomm (pconj a v) w := by
          simp only [pcomm, pconj]; group
        rw [e]
        exact S.mul_mem (hv a ha) (hw _ (pconj_memN N ha v))
      inv_mem' := by
        intro w hw a ha
        have e : pcomm a w⁻¹ = (pcomm (pconj a w⁻¹) w)⁻¹ := by
          simp only [pcomm, pconj]; group
        rw [e]
        exact S.inv_mem (hw _ (pconj_memN N ha _)) }
  have hT : T = ⊤ := by
    rw [eq_top_iff, ← hs]
    apply sup_le
    · rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact fun a ha => hS a ha i
    · intro n hn a ha
      exact hNS a ha n hn
  rw [← hN1, Subgroup.commutator_def, Subgroup.closure_le]
  rintro _ ⟨g1, hg1, g2, hg2, rfl⟩
  have : g2⁻¹ ∈ T := by rw [hT]; trivial
  have h := this g1⁻¹ (N.inv_mem hg1)
  convert h using 1
  simp [pcomm, commutatorElement_def]

end

section
variable {G : Type u} [Group G] (N Z : Subgroup G) [N.Normal] [Z.Normal]

theorem card_cent_conj_sol [Finite G] (e r' : G) :
    Nat.card {n : N // (n : G)⁻¹ * (cj r' e)⁻¹ * (n : G) * cj r' e ∈ Z} =
      Nat.card {n : N // (n : G)⁻¹ * r'⁻¹ * (n : G) * r' ∈ Z} := by
  apply le_antisymm
  · refine Nat.card_le_card_of_injective (fun n => ⟨cNf N e⁻¹ n.1, ?_⟩) ?_
    · have h := AbelianKT.pconjZ (Z := Z) n.2 e⁻¹
      simp only [coe_cNf, pconj]
      convert h using 1
      simp only [cj, pconj]; group
    · intro a b h
      exact Subtype.ext (cNf_injective N _ (congrArg Subtype.val h))
  · refine Nat.card_le_card_of_injective (fun n => ⟨cNf N e n.1, ?_⟩) ?_
    · have h := AbelianKT.pconjZ (Z := Z) n.2 e
      simp only [coe_cNf, pconj]
      convert h using 1
      simp only [cj, pconj]; group
    · intro a b h
      exact Subtype.ext (cNf_injective N _ (congrArg Subtype.val h))

/-- `|N/Z| · ∏ᵢ |{n ∈ N | [n,gᵢ] ∈ Z}| ≤ |N|^m`. -/
theorem card_prod_cent_le_sol [Finite G] {m : ℕ} (g : Fin m → G)
    (hg : Subgroup.closure (Set.range g) = ⊤) (hZN : Z ≤ N) (hZne : Z ≠ N) (hNab : ⁅N, N⁆ ≤ Z)
    (hmin : ∀ M : Subgroup G, M.Normal → Z ≤ M → M ≤ N → M = Z ∨ M = N)
    (hN1 : ⁅N, (⊤ : Subgroup G)⁆ = N) :
    Nat.card (N ⧸ Z.subgroupOf N) *
        ∏ i, Nat.card {n : N // (n : G)⁻¹ * (g i)⁻¹ * (n : G) * g i ∈ Z} ≤ Nat.card N ^ m := by
  classical
  haveI := AbelianKT.centMod_normal N Z
  let C : Fin m → Subgroup N := fun i => (AbelianKT.commZ Z (g i)).subgroupOf N
  have hCmem : ∀ i (n : N), n ∈ C i ↔ pcomm (g i) (n : G) ∈ Z := fun i n => Iff.rfl
  have hCcard : ∀ i, Nat.card (C i) =
      Nat.card {n : N // (n : G)⁻¹ * (g i)⁻¹ * (n : G) * g i ∈ Z} := by
    intro i
    refine Nat.card_congr (Equiv.subtypeEquivRight fun n => ?_)
    rw [hCmem]
    have : pcomm (g i) (n : G) = ((n : G)⁻¹ * (g i)⁻¹ * (n : G) * g i)⁻¹ := by
      simp only [pcomm]; group
    rw [this, Z.inv_mem_iff]
  have hD : (⨅ i, C i) = Z.subgroupOf N := by
    apply le_antisymm
    · intro n hn
      have hn' : ∀ i, pcomm (n : G) (g i) ∈ Z := by
        intro i
        have := (hCmem i n).1 ((Subgroup.mem_iInf.1 hn) i)
        rw [← pcomm_inv']
        exact Z.inv_mem this
      have hall : ∀ x : G, pcomm (n : G) x ∈ Z := by
        intro x
        have : AbelianKT.commZ Z (n : G) = ⊤ := by
          rw [eq_top_iff, ← hg, Subgroup.closure_le]
          rintro _ ⟨i, rfl⟩
          exact hn' i
        have hx : x ∈ AbelianKT.commZ Z (n : G) := by rw [this]; trivial
        exact hx
      have hmem : (n : G) ∈ AbelianKT.centMod N Z := ⟨n.2, hall⟩
      rcases hmin (AbelianKT.centMod N Z) inferInstance
        (fun z hz => ⟨hZN hz, fun x => by
          have : pcomm z x = z⁻¹ * pconj z x := by simp only [pcomm, pconj]; group
          rw [this]; exact Z.mul_mem (Z.inv_mem hz) (AbelianKT.pconjZ hz x)⟩)
        (fun w hw => hw.1) with h | h
      · rw [Subgroup.mem_subgroupOf]; rw [← h]; exact hmem
      · exfalso
        apply hZne
        apply le_antisymm hZN
        refine gen_comm_sol N g (by rw [hg]; simp) hN1 Z (fun a ha b hb => hNab ?_) (fun a ha i => ?_)
        · simpa [pcomm, commutatorElement_def] using
            Subgroup.commutator_mem_commutator (N.inv_mem ha) (N.inv_mem hb)
        · have : a ∈ AbelianKT.centMod N Z := by rw [h]; exact ha
          exact this.2 _
    · intro n hn
      rw [Subgroup.mem_subgroupOf] at hn
      refine Subgroup.mem_iInf.2 fun i => ?_
      rw [hCmem]
      have h1 := AbelianKT.pconjZ (Z := Z) (Z.inv_mem hn) (g i)
      have : pcomm (g i) (n : G) = pconj ((n : G)⁻¹) (g i) * (n : G) := by
        simp only [pcomm, pconj, mul_assoc]
      rw [this]
      exact Z.mul_mem h1 hn
  have h1 : Nat.card (N ⧸ Z.subgroupOf N) ≤ ∏ i, (C i).index := by
    have := Subgroup.index_iInf_le C
    rw [hD] at this
    exact this
  calc Nat.card (N ⧸ Z.subgroupOf N) *
        ∏ i, Nat.card {n : N // (n : G)⁻¹ * (g i)⁻¹ * (n : G) * g i ∈ Z}
      ≤ (∏ i, (C i).index) * ∏ i, Nat.card (C i) := by
        simp only [hCcard]
        exact Nat.mul_le_mul_right _ h1
    _ = ∏ i, ((C i).index * Nat.card (C i)) := (Finset.prod_mul_distrib).symm
    _ = Nat.card N ^ m := by simp [Subgroup.index_mul_card]

end


section
variable {G : Type u} [Group G] (N Z : Subgroup G) [N.Normal] [Z.Normal]

/-- the non-generating perturbations are few -/
theorem card_bad_le_sol [Finite G] {L m k : ℕ} (g : Fin m → G)
    (hg : Subgroup.closure (Set.range g) = ⊤)
    (σ : Fin L → Fin m) (hσ : ∀ i, (Finset.univ.filter fun j => σ j = i).card = k)
    (hZN : Z ≤ N) (hZΦ : Z ≤ frattini G) (hNab : ⁅N, N⁆ ≤ Z)
    (hmin : ∀ M : Subgroup G, M.Normal → Z ≤ M → M ≤ N → M = Z ∨ M = N)
    (u : Fin L → G)
    (hy : Subgroup.closure (Set.range fun j => cj (g (σ j)) (tau (fun j => g (σ j)) u j)) ⊔ N = ⊤) :
    Nat.card {a : Fin L → N // Subgroup.closure (Set.range fun j =>
        cj (g (σ j)) (tau (fun j => g (σ j)) (fun j => (a j : G) * u j) j)) ≠ ⊤} ≤
      Nat.card (N ⧸ Z.subgroupOf N) ^ m *
        (∏ i, Nat.card {n : N // (n : G)⁻¹ * (g i)⁻¹ * (n : G) * g i ∈ Z}) ^ k := by
  classical
  set r : Fin L → G := fun j => g (σ j) with hr
  set e : Fin L → G := fun j => u j * hPre r j with he
  set y : Fin L → G := fun j => cj (r j) (e j) with hyd
  have hy' : Subgroup.closure (Set.range y) ⊔ N = ⊤ := by
    have := closure_tau_eq r u
    rw [← hy, this]
  have key := card_nongen_conj_lifts_le g hg N Z hZN hZΦ hNab hmin y hy'
  set B := {a : Fin L → N // Subgroup.closure (Set.range fun j =>
        cj (r j) (tau r (fun j => (a j : G) * u j) j)) ≠ ⊤}
  let ν : (Fin L → N) → Fin L → N := fun a j => cNf N (e j) (a j)
  have hcl : ∀ a : Fin L → N, Subgroup.closure (Set.range fun j =>
        cj (r j) (tau r (fun j => (a j : G) * u j) j)) =
      Subgroup.closure (Set.range fun j => ((ν a j : N) : G)⁻¹ * y j * (ν a j : N)) := by
    intro a
    rw [closure_tau_eq]
    congr 2
    funext j
    simp only [ν, coe_cNf, pconj, y, cj, e]
    group
  have inj : Function.Injective (fun a : B => (⟨ν a.1, by
      have := a.2
      rwa [hcl] at this⟩ : {n : Fin L → N //
        Subgroup.closure (Set.range fun j => ((n j : N) : G)⁻¹ * y j * (n j : N)) ≠ ⊤})) := by
    intro a b h
    apply Subtype.ext
    funext j
    exact cNf_injective N _ (congrFun (congrArg Subtype.val h) j)
  have h1 := (Nat.card_le_card_of_injective _ inj).trans key
  refine h1.trans ?_
  refine Nat.mul_le_mul_left _ (le_of_eq ?_)
  calc ∏ j, Nat.card {n : N // (n : G)⁻¹ * (y j)⁻¹ * (n : G) * y j ∈ Z}
      = ∏ j, Nat.card {n : N // (n : G)⁻¹ * (g (σ j))⁻¹ * (n : G) * g (σ j) ∈ Z} :=
        Finset.prod_congr rfl fun j _ => card_cent_conj_sol N Z (e j) (r j)
    _ = _ := by
        set f : Fin m → ℕ := fun i => Nat.card {n : N // (n : G)⁻¹ * (g i)⁻¹ * (n : G) * g i ∈ Z}
        show ∏ j, f (σ j) = (∏ i, f i) ^ k
        rw [Finset.prod_comp, ← Finset.prod_pow Finset.univ k f]
        calc ∏ b ∈ Finset.univ.image σ, f b ^ (Finset.univ.filter fun a => σ a = b).card
            = ∏ b ∈ Finset.univ.image σ, f b ^ k := Finset.prod_congr rfl fun b _ => by rw [hσ b]
          _ = ∏ b, f b ^ k := Finset.prod_subset (Finset.subset_univ _) fun b _ hb => by
            have h0 := hσ b
            have : (Finset.univ.filter fun j => σ j = b) = ∅ :=
              Finset.filter_eq_empty_iff.2 fun j _ hj =>
                hb (Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩)
            rw [this] at h0
            simp at h0
            subst h0
            simp

/-- many perturbations leave the value unchanged -/
theorem card_zero_ge [Finite G] {d L : ℕ} (g : Fin d → G)
    (hg : Subgroup.closure (Set.range g) = ⊤) (hN : IsQMN N) (hZ : IsZOf N Z)
    (hZc : ⁅Z, (⊤ : Subgroup G)⁆ = ⊥) (hN'Z : ⁅N, N⁆ ≤ Z) (r u : Fin L → G) :
    Nat.card (Fin L → N) ≤ Nat.card (N ⧸ Z.subgroupOf N) ^ (d + 2) *
      Nat.card {a : Fin L → N // cProd (fun j => (a j : G) * u j) r = cProd u r} := by
  refine (sol_card g hg hN hZ hZc hN'Z (fun j => cj (r (Fin.rev j)) (tau r u (Fin.rev j)))).trans
    (Nat.mul_le_mul_left _ ?_)
  let a : (Fin L → N) → (Fin L → N) := fun β i =>
    ⟨pconj ((β (Fin.rev i) : N) : G) (tau r u i)⁻¹, pconj_memN N (β (Fin.rev i)).2 _⟩
  refine Nat.card_le_card_of_injective (fun β => ⟨a β.1, ?_⟩) ?_
  · have hβ : (pmap N (fun j => cj (r (Fin.rev j)) (tau r u (Fin.rev j))) β.1 : G) = 1 := by
      rw [β.2]; rfl
    rw [coe_pmap] at hβ
    have h2 := prodFin_rev_inv (fun j => pcomm (cj (r (Fin.rev j)) (tau r u (Fin.rev j)))
      ((β.1 j : N) : G))
    rw [hβ, inv_one] at h2
    have h := cProd_mul_left (fun j => (a β.1 j : G)) u r
    have h3 : (prodFin fun j => cj (tc (a β.1 j : G) (r j)) (tau r u j)) = 1 := by
      rw [← h2]
      congr 1; funext j
      simp only [Fin.rev_rev, pcomm_inv', a, tc, cj, pconj, pcomm]
      group
    rw [h3] at h
    exact (mul_inv_eq_one.1 h)
  · intro β β' h
    apply Subtype.ext
    funext j
    have h1 := congrFun (congrArg Subtype.val h) (Fin.rev j)
    have h2 := congrArg Subtype.val h1
    simp only [a, pconj, Fin.rev_rev] at h2
    exact Subtype.ext (by simpa using h2)

/-- **Zero-change lift on the `u`-side.** -/
theorem block_lift_sol [Finite G] {m k : ℕ} (hk : 2 * m + 2 < k) (g : Fin m → G)
    (hg : Subgroup.closure (Set.range g) = ⊤)
    (hN : IsQMN N) (hZ : IsZOf N Z) (hZc : ⁅Z, (⊤ : Subgroup G)⁆ = ⊥)
    (hN'Z : ⁅N, N⁆ ≤ Z) (u : Fin (k * m) → G)
    (hu : Subgroup.closure (Set.range fun j => cj (rep g k j) (tau (rep g k) u j)) ⊔ N = ⊤) :
    ∃ a : Fin (k * m) → N,
      cProd (fun j => (a j : G) * u j) (rep g k) = cProd u (rep g k) ∧
      Subgroup.closure (Set.range fun j => cj (rep g k j)
        (tau (rep g k) (fun j => (a j : G) * u j) j)) = ⊤ := by
  classical
  by_contra hcon
  push Not at hcon
  have hZN : Z ≤ N := hZ.2.1.le
  have hZΦ : Z ≤ frattini G := hZ.le_frattini hN
  have hZne : Z ≠ N := hZ.2.1.ne
  have hmin : ∀ M : Subgroup G, M.Normal → Z ≤ M → M ≤ N → M = Z ∨ M = N := by
    intro M hM hZM hMN
    by_cases hlt : M < N
    · exact Or.inl (le_antisymm (hZ.2.2 M hM hlt) hZM)
    · exact Or.inr (eq_of_le_of_not_lt hMN hlt)
  have hN1 : ⁅N, (⊤ : Subgroup G)⁆ = N := hN.2.1
  set mq := Nat.card (N ⧸ Z.subgroupOf N) with hmq
  set P := ∏ i, Nat.card {n : N // (n : G)⁻¹ * (g i)⁻¹ * (n : G) * g i ∈ Z} with hP
  have hq2 : 2 ≤ mq := card_quot_ge_two hZ
  have hPle : mq * P ≤ Nat.card N ^ m :=
    card_prod_cent_le_sol N Z g hg hZN hZne hN'Z hmin hN1
  have hB := card_bad_le_sol N Z g hg (fun j : Fin (k * m) => (finProdFinEquiv.symm j).2)
    (fun i => AbelianKT.card_fiber_prodEquiv k m i) hZN hZΦ hN'Z hmin u hu
  have hZ0 := card_zero_ge N Z g hg hN hZ hZc hN'Z (rep g k) u
  have hsub : Nat.card {a : Fin (k * m) → N // cProd (fun j => (a j : G) * u j) (rep g k) =
      cProd u (rep g k)} ≤ Nat.card {a : Fin (k * m) → N // Subgroup.closure (Set.range fun j =>
        cj (g (finProdFinEquiv.symm j).2) (tau (fun j => g (finProdFinEquiv.symm j).2)
          (fun j => (a j : G) * u j) j)) ≠ ⊤} :=
    Nat.card_le_card_of_injective (fun a => ⟨a.1, hcon a.1 a.2⟩) (fun a b h => by
      have := congrArg Subtype.val h
      exact Subtype.ext this)
  have hNpos : 0 < Nat.card N := Nat.card_pos
  have hcard : Nat.card (Fin (k * m) → N) = Nat.card N ^ (k * m) := by simp [Nat.card_pi]
  have h1 : Nat.card N ^ (k * m) ≤ mq ^ (m + 2) * (mq ^ m * P ^ k) :=
    hcard ▸ hZ0.trans (Nat.mul_le_mul_left _ (hsub.trans hB))
  have h2 : (mq * P) ^ k ≤ (Nat.card N ^ m) ^ k := Nat.pow_le_pow_left hPle k
  have h3 : Nat.card N ^ (k * m) = (Nat.card N ^ m) ^ k := by rw [← pow_mul, mul_comm]
  have h4 : mq ^ k * Nat.card N ^ (k * m) ≤ mq ^ (2 * m + 2) * Nat.card N ^ (k * m) := by
    calc mq ^ k * Nat.card N ^ (k * m) ≤ mq ^ k * (mq ^ (m + 2) * (mq ^ m * P ^ k)) :=
          Nat.mul_le_mul_left _ h1
      _ = mq ^ (2 * m + 2) * (mq * P) ^ k := by rw [mul_pow]; ring
      _ ≤ mq ^ (2 * m + 2) * (Nat.card N ^ m) ^ k := Nat.mul_le_mul_left _ h2
      _ = _ := by rw [h3]
  have h5 : mq ^ k ≤ mq ^ (2 * m + 2) := Nat.le_of_mul_le_mul_right h4 (by positivity)
  have h6 : mq ^ (2 * m + 2) < mq ^ k := Nat.pow_lt_pow_right (by omega) hk
  omega

end

end NikolovSegal.RelComm.SolKT
