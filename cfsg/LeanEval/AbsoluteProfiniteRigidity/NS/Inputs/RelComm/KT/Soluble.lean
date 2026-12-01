module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.Datum
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.ZeroChange
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.Soluble
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.soluble.Case

/-! # Soluble case of the fixed-generator Key Theorem (node `rc-kt-soluble`)

`[Z,G] = 1`, `1 ≠ N' ≤ Z`, `K = N'`.  Since `N' ≤ Z ≤ Φ(G)` (`IsZOf.le_frattini`), generation
modulo `N'` is generation: no lifting needed.  Perturb blocks `0,1,2` by `a ∈ N` (`cProd_mul_left`);
modulo the block-order conjugations (by current block values, elements of `H`; conjugating a
direction tuple keeps `closure ⊔ N' = ⊤`) the derivative is `∏_{i<3} ∏_j pcomm(a'_{ij}, x_{ij})` with
`x i` the (conjugated) directions of block `i`, and `KeyThm.prop71` solves `κ = (val)⁻¹ h ∈ N'`
(needs `d + 2 ≤ k*m` with `d = m`). -/

public section

namespace NikolovSegal.RelComm

universe u

variable {G : Type u} [Group G]

open KeyThm

theorem prodFin_three {n : ℕ} (f : Fin (n + 3) → G) :
    prodFin f = f 0 * (f 1 * (f 2 * prodFin fun i : Fin n => f i.succ.succ.succ)) := by
  simp [prodFin, List.ofFn_succ]

/-- One block of the perturbation: from the prop71 output `a'` build `a ∈ N` with
`c(a·u, y) = M⁻¹ (∏ⱼ [a'ⱼ, M dⱼ M⁻¹]) M c(u, y)`. -/
theorem block_pert {L : ℕ} (N : Subgroup G) [N.Normal] (y u : Fin L → G) (M : G)
    (a' : Fin L → N) :
    ∃ a : Fin L → G, (∀ j, a j ∈ N) ∧
      cProd (fun j => a j * u j) y =
        M⁻¹ * (prodFin fun j => pcomm (a' j : G) (M * cj (y j) (tau y u j) * M⁻¹)) * M *
          cProd u y := by
  refine ⟨fun j => tau y u j * (M⁻¹ * (a' j : G) * M) * (tau y u j)⁻¹, fun j => ?_, ?_⟩
  · have : M⁻¹ * (a' j : G) * M ∈ N := by
      simpa using (inferInstance : N.Normal).conj_mem _ (a' j).2 M⁻¹
    exact (inferInstance : N.Normal).conj_mem _ this _
  · have h1 := cProd_mul_left (fun j => tau y u j * (M⁻¹ * (a' j : G) * M) * (tau y u j)⁻¹) u y
    have e : (prodFin fun j => cj (tc (tau y u j * (M⁻¹ * (a' j : G) * M) * (tau y u j)⁻¹) (y j))
        (tau y u j)) = M⁻¹ * (prodFin fun j => pcomm (a' j : G) (M * cj (y j) (tau y u j) * M⁻¹)) * M := by
      have := prodFin_conj M⁻¹ (fun j => pcomm (a' j : G) (M * cj (y j) (tau y u j) * M⁻¹))
      simp only [inv_inv] at this
      rw [← this]
      congr 1; funext j
      have := pcomm_conj_conj M⁻¹ (a' j : G) (M * cj (y j) (tau y u j) * M⁻¹)
      simp only [inv_inv] at this
      rw [← this]
      simp only [tc, pcomm, cj]; group
    rw [e] at h1
    rw [← h1]; group

theorem gen_mod_pert {ι : Type*} (N : Subgroup G) [N.Normal] (E E' : ι → G)
    (h : ∀ j, (E j)⁻¹ * E' j ∈ N) :
    Subgroup.closure (Set.range E') ⊔ N = Subgroup.closure (Set.range E) ⊔ N := by
  apply le_antisymm
  · refine sup_le ?_ le_sup_right
    rw [Subgroup.closure_le]
    rintro _ ⟨j, rfl⟩
    have : E' j = E j * ((E j)⁻¹ * E' j) := by group
    rw [this]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left (Subgroup.subset_closure ⟨j, rfl⟩))
      (Subgroup.mem_sup_right (h j))
  · refine sup_le ?_ le_sup_right
    rw [Subgroup.closure_le]
    rintro _ ⟨j, rfl⟩
    have : E j = E' j * ((E j)⁻¹ * E' j)⁻¹ := by group
    rw [this]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left (Subgroup.subset_closure ⟨j, rfl⟩))
      (Subgroup.inv_mem _ (Subgroup.mem_sup_right (h j)))

/-- **Zero-change lift on the `u`-side** (needs `k > 2m + 2`; see `SolKT.block_lift_sol`). -/
theorem block_lift [Finite G] {m k : ℕ} (hk : 2 * m + 2 < k) (g : Fin m → G)
    (hg : Subgroup.closure (Set.range g) = ⊤)
    (N Z : Subgroup G) [N.Normal] (hN : IsQMN N) (hZ : IsZOf N Z) (hZc : ⁅Z, (⊤ : Subgroup G)⁆ = ⊥)
    (hN' : ⁅N, N⁆ ≠ ⊥) (hN'Z : ⁅N, N⁆ ≤ Z) (u : Fin (k * m) → G)
    (hu : Subgroup.closure (Set.range fun j => cj (rep g k j) (tau (rep g k) u j)) ⊔ N = ⊤) :
    ∃ n : Fin (k * m) → G, (∀ j, n j ∈ N) ∧
      cProd (fun j => n j * u j) (rep g k) = cProd u (rep g k) ∧
      Subgroup.closure (Set.range fun j => cj (rep g k j)
        (tau (rep g k) (fun j => n j * u j) j)) = ⊤ := by
  haveI := hZ.1
  obtain ⟨a, ha, hgen⟩ := SolKT.block_lift_sol N Z hk g hg hN hZ hZc hN'Z u hu
  exact ⟨fun j => (a j : G), fun j => (a j).2, ha, hgen⟩

theorem fcase_soluble [Finite G] {m B k : ℕ} (hB : 3 ≤ B) (hk : 2 * m + 2 < k) (g : Fin m → G)
    (hg : Subgroup.closure (Set.range g) = ⊤)
    (H N Z : Subgroup G) [H.Normal] (hH : ⁅H, (⊤ : Subgroup G)⁆ = H) (hNH : N ≤ H)
    (hN : IsQMN N) (hZ : IsZOf N Z) (hZc : ⁅Z, (⊤ : Subgroup G)⁆ = ⊥) (hN' : ⁅N, N⁆ ≠ ⊥)
    (hN'Z : ⁅N, N⁆ ≤ Z)
    (h : G) (v : FDatum G B k m) (hvH : v.InH H) (hvg : v.GenMod g ⁅N, N⁆)
    (hv : (v.val g)⁻¹ * h ∈ ⁅N, N⁆) :
    ∃ w : FDatum G B k m, w.InH H ∧ w.GenMod g ⊥ ∧ w.val g = h := by
  classical
  haveI hNn : N.Normal := hN.1
  have hm : m + 2 ≤ k * m := by
    have hm2 : 2 ≤ m := by
      by_contra hlt
      apply hN'
      have hcomm : ∀ a b : G, a * b = b * a := by
        intro a b
        have ha : a ∈ Subgroup.closure (Set.range g) := hg ▸ Subgroup.mem_top a
        have hb : b ∈ Subgroup.closure (Set.range g) := hg ▸ Subgroup.mem_top b
        interval_cases m
        · have : Set.range g = ∅ := Set.range_eq_empty g
          rw [this, Subgroup.closure_empty, Subgroup.mem_bot] at ha hb
          rw [ha, hb]
        · have : Set.range g = {g 0} := by
            ext x; simp [Fin.exists_fin_one, eq_comm]
          rw [this, ← Subgroup.zpowers_eq_closure, Subgroup.mem_zpowers_iff] at ha hb
          obtain ⟨i, rfl⟩ := ha
          obtain ⟨j, rfl⟩ := hb
          exact (Commute.zpow_zpow_self (g 0) i j).eq
      rw [eq_bot_iff, Subgroup.commutator_le]
      intro x _ y _
      rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
      exact hcomm x y
    nlinarith
  have hcent : ∀ w ∈ ⁅N, N⁆, ∀ x : G, w * x = x * w := by
    intro w hw x
    have h1 : Z ≤ Subgroup.centralizer (⊤ : Subgroup G) :=
      Subgroup.commutator_eq_bot_iff_le_centralizer.1 hZc
    exact (Subgroup.mem_centralizer_iff.1 (h1 (hN'Z hw)) x (Subgroup.mem_top x)).symm
  obtain ⟨n, rfl⟩ : ∃ n, B = n + 3 := ⟨B - 3, by omega⟩
  set y := rep g k with hy
  -- the three perturbed blocks
  set u : Fin 3 → Fin (k * m) → G := fun i => v ⟨i.val, by omega⟩ with hu
  set c : Fin 3 → G := fun i => cProd (u i) y with hc
  set M : Fin 3 → G := ![1, c 0, c 0 * c 1] with hM
  set x : Fin 3 → Fin (k * m) → G := fun i j => M i * cj (y j) (tau y (u i) j) * (M i)⁻¹ with hxdef
  have hx : ∀ i, Subgroup.closure (Set.range (x i)) ⊔ ⁅N, N⁆ = ⊤ := by
    intro i
    have h1 := closure_sup_conj (K := ⁅N, N⁆) (M i) (hvg ⟨i.val, by omega⟩)
    have h2 : Subgroup.map (MulAut.conj (M i)).toMonoidHom
        (Subgroup.closure (Set.range (v.dir g ⟨i.val, by omega⟩))) =
        Subgroup.closure (Set.range (x i)) := by
      rw [MonoidHom.map_closure, ← Set.range_comp]
      congr 2
    rwa [h2] at h1
  obtain ⟨a', ha'⟩ := prop71 g hg (m := k * m) hm N Z hN hZ hZc hN' hN'Z x hx
    ((v.val g)⁻¹ * h) hv
  set R : Fin 3 → G := fun i => prodFin fun j => pcomm (a' i j : G) (x i j) with hR
  have hblk := fun i => block_pert N y (u i) (M i) (a' i)
  choose a haN haP using hblk
  -- generation modulo `N` of the perturbed blocks
  have hgen : ∀ i, Subgroup.closure (Set.range fun j =>
      cj (y j) (tau y (fun j => a i j * u i j) j)) ⊔ N = ⊤ := by
    intro i
    have h0 := hvg ⟨i.val, by omega⟩
    have hN'N : ⁅N, N⁆ ≤ N := Subgroup.commutator_le_left N N
    have h0' : Subgroup.closure (Set.range (v.dir g ⟨i.val, by omega⟩)) ⊔ N = ⊤ :=
      eq_top_iff.2 (h0.ge.trans (sup_le_sup_left hN'N _))
    rw [closure_tau_eq, gen_mod_pert N (fun j => cj (y j) (u i j * hPre y j))
      (fun j => cj (y j) ((a i j * u i j) * hPre y j)) ?_]
    · rw [← closure_tau_eq]; exact h0'
    · intro j
      have e : (cj (y j) (u i j * hPre y j))⁻¹ * cj (y j) ((a i j * u i j) * hPre y j) =
          (u i j * hPre y j)⁻¹ * ((y j)⁻¹ * (a i j)⁻¹ * y j * a i j) * (u i j * hPre y j) := by
        simp only [cj]; group
      rw [e]
      have h1 : (y j)⁻¹ * (a i j)⁻¹ * y j * a i j ∈ N :=
        N.mul_mem (by simpa [mul_assoc] using hNn.conj_mem _ (N.inv_mem (haN i j)) (y j)⁻¹)
          (haN i j)
      simpa using hNn.conj_mem _ h1 (u i j * hPre y j)⁻¹
  have hΦ : ⁅N, N⁆ ≤ frattini G := hN'Z.trans (hZ.le_frattini hN)
  choose nn hnN hnP hngen using fun i =>
    block_lift hk g hg N Z hN hZ hZc hN' hN'Z (fun j => a i j * u i j) (hgen i)
  set e : Fin 3 → Fin (k * m) → G := fun i j => nn i j * (a i j * u i j) with he
  set w : FDatum G (n + 3) k m := fun b => if hb : b.val < 3 then e ⟨b.val, hb⟩ else v b with hw
  refine ⟨w, ?_, ?_, ?_⟩
  · intro b j
    by_cases hb : b.val < 3
    · simp only [hw, dif_pos hb, he]
      exact H.mul_mem (hNH (hnN _ j)) (H.mul_mem (hNH (haN _ j)) (hvH _ j))
    · simp only [hw, dif_neg hb]; exact hvH _ j
  · intro b
    rw [sup_bot_eq]
    by_cases hb : b.val < 3
    · have hd : w.dir g b = fun j => cj (rep g k j) (tau (rep g k) (e ⟨b.val, hb⟩) j) := by
        funext j; simp only [FDatum.dir, hw, dif_pos hb]
      rw [hd]
      exact hngen ⟨b.val, hb⟩
    · have : w.dir g b = v.dir g b := by funext j; simp only [FDatum.dir, hw, dif_neg hb]
      rw [this]
      exact closure_eq_top_of_sup_le_frattini hΦ (hvg b)
  · have hcP : ∀ i, cProd (e i) y = (M i)⁻¹ * R i * M i * c i := by
      intro i
      have := hnP i
      rw [haP i] at this
      exact this
    have hκ : prodFin R = R 0 * (R 1 * (R 2 * 1)) := by
      simp [prodFin, List.ofFn_succ]
    have hvval : v.val g = c 0 * (c 1 * (c 2 *
        prodFin fun i : Fin n => cProd (v i.succ.succ.succ) y)) := by
      unfold FDatum.val; rw [prodFin_three]; rfl
    have hwval : w.val g = cProd (e 0) y * (cProd (e 1) y * (cProd (e 2) y *
        prodFin fun i : Fin n => cProd (v i.succ.succ.succ) y)) := by
      unfold FDatum.val; rw [prodFin_three]
      have h0 : w 0 = e 0 := by simp [hw] <;> rfl
      have h1 : w 1 = e 1 := by simp [hw] <;> rfl
      have h2 : w 2 = e 2 := by simp [hw] <;> rfl
      have h3 : (fun i : Fin n => cProd (w i.succ.succ.succ) y) = fun i : Fin n => cProd (v i.succ.succ.succ) y := by
        funext i
        have : ¬ (i.succ.succ.succ).val < 3 := by simp
        simp only [hw, dif_neg this]
      show cProd (w 0) y * (cProd (w 1) y * (cProd (w 2) y * prodFin fun i : Fin n => cProd (w i.succ.succ.succ) y)) = _
      rw [h0, h1, h2, h3]
    have hκm : prodFin R ∈ ⁅N, N⁆ := ha' ▸ hv
    have hh : h = prodFin R * v.val g := by
      have : h = v.val g * prodFin R := by rw [← ha']; group
      rw [this]; exact (hcent _ hκm _).symm
    rw [hwval, hcP, hcP, hcP, hh, hκ, hvval]
    simp only [hM]
    simp
    group

end NikolovSegal.RelComm
