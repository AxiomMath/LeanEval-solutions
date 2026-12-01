module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.QMN
public import Mathlib.Algebra.Group.Commutator
public import Mathlib.GroupTheory.Commutator.Basic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.Lift

/-! # Helpers for the easy case (node `kt-easy`)

* perturbing the `u`'s by elements that are central modulo `K` does not change the direction
  elements modulo `K`;
* if `Z` is abelian and normal and `y` generates `G`, then every element of `[Z,G]` is
  `∏ⱼ [bⱼ, yⱼ]` with `bⱼ ∈ Z`. -/

public section

open scoped commutatorElement


namespace NikolovSegal.KeyThm

universe u

variable {G : Type u} [Group G]

theorem pcomm_mul_central_left {a : G} (ha : ∀ g, a * g = g * a) (u z : G) :
    pcomm (a * u) z = pcomm u z := by
  have h : a⁻¹ * z⁻¹ * a = z⁻¹ := by
    rw [mul_assoc, ← ha z⁻¹, inv_mul_cancel_left]
  unfold pcomm
  calc (a * u)⁻¹ * z⁻¹ * (a * u) * z = u⁻¹ * (a⁻¹ * z⁻¹ * a) * u * z := by group
    _ = u⁻¹ * z⁻¹ * u * z := by rw [h]

theorem tau_mul_central {L : ℕ} {a : Fin L → G} (ha : ∀ j g, a j * g = g * a j) (u z : Fin L → G)
    (j : Fin L) : tau (fun j => a j * u j) z j = a j * tau u z j := by
  have key : ∀ l, pcomm (a l * u l) (z l) = pcomm (u l) (z l) :=
    fun l => pcomm_mul_central_left (ha l) _ _
  simp only [tau, key, mul_assoc]

theorem dirElt_mul_central {L : ℕ} {a : Fin L → G} (ha : ∀ j g, a j * g = g * a j)
    (u z : Fin L → G) (j : Fin L) : dirElt (fun j => a j * u j) z j = dirElt u z j := by
  unfold dirElt
  rw [tau_mul_central ha]
  unfold pconj
  have h : (a j)⁻¹ * z j * a j = z j := by
    rw [mul_assoc, ← ha _ (z j)]; simp [mul_assoc]
  calc (a j * tau u z j)⁻¹ * z j * (a j * tau u z j)
      = (tau u z j)⁻¹ * ((a j)⁻¹ * z j * a j) * tau u z j := by group
    _ = (tau u z j)⁻¹ * z j * tau u z j := by rw [h]

theorem pcomm_mem_of_mem {Z : Subgroup G} [Z.Normal] {b : G} (hb : b ∈ Z) (g : G) :
    pcomm b g ∈ Z := by
  have h : g⁻¹ * b * g ∈ Z := by
    have := Subgroup.Normal.conj_mem inferInstance b hb g⁻¹
    simpa using this
  have e : pcomm b g = b⁻¹ * (g⁻¹ * b * g) := by unfold pcomm; group
  rw [e]; exact Z.mul_mem (Z.inv_mem hb) h

theorem pcomm_mem_commutator {Z : Subgroup G} {b : G} (hb : b ∈ Z) (g : G) :
    pcomm b g ∈ ⁅Z, (⊤ : Subgroup G)⁆ := by
  have := Subgroup.commutator_mem_commutator (Z.inv_mem hb) (Subgroup.mem_top g⁻¹)
  have e : pcomm b g = ⁅b⁻¹, g⁻¹⁆ := by
    rw [commutatorElement_def]; unfold pcomm; group
  rw [e]; exact this

/-- Every element of `[Z,G]` is `∏ⱼ [bⱼ, yⱼ]` with `bⱼ ∈ Z`, when `Z` is abelian and normal and
`y` generates `G`. -/
theorem exists_prod_pcomm_of_comm {L : ℕ} (Z : Subgroup G) [Z.Normal]
    (hZ : ∀ a ∈ Z, ∀ b ∈ Z, a * b = b * a) (y : Fin L → G)
    (hy : Subgroup.closure (Set.range y) = ⊤) {p : G} (hp : p ∈ ⁅Z, (⊤ : Subgroup G)⁆) :
    ∃ b : Fin L → G, (∀ j, b j ∈ Z) ∧ prodFin (fun j => pcomm (b j) (y j)) = p := by
  letI : CommGroup Z :=
    { (inferInstance : Group Z) with mul_comm := fun a b => Subtype.ext (hZ a a.2 b b.2) }
  have c_mul : ∀ (j : Fin L) (a b : G), a ∈ Z → b ∈ Z →
      pcomm (a * b) (y j) = pcomm a (y j) * pcomm b (y j) := by
    intro j a b ha hb
    have hα : b⁻¹ * pcomm a (y j) = pcomm a (y j) * b⁻¹ :=
      hZ _ (Z.inv_mem hb) _ (pcomm_mem_of_mem ha _)
    unfold pcomm at hα ⊢
    calc (a * b)⁻¹ * (y j)⁻¹ * (a * b) * y j
        = b⁻¹ * (a⁻¹ * (y j)⁻¹ * a * y j) * ((y j)⁻¹ * b * y j) := by group
      _ = (a⁻¹ * (y j)⁻¹ * a * y j) * b⁻¹ * ((y j)⁻¹ * b * y j) := by rw [hα]
      _ = _ := by group
  let cH : Fin L → Z →* Z := fun j =>
    { toFun := fun b => ⟨pcomm b (y j), pcomm_mem_of_mem b.2 _⟩
      map_one' := by apply Subtype.ext; simp [pcomm]
      map_mul' := fun a b => Subtype.ext (c_mul j a b a.2 b.2) }
  let Φ : (Fin L → Z) →* Z :=
    { toFun := fun b => ∏ j, cH j (b j)
      map_one' := by simp
      map_mul' := fun a b => by simp [Finset.prod_mul_distrib] }
  let A : Subgroup G := Φ.range.map Z.subtype
  have hgen : ∀ g ∈ Subgroup.closure (Set.range y), ∀ b : G, b ∈ Z → pcomm b g ∈ A := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      intro b hb
      refine ⟨cH j ⟨b, hb⟩, ⟨Pi.mulSingle j ⟨b, hb⟩, ?_⟩, rfl⟩
      show ∏ i, cH i ((Pi.mulSingle j (⟨b, hb⟩ : Z) : Fin L → Z) i) = cH j ⟨b, hb⟩
      rw [Finset.prod_eq_single j]
      · simp
      · intro i _ hij; simp [Pi.mulSingle_eq_of_ne hij]
      · simp
    | one => intro b hb; simpa [pcomm] using A.one_mem
    | mul g1 g2 _ _ ih1 ih2 =>
      intro b hb
      have e : pcomm b (g1 * g2) = pcomm b g1 * pcomm (g1⁻¹ * b * g1) g2 := by
        unfold pcomm; group
      rw [e]
      refine A.mul_mem (ih1 b hb) (ih2 _ ?_)
      have := Subgroup.Normal.conj_mem inferInstance b hb g1⁻¹
      simpa using this
    | inv g _ ih =>
      intro b hb
      have e : pcomm b g⁻¹ = (pcomm (g * b * g⁻¹) g)⁻¹ := by
        unfold pcomm; group
      rw [e]
      exact A.inv_mem (ih _ (Subgroup.Normal.conj_mem inferInstance b hb g))
  have hK : ⁅Z, (⊤ : Subgroup G)⁆ ≤ A := by
    rw [Subgroup.commutator_def]
    apply (Subgroup.closure_le _).2
    rintro _ ⟨q, hq, g, -, rfl⟩
    have e : ⁅q, g⁆ = pcomm q⁻¹ g⁻¹ := by
      rw [commutatorElement_def]; unfold pcomm; group
    rw [e]
    exact hgen _ (hy ▸ Subgroup.mem_top _) _ (Z.inv_mem hq)
  obtain ⟨a, ⟨b, rfl⟩, rfl⟩ := hK hp
  refine ⟨fun j => (b j : G), fun j => (b j).2, ?_⟩
  show _ = Z.subtype (∏ j, cH j (b j))
  rw [← List.prod_ofFn, map_list_prod, List.map_ofFn]
  rfl

theorem closure_eq_top_of_sup_le_frattini [Finite G] {S K : Subgroup G} (hK : K ≤ frattini G)
    (h : S ⊔ K = ⊤) : S = ⊤ := by
  apply frattini_nongenerating
  rw [eq_top_iff, ← h]
  exact sup_le_sup_left hK _

/-- **Easy case** (`[Z,G] ≠ 1`, `K = [Z,G]`): perturb `u 0` by elements of `Z`. -/
theorem case_easy_proof (d : ℕ) : ∃ c : ℕ, ∀ (D L : ℕ), c ≤ L → ∀ (G : Type u) [Group G] [Finite G] (g : Fin d → G), Subgroup.closure (Set.range g) = ⊤ →
    ∀ (H N Z : Subgroup G) [H.Normal], ⁅H, (⊤ : Subgroup G)⁆ = H → N ≤ H → IsQMN N → IsZOf N Z →
    ⁅Z, (⊤ : Subgroup G)⁆ ≠ ⊥ → ∀ K : Subgroup G, K = ⁅Z, (⊤ : Subgroup G)⁆ →
    ∀ (h : G), h ∈ H → ∀ t : KTDatum G D L, t.InH H → t.GenMod K → t.val⁻¹ * h ∈ K →
    ∃ s : KTDatum G D L, s.InH H ∧ s.GenMod ⊥ ∧ s.val = h := by
  refine ⟨0, ?_⟩
  intro D L _ G _ _ g _ H N Z _ hHH hNH hN hZ _ K hK h _ t htH htg htv
  haveI : Z.Normal := hZ.1
  subst hK
  have hZH : Z ≤ H := hZ.2.1.le.trans hNH
  have hcomm : ∀ a ∈ Z, ∀ b ∈ Z, a * b = b * a := by
    intro a ha b hb
    have := Subgroup.commutator_mem_commutator ha (hZH hb)
    rw [hZ.commutator_H_eq_bot hN hNH hHH, Subgroup.mem_bot] at this
    exact (commutatorElement_eq_one_iff_mul_comm.1 this)
  have hΦ : ⁅Z, (⊤ : Subgroup G)⁆ ≤ frattini G :=
    (Subgroup.commutator_le_left Z ⊤).trans (hZ.le_frattini hN)
  -- the direction elements of the first tuple generate `G`
  set y : Fin L → G := dirElt (t.u 0) (t.z 0) with hy
  have hyG : Subgroup.closure (Set.range y) = ⊤ := closure_eq_top_of_sup_le_frattini hΦ (htg 0)
  -- the element to be absorbed
  set W : G := prodFin (fun i => mainProd (t.u i) (t.z i)) with hW
  set E : G := prodFin (fun i => pcomm (t.x i) (t.x' i)) with hE
  have htval : t.val = E * W := rfl
  set k : G := t.val⁻¹ * h with hk
  have hP : W * k * W⁻¹ ∈ ⁅Z, (⊤ : Subgroup G)⁆ := Subgroup.Normal.conj_mem inferInstance k htv W
  obtain ⟨b, hbZ, hb⟩ := exists_prod_pcomm_of_comm Z hcomm y hyG hP
  let a : Fin L → G := fun j => tau (t.u 0) (t.z 0) j * b j * (tau (t.u 0) (t.z 0) j)⁻¹
  have haZ : ∀ j, a j ∈ Z := fun j => Subgroup.Normal.conj_mem inferInstance _ (hbZ j) _
  have hpc : ∀ j, pconj (a j) (tau (t.u 0) (t.z 0) j) = b j := by
    intro j; simp only [a, pconj]; group
  have hmain : mainProd (fun j => a j * t.u 0 j) (t.z 0) = (W * k * W⁻¹) * mainProd (t.u 0) (t.z 0) := by
    rw [mainProd_mul_left, ← hb]
    simp only [hpc]
    rfl
  -- the new datum
  let s : KTDatum G D L := { t with u := Function.update t.u 0 (fun j => a j * t.u 0 j) }
  have hs0 : s.u 0 = fun j => a j * t.u 0 j := by simp [s]
  have hsi : ∀ i, i ≠ 0 → s.u i = t.u i := fun i hi => by simp [s, Function.update_of_ne hi]
  refine ⟨s, ?_, ?_, ?_⟩
  · refine ⟨htH.1, htH.2.1, fun i j => ?_⟩
    by_cases hi : i = 0
    · subst hi
      rw [hs0]
      exact H.mul_mem (hZH (haZ j)) (htH.2.2 0 j)
    · rw [hsi i hi]; exact htH.2.2 i j
  · intro i
    by_cases hi : i = 0
    · subst hi
      rw [sup_bot_eq]
      apply closure_eq_top_of_sup_le_frattini hΦ
      -- work in the quotient by `K`
      let f := QuotientGroup.mk' (⁅Z, (⊤ : Subgroup G)⁆)
      have hcentral : ∀ j (x : G ⧸ ⁅Z, (⊤ : Subgroup G)⁆), f (a j) * x = x * f (a j) := by
        intro j x
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
        show (QuotientGroup.mk (a j * x) : G ⧸ ⁅Z, (⊤ : Subgroup G)⁆) = QuotientGroup.mk (x * a j)
        rw [QuotientGroup.eq]
        have := pcomm_mem_commutator (haZ j) x
        have e : (a j * x)⁻¹ * (x * a j) = (pcomm (a j) x)⁻¹ := by unfold pcomm; group
        rw [e]; exact Subgroup.inv_mem _ this
      have hdir : ∀ j, f (dirElt (s.u 0) (s.z 0) j) = f (y j) := by
        intro j
        rw [hs0, dirElt_map, hy]
        simp only [dirElt_map]
        have : (f ∘ fun j => a j * t.u 0 j) = fun j => f (a j) * (f ∘ t.u 0) j := by
          funext j; simp
        rw [this]
        exact dirElt_mul_central (a := fun j => f (a j)) (fun j x => hcentral j x) _ _ _
      have hmap : Subgroup.map f (Subgroup.closure (Set.range (dirElt (s.u 0) (s.z 0)))) =
          Subgroup.map f (Subgroup.closure (Set.range y)) := by
        rw [MonoidHom.map_closure, MonoidHom.map_closure, ← Set.range_comp, ← Set.range_comp]
        congr 2
        funext j
        exact hdir j
      have hker : ∀ S : Subgroup G, S ⊔ ⁅Z, (⊤ : Subgroup G)⁆ = Subgroup.comap f (Subgroup.map f S) := by
        intro S
        rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk']
      rw [hker, hmap, ← hker]
      exact htg 0
    · rw [hsi i hi, sup_bot_eq]
      exact closure_eq_top_of_sup_le_frattini hΦ (htg i)
  · have hsval : s.val = E * (((W * k * W⁻¹) * mainProd (t.u 0) (t.z 0)) *
        (mainProd (t.u 1) (t.z 1) * mainProd (t.u 2) (t.z 2))) := by
      have hs : prodFin (fun i => mainProd (s.u i) (t.z i)) =
          mainProd (s.u 0) (t.z 0) * (mainProd (s.u 1) (t.z 1) * mainProd (s.u 2) (t.z 2)) := by
        simp [prodFin, List.ofFn_succ, mul_assoc]
      show E * prodFin (fun i => mainProd (s.u i) (t.z i)) = _
      rw [hs, hs0, hsi 1 (by decide), hsi 2 (by decide), hmain]
    have hWdef : W = mainProd (t.u 0) (t.z 0) * (mainProd (t.u 1) (t.z 1) * mainProd (t.u 2) (t.z 2)) := by
      simp [hW, prodFin, List.ofFn_succ, mul_assoc]
    rw [hsval, mul_assoc, ← hWdef]
    -- E * (W k W⁻¹ * W) = E * W * k
    have : t.val * k = h := by simp [hk]
    rw [← this, htval]
    group

end NikolovSegal.KeyThm
