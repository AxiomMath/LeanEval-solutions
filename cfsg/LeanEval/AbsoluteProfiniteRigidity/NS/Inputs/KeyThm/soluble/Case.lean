module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.QMN
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.Lift
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.Soluble

/-! # Proof of the soluble case of KT* — node `kt-soluble` (helper file) -/

public section

namespace NikolovSegal.KeyThm

universe u

variable {G : Type u} [Group G]

theorem pcomm_conj_conj (M a b : G) : pcomm (M * a * M⁻¹) (M * b * M⁻¹) = M * pcomm a b * M⁻¹ := by
  simp [pcomm, mul_assoc]

theorem prodFin_conj {n : ℕ} (M : G) (f : Fin n → G) :
    prodFin (fun j => M * f j * M⁻¹) = M * prodFin f * M⁻¹ := by
  have := map_list_prod (MulAut.conj M).toMonoidHom (List.ofFn f)
  simpa [prodFin, List.map_ofFn, Function.comp_def, mul_assoc] using this.symm

/-- Generation modulo a normal subgroup only depends on the images in the quotient. -/
theorem closure_sup_eq_top_iff {ι : Type*} (N : Subgroup G) [N.Normal] (y : ι → G) :
    Subgroup.closure (Set.range y) ⊔ N = ⊤ ↔
      Subgroup.closure (Set.range fun i => (y i : G ⧸ N)) = ⊤ := by
  have hmap : Subgroup.map (QuotientGroup.mk' N) (Subgroup.closure (Set.range y)) =
      Subgroup.closure (Set.range fun i => (y i : G ⧸ N)) := by
    rw [MonoidHom.map_closure, ← Set.range_comp]; rfl
  rw [← hmap]
  constructor
  · intro h
    have h1 := congrArg (Subgroup.map (QuotientGroup.mk' N)) h
    have hb : Subgroup.map (QuotientGroup.mk' N) N = ⊥ :=
      (Subgroup.map_eq_bot_iff _).2 (by rw [QuotientGroup.ker_mk'])
    rw [Subgroup.map_sup, Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N),
      hb, sup_bot_eq] at h1
    exact h1
  · intro h
    have := Subgroup.comap_map_eq (QuotientGroup.mk' N) (Subgroup.closure (Set.range y))
    rw [h, Subgroup.comap_top, QuotientGroup.ker_mk'] at this
    exact this.symm

theorem closure_sup_conj {A K : Subgroup G} [K.Normal] (M : G) (h : A ⊔ K = ⊤) :
    A.map (MulAut.conj M).toMonoidHom ⊔ K = ⊤ := by
  have h1 := Subgroup.map_sup A K (MulAut.conj M).toMonoidHom
  rw [h, Subgroup.map_top_of_surjective _ (MulAut.conj M).surjective] at h1
  rw [eq_top_iff, h1]
  refine sup_le_sup_left ?_ _
  rintro _ ⟨k, hk, rfl⟩
  simpa [MulAut.conj_apply] using Subgroup.Normal.conj_mem inferInstance k hk M

theorem case_soluble_proof (d : ℕ) : ∃ c : ℕ, ∀ (D L : ℕ), c ≤ L → ∀ (G : Type u) [Group G] [Finite G] (g : Fin d → G), Subgroup.closure (Set.range g) = ⊤ →
    ∀ (H N Z : Subgroup G) [H.Normal], ⁅H, (⊤ : Subgroup G)⁆ = H → N ≤ H → IsQMN N → IsZOf N Z →
    ⁅Z, (⊤ : Subgroup G)⁆ = ⊥ → ⁅N, N⁆ ≠ ⊥ → ⁅N, N⁆ ≤ Z → ∀ K : Subgroup G, K = ⁅N, N⁆ →
    ∀ (h : G), h ∈ H → ∀ t : KTDatum G D L, t.InH H → t.GenMod K → t.val⁻¹ * h ∈ K →
    ∃ s : KTDatum G D L, s.InH H ∧ s.GenMod ⊥ ∧ s.val = h := by
  obtain ⟨c0, hc0⟩ := exists_zeroChange_lift.{u} d
  refine ⟨max c0 (d + 2), ?_⟩
  intro D L hL G _ _ g hg H N Z _ hH hNH hN hZ hZc hN' hN'Z K hK h hhH t htH htg hκ
  subst hK
  have hNn : N.Normal := hN.1
  have hcent : ∀ w ∈ ⁅N, N⁆, ∀ x : G, w * x = x * w := by
    intro w hw x
    have h1 : Z ≤ Subgroup.centralizer (⊤ : Subgroup G) :=
      Subgroup.commutator_eq_bot_iff_le_centralizer.1 hZc
    exact (Subgroup.mem_centralizer_iff.1 (h1 (hN'Z hw)) x (Subgroup.mem_top x)).symm
  -- the products of the three main tuples and the conjugators
  set m : Fin 3 → G := fun i => mainProd (t.u i) (t.z i) with hm
  set M : Fin 3 → G := ![1, m 0, m 0 * m 1] with hM
  set x : Fin 3 → Fin L → G := fun i j => M i * dirElt (t.u i) (t.z i) j * (M i)⁻¹ with hxdef
  have hx : ∀ i, Subgroup.closure (Set.range (x i)) ⊔ ⁅N, N⁆ = ⊤ := by
    intro i
    have h1 := closure_sup_conj (K := ⁅N, N⁆) (M i) (htg i)
    have h2 : Subgroup.map (MulAut.conj (M i)).toMonoidHom
        (Subgroup.closure (Set.range (dirElt (t.u i) (t.z i)))) =
        Subgroup.closure (Set.range (x i)) := by
      rw [MonoidHom.map_closure, ← Set.range_comp]
      congr 2
    rwa [h2] at h1
  obtain ⟨a', ha'⟩ := prop71 g hg (m := L) (by omega) N Z hN hZ hZc hN' hN'Z x hx
    (t.val⁻¹ * h) hκ
  set R : Fin 3 → G := fun i => prodFin fun j => pcomm (a' i j : G) (x i j) with hR
  -- perturbation of the `u`'s
  have hpert : ∀ i, ∃ a : Fin L → G, (∀ j, a j ∈ N) ∧
      mainProd (fun j => a j * t.u i j) (t.z i) = (M i)⁻¹ * R i * M i * m i := by
    intro i
    refine ⟨fun j => (tau (t.u i) (t.z i) j * (M i)⁻¹) * (a' i j : G) *
      (tau (t.u i) (t.z i) j * (M i)⁻¹)⁻¹, fun j => ?_, ?_⟩
    · exact hNn.conj_mem _ (a' i j).2 _
    · rw [mainProd_mul_left]
      have : (prodFin fun j => pcomm (pconj ((tau (t.u i) (t.z i) j * (M i)⁻¹) * (a' i j : G) *
          (tau (t.u i) (t.z i) j * (M i)⁻¹)⁻¹) (tau (t.u i) (t.z i) j)) (dirElt (t.u i) (t.z i) j)) =
          (M i)⁻¹ * R i * M i := by
        have e : ∀ j, pcomm (pconj ((tau (t.u i) (t.z i) j * (M i)⁻¹) * (a' i j : G) *
            (tau (t.u i) (t.z i) j * (M i)⁻¹)⁻¹) (tau (t.u i) (t.z i) j)) (dirElt (t.u i) (t.z i) j)
            = (M i)⁻¹ * pcomm (a' i j : G) (x i j) * M i := by
          intro j
          have := pcomm_conj_conj (M i)⁻¹ (a' i j : G) (x i j)
          simp only [inv_inv] at this
          rw [← this]
          congr 1
          · simp [pconj, mul_assoc]
          · simp [hxdef, mul_assoc]
        simp only [e]
        have := prodFin_conj (M i)⁻¹ (fun j => pcomm (a' i j : G) (x i j))
        simpa [hR, inv_inv] using this
      rw [this]
  choose a haN haP using hpert
  -- the value
  have hval : (⟨t.x, t.x', fun i j => a i j * t.u i j, t.z⟩ : KTDatum G D L).val = h := by
    have e1 : (t.val) = (prodFin fun i => pcomm (t.x i) (t.x' i)) * (m 0 * (m 1 * (m 2 * 1))) := by
      simp [KTDatum.val, prodFin, List.ofFn_succ, hm]
    have e2 : (⟨t.x, t.x', fun i j => a i j * t.u i j, t.z⟩ : KTDatum G D L).val =
        (prodFin fun i => pcomm (t.x i) (t.x' i)) *
          (((M 0)⁻¹ * R 0 * M 0 * m 0) * (((M 1)⁻¹ * R 1 * M 1 * m 1) *
            (((M 2)⁻¹ * R 2 * M 2 * m 2) * 1))) := by
      simp only [KTDatum.val, prodFin, List.ofFn_succ]
      simp [haP]
    have e3 : t.val⁻¹ * h = R 0 * (R 1 * (R 2 * 1)) := by
      rw [ha']; simp [prodFin, List.ofFn_succ, hR]
    have hκ' : R 0 * (R 1 * (R 2 * 1)) ∈ ⁅N, N⁆ := by rw [← e3]; exact hκ
    have hh : h = (prodFin fun i => pcomm (t.x i) (t.x' i)) * (R 0 * (R 1 * (R 2 * 1))) *
        (m 0 * (m 1 * (m 2 * 1))) := by
      have : h = t.val * (t.val⁻¹ * h) := by simp
      rw [this, e3, e1, mul_assoc, ← hcent _ hκ' (m 0 * (m 1 * (m 2 * 1))), ← mul_assoc]
    rw [e2, hh]
    simp [hM]
    group
  -- generation modulo `N` survives the perturbation
  have hN'N : ⁅N, N⁆ ≤ N := Subgroup.commutator_le_left N N
  have hgen : ∀ i, Subgroup.closure (Set.range (dirElt (fun j => a i j * t.u i j) (t.z i))) ⊔ N = ⊤ := by
    intro i
    have h0 : Subgroup.closure (Set.range (dirElt (t.u i) (t.z i))) ⊔ N = ⊤ :=
      eq_top_iff.2 ((htg i).ge.trans (sup_le_sup_left hN'N _))
    rw [closure_sup_eq_top_iff] at h0 ⊢
    have hfun : (fun j => ((dirElt (fun j => a i j * t.u i j) (t.z i) j : G) : G ⧸ N)) =
        fun j => ((dirElt (t.u i) (t.z i) j : G) : G ⧸ N) := by
      funext j
      rw [← QuotientGroup.mk'_apply, ← QuotientGroup.mk'_apply, dirElt_map, dirElt_map]
      have : (QuotientGroup.mk' N) ∘ (fun j => a i j * t.u i j) = (QuotientGroup.mk' N) ∘ t.u i := by
        funext l
        simp [(QuotientGroup.eq_one_iff _).2 (haN i l)]
      rw [this]
    rwa [hfun]
  have hz : ∀ i, ∃ b : Fin L → N, mainProd (fun j => a i j * t.u i j) (fun j => t.z i j * b j) =
        mainProd (fun j => a i j * t.u i j) (t.z i) ∧
      Subgroup.closure (Set.range (dirElt (fun j => a i j * t.u i j) fun j => t.z i j * b j)) = ⊤ :=
    fun i => hc0 L ((le_max_left _ _).trans hL) G g hg N Z hN hZ hZc hN' hN'Z _ _ (hgen i)
  choose b hb1 hb2 using hz
  refine ⟨⟨t.x, t.x', fun i j => a i j * t.u i j, fun i j => t.z i j * b i j⟩, ⟨htH.1, htH.2.1, ?_⟩,
    fun i => ?_, ?_⟩
  · intro i j
    exact H.mul_mem (hNH (haN i j)) (htH.2.2 i j)
  · simpa using hb2 i
  · rw [← hval]
    simp only [KTDatum.val, hb1]

end NikolovSegal.KeyThm
