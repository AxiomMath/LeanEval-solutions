module

public import LeanEval.FiveTransitive.KRadLie4

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps

attribute [local instance] commutatorElement

namespace KRadData

variable {τ : Tag} {KD : KRadData τ} {F : Type} [Field F] [Fintype F]

theorem hirr_K (A : Subgroup (KD.K0 F))
    (hZ : Subgroup.closure (Set.range (KD.hrK (F := F)).z) ≤ A) (hAE : A ≤ (KD.hrK (F := F)).E)
    (hA : A.Normal) :
    A = Subgroup.closure (Set.range (KD.hrK (F := F)).z) ∨ A = (KD.hrK (F := F)).E := by
  classical
  haveI : Finite (adjointGroup τ F) := by
    haveI : Finite (Module.End F (RootModule τ F)) := Module.finite_of_finite F
    infer_instance
  rw [hrK_Z_eq] at hZ ⊢
  refine (conjData (KD := KD) (F := F)).dichotomy (card_hrK_E KD) (fun a i => Nc_ne_zero a i)
    KD.hn2 ?_ ?_ ?_ A hZ hAE (fun a s g hg => hA.conj_mem g hg _)
  · intro a i i' j h h'
    have e := (nbr_some_iff.1 h).symm.trans (nbr_some_iff.1 h')
    exact KD.D.rad_injective (add_right_cancel e)
  · intro i j hij
    obtain ⟨a, h1, h2⟩ := KD.sep i j hij
    exact ⟨a, nbr_isSome_iff.2 h1, nbr_none_iff.2 h2⟩
  · intro i i'
    induction KD.conn i i' with
    | refl => exact .refl
    | tail _ h ih =>
      obtain ⟨a, h⟩ := h
      exact ih.tail ⟨a, nbr_some_iff.2 h⟩

/-- The subgroup `C'` : a normal subgroup of `K` seen inside the adjoint group. -/
theorem C'_conj {C : Subgroup (KD.K0 F)} (hC : C.Normal) {k x : adjointGroup τ F}
    (hk : k ∈ KD.K0 F) (hx : x ∈ C.map (KD.K0 F).subtype) :
    k * x * k⁻¹ ∈ C.map (KD.K0 F).subtype := by
  obtain ⟨c, hc, rfl⟩ := hx
  exact ⟨⟨k, hk⟩ * c * ⟨k, hk⟩⁻¹, hC.conj_mem c hc _, rfl⟩

theorem hL_K (K' : Subgroup (KD.K0 F)) (hE : (KD.hrK (F := F)).E ≤ K') (hK' : K' ≠ ⊤) :
    Fintype.card F ^ (KD.D'.n / 2 + 1) ≤ K'.index := by
  classical
  haveI : Finite (adjointGroup τ F) := by
    haveI : Finite (Module.End F (RootModule τ F)) := Module.finite_of_finite F
    infer_instance
  let incl : Levi τ KD.D'.k F →* KD.K0 F := Subgroup.inclusion (L0_le_K0 (KD := KD) (F := F))
  letI : MulAction (Levi τ KD.D'.k F) (KD.K0 F ⧸ K') := MulAction.compHom _ incl
  have hfaithZ : ∀ c : F, (∀ y : KD.K0 F ⧸ K', KD.D'.zL F (Multiplicative.ofAdd c) • y = y) →
      c = 0 := by
    intro c hc
    by_contra hc0
    set C := K'.normalCore with hCdef
    have hCn : C.Normal := Subgroup.normalCore_normal K'
    set C' := C.map (KD.K0 F).subtype with hC'def
    -- `zL c` lies in the normal core
    have hzc : rpx τ F KD.D'.rho c ∈ C' := by
      set g : KD.K0 F := incl (KD.D'.zL F (Multiplicative.ofAdd c)) with hg
      have hzinv : g⁻¹ ∈ C := by
        change ∀ b : KD.K0 F, b * g⁻¹ * b⁻¹ ∈ K'
        intro b
        have h := hc ((b⁻¹ : KD.K0 F) : KD.K0 F ⧸ K')
        change ((g * b⁻¹ : KD.K0 F) : KD.K0 F ⧸ K') = ((b⁻¹ : KD.K0 F) : KD.K0 F ⧸ K') at h
        rw [QuotientGroup.eq] at h
        have e : (g * b⁻¹)⁻¹ * b⁻¹ = b * g⁻¹ * b⁻¹ := by group
        rwa [e] at h
      have hz : g ∈ C := by simpa using C.inv_mem hzinv
      exact ⟨g, hz, rfl⟩
    have hstep1 : ∀ d : F, rpx τ F KD.D'.rho d ∈ C' := by
      intro d
      by_cases hd : d = 0
      · subst hd; rw [rpx_zero]; exact C'.one_mem
      · let lam : Fˣ := Units.mk0 (d / c) (div_ne_zero hd hc0)
        obtain ⟨t, ht⟩ := KD.D'.torus_conj_zL (F := F) lam
        have ht' := C'_conj hCn (k := (t : adjointGroup τ F)) (L0_le_K0 t.2) hzc
        have e : (t : adjointGroup τ F) * rpx τ F KD.D'.rho c * (t : adjointGroup τ F)⁻¹ =
            rpx τ F KD.D'.rho ((lam : F) * c) := congrArg Subtype.val (ht c)
        have hlc : (lam : F) * c = d := by
          change d / c * c = d
          field_simp
        rw [e, hlc] at ht'
        exact ht'
    have hstep2 : ∀ m : ℕ, ∀ a : Fin KD.N, a.val < m → ∀ d : F, rpx τ F (KD.lev a) d ∈ C' := by
      intro m
      induction m with
      | zero => intro a ha; omega
      | succ m ih =>
        intro a ha d
        rcases KD.chain a with h | ⟨j, hj, b, hb, h⟩
        · rw [h]; exact hstep1 d
        · have hbr := ih b (by have := Fin.lt_def.1 hb; omega)
          have hjL : j ≠ KD.D'.k := by rw [KD.hk]; exact hj
          let w : adjointGroup τ F := ⟨weylElt τ F j 1, weylElt_mem_adjointGroup j 1⟩
          have hwL : w ∈ KD.L0 F := weylElt_mem_levi j hjL 1
          obtain ⟨ε, hεε, hform⟩ := weylElt_mul_pinnedX_mul_inv F j (KD.lev_isRoot b)
          have h1 := C'_conj hCn (L0_le_K0 hwL) (hbr (ε * d))
          have e : w * rpx τ F (KD.lev b) (ε * d) * w⁻¹ = rpx τ F (KD.lev a) d := by
            apply Subtype.ext
            change weylElt τ F j 1 * pinnedX τ F (KD.lev b) (ε * d) * (weylElt τ F j 1)⁻¹ = _
            rw [hform, ← mul_assoc, hεε, one_mul, h]
            rfl
          rwa [e] at h1
    have hL : KD.L0 F ≤ C' := by
      rw [L0_eq_closure]
      refine (Subgroup.closure_le _).2 ?_
      rintro g ⟨β, hβ, hk, d, rfl⟩
      obtain ⟨a, ha⟩ := KD.lev_complete β hβ (by rw [← KD.hk]; exact hk)
      rw [← ha]; exact hstep2 (a.val + 1) a (Nat.lt_succ_self _) d
    have hE0 : KD.E0 F ≤ K'.map (KD.K0 F).subtype := by
      refine (Subgroup.closure_le _).2 ?_
      rintro g ⟨α, hα, d, rfl⟩
      rcases hα with rfl | ⟨i, rfl⟩
      · exact ⟨(KD.hrK (F := F)).Zc d, hE (HR.Zc_mem_E _ _), rfl⟩
      · exact ⟨(KD.hrK (F := F)).X i d, hE (HR.X_mem_E _ _ _), rfl⟩
    apply hK'
    rw [eq_top_iff]
    intro k _
    have hL' : KD.L0 F ≤ K'.map (KD.K0 F).subtype :=
      hL.trans (Subgroup.map_mono (Subgroup.normalCore_le K'))
    have hk : (k : adjointGroup τ F) ∈ (K'.map (KD.K0 F).subtype) :=
      (sup_le hE0 hL' : KD.E0 F ⊔ KD.L0 F ≤ _) k.2
    obtain ⟨k', hk', hkk⟩ := hk
    have : k' = k := Subtype.ext hkk
    rwa [this] at hk'
  obtain ⟨y, hy⟩ := KD.D'.orbit_ge (F := F) (Ω := KD.K0 F ⧸ K') hfaithZ
  refine hy.trans ?_
  calc (MulAction.orbit (Levi τ KD.D'.k F) y).ncard ≤ (Set.univ : Set (KD.K0 F ⧸ K')).ncard :=
        Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    _ = K'.index := by rw [Set.ncard_univ]; rfl

end KRadData

end CFSG.Applications.LeanEval.FiveTransitive
