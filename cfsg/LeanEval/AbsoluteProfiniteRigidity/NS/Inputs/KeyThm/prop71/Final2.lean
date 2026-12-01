module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.prop71.Even

/-! # The case `p = 2` of `prop71` -/

public section

namespace NikolovSegal.KeyThm.Prop71

universe u

variable {G : Type u} [Group G]

theorem finish_calc (a νt νl κ τ : G) (ht : ∀ g, g * νt = νt * g)
    (hτ : τ = νl⁻¹ * νt⁻¹ * (a * a)⁻¹ * κ) : (a * νt) * (a * νl) * τ = κ := by
  have e : νt * a = a * νt := (ht a).symm
  rw [hτ]
  calc a * νt * (a * νl) * (νl⁻¹ * νt⁻¹ * (a * a)⁻¹ * κ)
      = a * (νt * a) * νt⁻¹ * (a * a)⁻¹ * κ := by group
    _ = κ := by rw [e]; group

theorem three_reorder_gen_2 {M : Type*} [Group M] (q : Fin 3 → M) :
    q 0 * q 1 * q 2 = q 0 * q 1 * q 2 := rfl

theorem three_reorder0 {M : Type*} [Group M] (q : Fin 3 → M) (h : ∀ g, g * q 0 = q 0 * g) :
    q 0 * q 1 * q 2 = q 1 * q 2 * q 0 := by
  rw [mul_assoc, ← h (q 1 * q 2)]

theorem three_reorder1 {M : Type*} [Group M] (q : Fin 3 → M) (h : ∀ g, g * q 1 = q 1 * g) :
    q 0 * q 1 * q 2 = q 0 * q 2 * q 1 := by
  rw [mul_assoc, ← h (q 2), ← mul_assoc]

section EvenMain

variable (N Z : Subgroup G) [SolCtx N Z]

theorem sq_mem_Z (hpM : ∀ y : MQ N Z, 2 • y = 0) (a : N) : (a : G) ^ 2 ∈ Z := by
  have h1 : qMQ N Z a + qMQ N Z a = 0 := by rw [← two_nsmul]; exact hpM _
  rw [← qMQ_mul, qMQ_eq_zero_iff] at h1
  simpa [pow_two] using h1

theorem prop71_even [Finite G] (hNG : ⁅N, (⊤ : Subgroup G)⁆ = N)
    (K : KLine' 2 G (MQ N Z) (NC N Z) (omegaMQ N Z)) (hpM : ∀ y : MQ N Z, 2 • y = 0)
    {m : ℕ} (x : Fin 3 → Fin m → G)
    (hx : ∀ i, Subgroup.closure (Set.range (x i)) ⊔ ⁅N, N⁆ = ⊤) (κ : G) (hκ : κ ∈ ⁅N, N⁆) :
    ∃ a : Fin 3 → Fin m → N,
      κ = prodFin fun i => prodFin fun j => pcomm (a i j : G) (x i j) := by
  classical
  have hcen := SolCtx.comm_center N Z
  obtain ⟨u, v, huv⟩ := K.Θ_ne
  obtain ⟨c₀, rfl⟩ := qMQ_surj N Z u
  obtain ⟨n, rfl⟩ := qMQ_surj N Z v
  choose E hE using fun i => tuple_param N Z K (x i) (hx i) c₀ n
  have hexp := exponent_NC N Z hpM
  obtain ⟨κ', hκ'⟩ := K.γ_surj (tN N Z κ)
  have hone : ∀ i, prodFin (fun j => pcomm (((1 : N) : G)) (x i j)) = 1 := by
    intro i; simp [prodFin, pcomm_one_left]
  rcases solve_even huv E with hall | ⟨H, hPig, hsurj⟩
  · obtain ⟨s, hs⟩ := hall κ'
    choose a hmem ht using fun i => hE i (s i)
    refine ⟨a, ?_⟩
    simp only [prodFin_three]
    apply tN_inj N Z hκ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (hmem 0) (hmem 1)) (hmem 2))
    rw [tN_mul N Z (Subgroup.mul_mem _ (hmem 0) (hmem 1)) (hmem 2), tN_mul N Z (hmem 0) (hmem 1),
      ht 0, ht 1, ht 2, ← map_add, ← map_add, ← hκ']
    congr 1
    rw [← hs]; simp [Fin.sum_univ_three]
  · set Ht : AddSubgroup (NC N Z) := H.map K.γ with hHt
    by_cases hκH : tN N Z κ ∈ Ht
    · obtain ⟨h, hh, hγh⟩ := hκH
      obtain ⟨s, hs⟩ := hsurj 0 h hh
      obtain ⟨a₀, hm₀, ht₀⟩ := hE 0 s
      refine ⟨![a₀, fun _ => 1, fun _ => 1], ?_⟩
      rw [prodFin_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      rw [hone 1, hone 2, mul_one, mul_one]
      apply tN_inj N Z hκ hm₀
      rw [ht₀, hs, hγh]
    · have hsq : ∀ a ∈ N, a ^ 2 ∈ ⁅N, N⁆ :=
        sq_mem_commutator N Z hNG (fun a ha => sq_mem_Z N Z hpM ⟨a, ha⟩)
      have hexa : ∃ a ∈ N, tN N Z (a ^ 2) ∉ Ht := by
        by_contra hcon
        push Not at hcon
        apply hκH
        have hall : ∀ y y' : MQ N Z, omegaMQ N Z y y' ∈ Ht := by
          intro y y'
          obtain ⟨a, rfl⟩ := qMQ_surj N Z y
          obtain ⟨b, rfl⟩ := qMQ_surj N Z y'
          rw [omegaMQ_q, ← tN_pcomm, pcomm_eq_sq]
          have hab : (a : G) * (b : G)⁻¹ ∈ N := N.mul_mem a.2 (N.inv_mem b.2)
          rw [tN_mul N Z (Subgroup.mul_mem _ (Subgroup.inv_mem _ (hsq a a.2)) (hsq _ hab))
            (hsq b b.2), tN_mul N Z (Subgroup.inv_mem _ (hsq a a.2)) (hsq _ hab),
            tN_inv N Z (hsq a a.2)]
          exact Ht.add_mem (Ht.add_mem (Ht.neg_mem (hcon a a.2)) (hcon _ hab)) (hcon b b.2)
        have htop : Ht = ⊤ := by
          rw [eq_top_iff, ← omega_span N Z]
          refine (AddSubgroup.closure_le Ht).mpr ?_
          rintro _ ⟨⟨y, y'⟩, rfl⟩
          exact hall y y'
        rw [htop]; trivial
      obtain ⟨a, ha, hat⟩ := hexa
      choose b ν hν hb using fun i => exists_vec_mod N Z hNG (x i) (hx i) a ha
      choose μ hμ using fun i => K.γ_surj (tN N Z (ν i))
      obtain ⟨α, hα⟩ := K.γ_surj (tN N Z (a ^ 2))
      have hκα : κ' - α ∈ H := by
        rcases hPig κ' α 0 with h | h | h
        · exact h
        · exfalso; apply hat; exact ⟨α, by simpa using h, hα⟩
        · exfalso; apply hκH; exact ⟨κ', by simpa using h, hκ'⟩
      have key : ∀ (t l j : Fin 3), t ≠ l → j ≠ t → j ≠ l →
          (∀ q : Fin 3 → G, (∀ g, g * q j = q j * g) → q 0 * q 1 * q 2 = q t * q l * q j) →
          μ t - μ l ∈ H →
          ∃ a' : Fin 3 → Fin m → N,
            κ = prodFin fun i => prodFin fun j' => pcomm (a' i j' : G) (x i j') := by
        intro t l j htl hjt hjl hreorder hμtl
        have hh₀ : (κ' - α) - (μ t - μ l) ∈ H := H.sub_mem hκα hμtl
        obtain ⟨s, hs⟩ := hsurj j _ hh₀
        obtain ⟨cj, hcjm, hcjt⟩ := hE j s
        let τ : G := (ν l)⁻¹ * (ν t)⁻¹ * (a * a)⁻¹ * κ
        have ha2 : a * a ∈ ⁅N, N⁆ := by rw [← pow_two]; exact hsq a ha
        have hτm : τ ∈ ⁅N, N⁆ :=
          Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
            (Subgroup.inv_mem _ (hν l)) (Subgroup.inv_mem _ (hν t)))
            (Subgroup.inv_mem _ ha2)) hκ
        have hPτ : prodFin (fun j' => pcomm (cj j' : G) (x j j')) = τ := by
          apply tN_inj N Z hcjm hτm
          rw [hcjt, hs]
          simp only [map_sub]
          rw [hκ', hα, hμ, hμ]
          have e1 : tN N Z τ = - tN N Z (ν l) - tN N Z (ν t) - tN N Z (a ^ 2) + tN N Z κ := by
            have m1 := Subgroup.inv_mem _ (hν l)
            have m2 := Subgroup.inv_mem _ (hν t)
            have m3 := Subgroup.inv_mem _ ha2
            show tN N Z ((ν l)⁻¹ * (ν t)⁻¹ * (a * a)⁻¹ * κ) = _
            rw [tN_mul N Z (Subgroup.mul_mem _ (Subgroup.mul_mem _ m1 m2) m3) hκ,
              tN_mul N Z (Subgroup.mul_mem _ m1 m2) m3, tN_mul N Z m1 m2, tN_inv N Z (hν l),
              tN_inv N Z (hν t), tN_inv N Z ha2, ← pow_two]
            abel
          rw [e1]
          have h2 := hexp (tN N Z (ν l))
          rw [two_nsmul] at h2
          have : - tN N Z (ν l) = tN N Z (ν l) := by
            have := neg_eq_of_add_eq_zero_right h2
            exact this
          rw [this]; abel
        let avec : Fin 3 → Fin m → N := fun i => if i = t then b t else if i = l then b l else cj
        have hqt : prodFin (fun j' => pcomm (avec t j' : G) (x t j')) = a * ν t := by
          simp only [avec, if_true]; exact hb t
        have hql : prodFin (fun j' => pcomm (avec l j' : G) (x l j')) = a * ν l := by
          simp only [avec, if_neg htl.symm, if_true]; exact hb l
        have hqj : prodFin (fun j' => pcomm (avec j j' : G) (x j j')) = τ := by
          simp only [avec, if_neg hjt, if_neg hjl]; exact hPτ
        refine ⟨avec, ?_⟩
        rw [prodFin_three]
        have hc : ∀ g, g * prodFin (fun j' => pcomm (avec j j' : G) (x j j')) =
            prodFin (fun j' => pcomm (avec j j' : G) (x j j')) * g := by
          intro g
          rw [hqj]
          exact Subgroup.mem_center_iff.mp (hcen hτm) g
        have := hreorder (fun i => prodFin (fun j' => pcomm (avec i j' : G) (x i j'))) hc
        beta_reduce at this
        rw [this, hqt, hql, hqj]
        exact (finish_calc a (ν t) (ν l) κ τ
          (fun g => Subgroup.mem_center_iff.mp (hcen (hν t)) g) rfl).symm
      rcases hPig (μ 0) (μ 1) (μ 2) with h | h | h
      · exact key 0 1 2 (by decide) (by decide) (by decide)
          (fun q hq => three_reorder_gen_2 q) h
      · exact key 1 2 0 (by decide) (by decide) (by decide)
          (fun q hq => (three_reorder0 q hq)) h
      · exact key 0 2 1 (by decide) (by decide) (by decide)
          (fun q hq => (three_reorder1 q hq)) h

end EvenMain

end NikolovSegal.KeyThm.Prop71
