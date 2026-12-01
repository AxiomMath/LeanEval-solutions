module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.fpp.Module

/-! # `fppThm`: the two halves

* `partA`: abelian chief factors, from the case split `N ≰ G₀` / prime order / imprimitive /
  primitive (`Module.lean`).
* `partB`: non-abelian chief factors inside `G₀`, from `primSet_fpp` (`PrimSet.lean`) via the
  choice of a primitive coarsening of the block system (NS12 "Reductions", Remark (ii)). -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u v

theorem partA (hB : NikolovSegal.BoundedGenSimple.{u}) (hδ : KeyThm.QuasisimpleCommWidth.{u}) (r : ℕ) : ∃ R : ℕ, 1 ≤ R ∧
    ∀ (G : Type u) [Group G] [Finite G] (y : Fin r → G), FppHyp y →
      ∀ (N : Subgroup G) [N.Normal], N ≠ ⊥ →
      (∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N) →
      ⁅N, N⁆ = ⊥ → ¬ N ≤ Subgroup.center G → ∃ i, FspC N (y i) R := by
  obtain ⟨R1, h1, hI⟩ := module_imprimitive_fsp.{u} r
  obtain ⟨R2, h2, hP⟩ := module_primitive_fsp.{u} hB hδ r
  refine ⟨max (max R1 R2) (max r 1), le_trans (le_max_right _ _) (le_max_right _ _), ?_⟩
  intro G _ _ y hy N _ hN hmin hab hnc
  have mono : ∀ {R : ℕ} {i}, 1 ≤ R → R ≤ max (max R1 R2) (max r 1) → FspC N (y i) R →
      FspC N (y i) (max (max R1 R2) (max r 1)) := fun hR hR' h => h.mono hR' hR
  by_cases hG0 : N ≤ finG0 G
  · by_cases hdec : ∃ (n : ℕ) (V : Fin n → Subgroup G), 2 ≤ n ∧ IsDecomp N V
    · obtain ⟨n, V, hn, hV⟩ := hdec
      obtain ⟨i, hi⟩ := hI G y hy N hN hmin hab n V hn hV
      exact ⟨i, mono h1 (by omega) hi⟩
    · push Not at hdec
      by_cases hp : (Nat.card N).Prime
      · obtain ⟨i, hi⟩ := module_dim_one y hy N hN hab hnc hp
        exact ⟨i, mono le_rfl (by omega) hi⟩
      · obtain ⟨i, hi⟩ := hP G y hy N hN hmin hab hnc (fun n V hn => hdec n V hn) hp
        exact ⟨i, mono h2 (by omega) hi⟩
  · obtain ⟨i, hi⟩ := partA_not_in_G0 y hy N hN hmin hab hnc hG0
    exact ⟨i, mono (Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 i.pos)) (by omega) hi⟩

/-- **Primitive coarsening** (NS12 "Reductions", Remark (ii)): for *any* transitive `G`-set `Ω` with
at least two points, some `y i` moves a positive proportion of the points.  Proof: choose a maximal
subgroup `H` containing a point stabilizer; `G` acts primitively on the cosets of `H`, whose
fibres in `Ω` all have the same size, and a point of `Ω` over a moved coset is moved. -/
theorem transSet_fpp (r : ℕ) : ∃ R : ℕ, 1 ≤ R ∧
    ∀ (G : Type u) [Group G] [Finite G] (y : Fin r → G) {Ω : Type v} [MulAction G Ω] [Finite Ω]
      [MulAction.IsPretransitive G Ω], 2 ≤ Nat.card Ω → FppHyp y →
      ∃ i, Nat.card Ω ≤ R * Nat.card {ω : Ω // y i • ω ≠ ω} := by
  classical
  obtain ⟨R0, hR0, hP⟩ := primSet_fpp.{u} r
  refine ⟨max R0 1, le_max_right _ _, ?_⟩
  intro G _ _ y Ω _ _ _ h2 hy
  haveI : Nontrivial Ω := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨ω0⟩ := (inferInstance : Nonempty Ω)
  set K := MulAction.stabilizer G ω0 with hK
  have hKtop : K ≠ ⊤ := by
    intro h
    obtain ⟨a, b, hab⟩ := exists_pair_ne Ω
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G ω0 a
    obtain ⟨g', rfl⟩ := MulAction.exists_smul_eq G ω0 b
    have : ∀ g : G, g • ω0 = ω0 := fun g => (h ▸ Subgroup.mem_top g : g ∈ K)
    exact hab (by rw [this g, this g'])
  obtain ⟨H, hHc, hKH⟩ := (eq_top_or_exists_le_coatom K).resolve_left hKtop
  have hc2 : 2 ≤ Nat.card (G ⧸ H) := Subgroup.one_lt_index_of_ne_top hHc.1
  haveI : Nontrivial (G ⧸ H) := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  haveI : MulAction.IsPreprimitive G (G ⧸ H) := by
    rw [← MulAction.isCoatom_stabilizer_iff_preprimitive (G := G) (X := G ⧸ H) ((1 : G) : G ⧸ H),
      MulAction.stabilizer_quotient]
    exact hHc
  -- the projection
  let π : Ω → G ⧸ H := fun ω => ((Classical.choose (MulAction.exists_smul_eq G ω0 ω) : G) : G ⧸ H)
  have hπ : ∀ g : G, π (g • ω0) = (g : G ⧸ H) := by
    intro g
    have hs := Classical.choose_spec (MulAction.exists_smul_eq G ω0 (g • ω0))
    set g' := Classical.choose (MulAction.exists_smul_eq G ω0 (g • ω0))
    show (g' : G ⧸ H) = g
    rw [QuotientGroup.eq]
    apply hKH
    show (g'⁻¹ * g) • ω0 = ω0
    rw [mul_smul, ← hs, inv_smul_smul]
  have hequiv : ∀ (h : G) (ω : Ω), π (h • ω) = h • π ω := by
    intro h ω
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G ω0 ω
    rw [← mul_smul, hπ, hπ]; rfl
  have hsurj : Function.Surjective π := fun p => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
    exact ⟨g • ω0, hπ g⟩
  -- equal fibres
  have hfib : ∀ p q : G ⧸ H, Nat.card {ω // π ω = p} = Nat.card {ω // π ω = q} := by
    intro p q
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G p q
    refine Nat.card_congr ⟨fun ω => ⟨g • ω.1, by rw [hequiv, ω.2, hg]⟩,
      fun ω => ⟨g⁻¹ • ω.1, by rw [hequiv, ω.2, ← hg, inv_smul_smul]⟩, ?_, ?_⟩
    · intro ω; ext; simp
    · intro ω; ext; simp
  set k := Nat.card {ω // π ω = ((1 : G) : G ⧸ H)} with hk
  have hfibk : ∀ p, Nat.card {ω // π ω = p} = k := fun p => hfib p _
  haveI := Fintype.ofFinite (G ⧸ H)
  have hsum : ∀ P : G ⧸ H → Prop, Nat.card (Σ p : {p // P p}, {ω // π ω = p.1}) =
      Nat.card {p // P p} * k := by
    intro P
    haveI := Fintype.ofFinite {p // P p}
    haveI : ∀ p : {p // P p}, Fintype {ω // π ω = p.1} := fun p => Fintype.ofFinite _
    rw [Nat.card_sigma]
    simp only [hfibk]
    rw [Finset.sum_const, smul_eq_mul, Nat.card_eq_fintype_card, Finset.card_univ]
  have hΩ : Nat.card Ω = Nat.card (G ⧸ H) * k := by
    haveI : ∀ p : G ⧸ H, Fintype {ω // π ω = p} := fun p => Fintype.ofFinite _
    rw [Nat.card_congr (Equiv.sigmaFiberEquiv π).symm, Nat.card_sigma]
    simp only [hfibk]
    rw [Finset.sum_const, smul_eq_mul, Nat.card_eq_fintype_card, Finset.card_univ]
  have hmv : ∀ i, Nat.card {p : G ⧸ H // y i • p ≠ p} * k ≤ Nat.card {ω : Ω // y i • ω ≠ ω} := by
    intro i
    rw [← hsum]
    refine Nat.card_le_card_of_injective
      (fun a => ⟨a.2.1, fun h => a.1.2 (by rw [← a.2.2, ← hequiv, h])⟩) ?_
    intro a b hab
    have h1 : a.2.1 = b.2.1 := congrArg Subtype.val hab
    obtain ⟨⟨p, hp⟩, ⟨ω, hω⟩⟩ := a
    obtain ⟨⟨p', hp'⟩, ⟨ω', hω'⟩⟩ := b
    simp only at h1
    subst h1
    have : p = p' := hω.symm.trans hω'
    subst this
    rfl
  have hcase : ∃ i, Nat.card (G ⧸ H) ≤ max R0 1 * Nat.card {p : G ⧸ H // y i • p ≠ p} := by
    by_cases h3 : 3 ≤ Nat.card (G ⧸ H)
    · obtain ⟨i, hi⟩ := hP G y (G ⧸ H) h3 hy
      exact ⟨i, hi.trans (Nat.mul_le_mul_right _ (le_max_left _ _))⟩
    · have hidx : H.index = 2 := by
        have : H.index = Nat.card (G ⧸ H) := rfl
        omega
      haveI := Subgroup.normal_of_index_eq_two hidx
      obtain ⟨i, hi⟩ : ∃ i, y i ∉ H := by
        by_contra hcon
        push Not at hcon
        exact hHc.1 (hy.eq_top_of_le_normal H hcon)
      refine ⟨i, ?_⟩
      have hall : ∀ p : G ⧸ H, y i • p ≠ p := by
        intro p
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
        intro h
        apply hi
        have h' : ((y i * g : G) : G ⧸ H) = (g : G ⧸ H) := h
        rw [QuotientGroup.eq] at h'
        have := Subgroup.Normal.conj_mem inferInstance _ h' g
        simpa [mul_assoc] using this
      have : Nat.card {p : G ⧸ H // y i • p ≠ p} = Nat.card (G ⧸ H) :=
        Nat.card_congr (Equiv.subtypeUnivEquiv hall)
      rw [this]
      exact Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨i, hi⟩ := hcase
  refine ⟨i, ?_⟩
  rw [hΩ]
  calc Nat.card (G ⧸ H) * k ≤ (max R0 1 * Nat.card {p : G ⧸ H // y i • p ≠ p}) * k :=
        Nat.mul_le_mul_right _ hi
    _ = max R0 1 * (Nat.card {p : G ⧸ H // y i • p ≠ p} * k) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (hmv i)

theorem partB (r : ℕ) : ∃ R : ℕ, 1 ≤ R ∧
    ∀ (G : Type u) [Group G] [Finite G] (y : Fin r → G), FppHyp y →
      ∀ (N : Subgroup G) [N.Normal], N ≠ ⊥ →
      (∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N) →
      ¬ IsMulCommutative N → N ≤ finG0 G →
        ∀ (n : ℕ) (T : Fin n → Subgroup G),
        (∀ i, T i ≤ N) → (∀ i, IsSimpleGroup (T i)) → (∀ i, ¬ IsMulCommutative (T i)) →
        (∀ i j, i ≠ j → ∀ a ∈ T i, ∀ b ∈ T j, a * b = b * a) →
        (⨆ i, T i) = N → Nat.card N = ∏ i, Nat.card (T i) →
        (∀ (x : G) (i : Fin n), ∃ j, (T i).map (MulAut.conj x).toMonoidHom = T j) →
        ∀ (b : ℕ) (β : Fin n → Fin b), 2 ≤ b → Function.Surjective β → BlockInvariant T β →
          ∃ i, b ≤ R * movedBlocks T β (y i) := by
  classical
  obtain ⟨R, hR, hA⟩ := transSet_fpp.{u, 0} r
  refine ⟨R, hR, ?_⟩
  intro G _ _ y hy N _ _ hmin _ hNG0 n T hT hsimp hnab hcomm hsup hcard hconj b β hb hβ hβi
  have hinj := factors_injective T hnab hcomm
  choose σ hσ using hconj
  have hσ' : ∀ g i, cjSub g (T i) = T (σ g i) := hσ
  have σ_one : ∀ i, σ 1 i = i := fun i => hinj ((hσ' 1 i).symm.trans (cj_one _))
  have σ_mul : ∀ g h i, σ (g * h) i = σ g (σ h i) := fun g h i =>
    hinj ((hσ' (g * h) i).symm.trans (by rw [← cj_cj, hσ' h i, hσ' g]))
  choose s hs using hβ
  have key : ∀ g i, β (σ g (s (β i))) = β (σ g i) := fun g i =>
    hβi g (s (β i)) i (σ g (s (β i))) (σ g i) (hs _) (hσ g _) (hσ g i)
  let act : G → Fin b → Fin b := fun g c => β (σ g (s c))
  letI inst : MulAction G (Fin b) :=
    { smul := act
      one_smul := fun c => by
        show β (σ 1 (s c)) = c
        rw [σ_one, hs]
      mul_smul := fun g h c => by
        show β (σ (g * h) (s c)) = β (σ g (s (β (σ h (s c)))))
        rw [σ_mul, key] }
  have hact : ∀ g i, g • β i = β (σ g i) := fun g i => key g i
  have hmoved : ∀ g : G, Nat.card {c : Fin b // g • c ≠ c} = movedBlocks T β g := by
    intro g
    refine Nat.card_congr (Equiv.subtypeEquivRight fun c => ⟨fun h => ?_, ?_⟩)
    · exact ⟨s c, σ g (s c), hs c, hσ g _, fun h' => h h'⟩
    · rintro ⟨i, j, rfl, hj, hne⟩ h
      have : j = σ g i := hinj (hj.symm.trans (hσ' g i))
      subst this
      exact hne (by rw [← hact, h])
  -- transitivity on blocks
  haveI : MulAction.IsPretransitive G (Fin b) := by
    let c0 : Fin b := ⟨0, by omega⟩
    have hall : ∀ c : Fin b, ∃ g : G, g • c0 = c := by
      by_contra hcon
      push Not at hcon
      obtain ⟨c1, hc1⟩ := hcon
      let β' : Fin n → Fin 2 := fun i => if β i ∈ MulAction.orbit G c0 then 0 else 1
      have horb : ∀ (g : G) (c : Fin b), g • c ∈ MulAction.orbit G c0 ↔ c ∈ MulAction.orbit G c0 := by
        intro g c
        constructor
        · rintro ⟨h, hh⟩
          change h • c0 = g • c at hh
          refine ⟨g⁻¹ * h, ?_⟩
          show (g⁻¹ * h) • c0 = c
          rw [mul_smul]
          show g⁻¹ • (h • c0) = c
          rw [hh, inv_smul_smul]
        · rintro ⟨h, hh⟩
          change h • c0 = c at hh
          exact ⟨g * h, by show (g * h) • c0 = g • c; rw [mul_smul]; exact congrArg _ hh⟩
      refine false_of_blockStab_eq_top N hmin T hT hnab hcomm hsup β' le_rfl ?_ ?_
      · intro a
        obtain ⟨i0, hi0⟩ := hs c0 |> fun h => (⟨s c0, h⟩ : ∃ i, β i = c0)
        obtain ⟨j1, hj1⟩ := (⟨s c1, hs c1⟩ : ∃ i, β i = c1)
        fin_cases a
        · exact ⟨i0, by simp [β', hi0, MulAction.mem_orbit_self]⟩
        · refine ⟨j1, ?_⟩
          have : c1 ∉ MulAction.orbit G c0 := fun ⟨g, hg⟩ => hc1 g hg
          simp [β', hj1, this]
      · intro g i
        refine ⟨σ g i, hσ' g i, ?_⟩
        have : β (σ g i) = g • β i := (hact g i).symm
        simp only [β', this, horb]
    refine ⟨fun x y => ?_⟩
    obtain ⟨gx, hgx⟩ := hall x
    obtain ⟨gy, hgy⟩ := hall y
    exact ⟨gy * gx⁻¹, by rw [mul_smul, ← hgx, inv_smul_smul, hgy]⟩
  have hcb : Nat.card (Fin b) = b := Nat.card_eq_fintype_card.trans (Fintype.card_fin b)
  obtain ⟨i, hi⟩ := hA G y (Ω := Fin b) (by omega) hy
  exact ⟨i, by rw [← hmoved]; rwa [hcb] at hi⟩

end NikolovSegal.RelComm
