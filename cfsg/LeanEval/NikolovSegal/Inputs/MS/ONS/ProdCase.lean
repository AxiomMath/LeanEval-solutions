module

public import LeanEval.NikolovSegal.Inputs.MS.ONS.Defs

/-!
# O'Nan–Scott-lite: the product case of `onanScott_lite` gives a Cartesian decomposition
-/

@[expose] public section

namespace NikolovSegal.MS.ONS

open NikolovSegal.RelComm

universe u

section Core

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : ι → Type u} [∀ i, Group (M i)]
  {G : Type u} [Group G] {Ω : Type u} [MulAction G Ω]

theorem core_eq_iff (φ : (∀ i, M i) →* G) (α : Ω) (H : ∀ i, Subgroup (M i))
    (hstab : ∀ x, φ x • α = α ↔ ∀ i, x i ∈ H i) (x y : ∀ i, M i) :
    φ x • α = φ y • α ↔ ∀ i, (x i)⁻¹ * y i ∈ H i := by
  have h1 : φ x • α = φ y • α ↔ φ (x⁻¹ * y) • α = α := by
    rw [map_mul, map_inv, mul_smul, inv_smul_eq_iff, eq_comm]
  rw [h1, hstab]
  simp

theorem core_crd_iff (φ : (∀ i, M i) →* G) (α : Ω) (H : ∀ i, Subgroup (M i))
    (hstab : ∀ x, φ x • α = α ↔ ∀ i, x i ∈ H i) (c : ι) (x y : ∀ i, M i) :
    ((x c : M c) : M c ⧸ H c) = (y c : M c ⧸ H c) ↔
      ∃ q ∈ (Pi.evalMonoidHom M c).ker.map φ, q • (φ x • α) = φ y • α := by
  rw [QuotientGroup.eq]
  constructor
  · intro h
    refine ⟨φ (y * (Pi.mulSingle c ((x c)⁻¹ * y c))⁻¹ * x⁻¹), ⟨_, ?_, rfl⟩, ?_⟩
    · simp
    · rw [← mul_smul, ← map_mul]
      have : y * (Pi.mulSingle c ((x c)⁻¹ * y c))⁻¹ * x⁻¹ * x
          = y * (Pi.mulSingle c ((x c)⁻¹ * y c))⁻¹ := by group
      rw [this, map_mul, mul_smul, map_inv]
      have hs : φ (Pi.mulSingle c ((x c)⁻¹ * y c)) • α = α := by
        rw [hstab]
        intro i
        by_cases hi : i = c
        · subst hi; simpa using h
        · simp [Pi.mulSingle_eq_of_ne hi]
      have hs' : (φ (Pi.mulSingle c ((x c)⁻¹ * y c)))⁻¹ • α = α := by
        rw [inv_smul_eq_iff]; exact hs.symm
      rw [hs']
  · rintro ⟨_, ⟨p, hp, rfl⟩, h⟩
    rw [← mul_smul, ← map_mul, core_eq_iff φ α H hstab] at h
    have := h c
    have hp' : p c = 1 := hp
    simpa [hp'] using this

theorem core_bij (φ : (∀ i, M i) →* G) (α : Ω) (H : ∀ i, Subgroup (M i))
    (hsurj : ∀ ω, ∃ x, φ x • α = ω)
    (hstab : ∀ x, φ x • α = α ↔ ∀ i, x i ∈ H i) :
    ∃ Θ : Ω → ∀ i, M i ⧸ H i, Function.Bijective Θ ∧ ∀ c ω ω',
      Θ ω c = Θ ω' c ↔ ∃ q ∈ (Pi.evalMonoidHom M c).ker.map φ, q • ω = ω' := by
  choose s hs using hsurj
  refine ⟨fun ω i => ((s ω i : M i) : M i ⧸ H i), ⟨?_, ?_⟩, ?_⟩
  · intro ω ω' h
    have : ∀ i, (s ω i)⁻¹ * s ω' i ∈ H i := fun i => by
      have := congrFun h i
      exact QuotientGroup.eq.1 this
    rw [← core_eq_iff φ α H hstab, hs, hs] at this
    exact this
  · intro q
    refine ⟨φ (fun i => (q i).out) • α, funext fun i => ?_⟩
    have := (core_eq_iff φ α H hstab (s (φ (fun i => (q i).out) • α)) (fun i => (q i).out)).1
      (by rw [hs]) i
    simp only
    rw [QuotientGroup.eq.2 this]
    exact QuotientGroup.out_eq' (q i)
  · intro c ω ω'
    rw [core_crd_iff φ α H hstab c (s ω) (s ω'), hs, hs]

end Core

theorem card_eq_of_ker {Ω A B : Type*} (κ : Ω → A) (κ' : Ω → B) (hκ : Function.Surjective κ)
    (hκ' : Function.Surjective κ') (σ : Ω ≃ Ω)
    (h : ∀ ω ω', κ ω = κ ω' ↔ κ' (σ ω) = κ' (σ ω')) : Nat.card A = Nat.card B := by
  have h1 : Setoid.ker κ = Setoid.ker (κ' ∘ σ) := Setoid.ext fun a b => h a b
  have h2 : Function.Surjective (κ' ∘ σ) := hκ'.comp σ.surjective
  rw [← Nat.card_congr (Setoid.quotientKerEquivOfSurjective κ hκ),
    ← Nat.card_congr (Setoid.quotientKerEquivOfSurjective (κ' ∘ σ) h2), h1]

section Blocks

variable {G : Type u} [Group G] [Finite G] {m d : ℕ} {N : Subgroup G} {T : Fin m → Subgroup G}
  {β : Fin m → Fin d}

/-- The product of all blocks except `c`. -/
def othBlk (T : Fin m → Subgroup G) (β : Fin m → Fin d) (c : Fin d) : Subgroup G :=
  ⨆ (c' : Fin d) (_ : c' ≠ c), blockGrp T β c'

theorem T_le_blockGrp (i : Fin m) : T i ≤ blockGrp T β (β i) := le_iSup₂_of_le i rfl le_rfl

theorem blockGrp_le (S : ProdSetup N T) (c : Fin d) : blockGrp T β c ≤ N :=
  iSup_le fun i => iSup_le fun _ => S.le i

theorem othBlk_le (S : ProdSetup N T) (c : Fin d) : othBlk T β c ≤ N :=
  iSup_le fun c' => iSup_le fun _ => blockGrp_le S c'

theorem blockGrp_le_othBlk {c c' : Fin d} (h : c' ≠ c) : blockGrp T β c' ≤ othBlk T β c :=
  le_iSup₂_of_le c' h le_rfl

theorem othBlk_eq (c : Fin d) : othBlk T β c = ⨆ (i : Fin m) (_ : β i ≠ c), T i := by
  apply le_antisymm
  · exact iSup_le fun c' => iSup_le fun hc' => iSup_le fun i => iSup_le fun hi =>
      le_iSup₂_of_le i (by rw [hi]; exact hc') le_rfl
  · exact iSup_le fun i => iSup_le fun hi => le_iSup₂_of_le (β i) hi (T_le_blockGrp i)

theorem comm_blockGrp (S : ProdSetup N T) {c c' : Fin d} (h : c ≠ c') :
    ∀ a ∈ blockGrp T β c, ∀ b ∈ blockGrp T β c', a * b = b * a := by
  have h1 : blockGrp T β c ≤ Subgroup.centralizer (blockGrp T β c' : Set G) := by
    refine iSup_le fun i => iSup_le fun hi a ha => ?_
    rw [Subgroup.mem_centralizer_iff]
    intro l hl
    have : ∀ l ∈ blockGrp T β c', a * l = l * a := by
      refine comm_iSup_right (fun j => ⨆ (_ : β j = c'), T j) a (fun j => ?_)
      refine comm_iSup_right (fun _ : β j = c' => T j) a (fun hj b hb => ?_)
      exact S.comm i j (fun e => h (by rw [← hi, ← hj, e])) a ha b hb
    exact (this l hl).symm
  intro a ha b hb
  exact ((Subgroup.mem_centralizer_iff.1 (h1 ha)) b hb).symm

theorem blockGrp_indep (S : ProdSetup N T) : iSupIndep (blockGrp T β) := by
  intro c
  rw [disjoint_iff]
  have h := iSup_inf_iSup_eq_bot T N S.comm S.sup S.card (fun i => β i = c) (fun i => β i ≠ c)
    (fun i h h' => h' h)
  have h2 : (⨆ (j) (_ : j ≠ c), blockGrp T β j) = ⨆ (i) (_ : β i ≠ c), T i := othBlk_eq c
  rw [h2]; exact h

theorem iSup_blockGrp (S : ProdSetup N T) : ⨆ c, blockGrp T β c = N := by
  apply le_antisymm
  · exact iSup_le fun c => blockGrp_le S c
  · rw [← S.sup]; exact iSup_le fun i => le_iSup_of_le (β i) (T_le_blockGrp i)

/-- The multiplication map `∏_c N_c → G`. -/
noncomputable def blockHom (S : ProdSetup N T) : (∀ c, blockGrp T β c) →* G :=
  Subgroup.noncommPiCoprod (H := blockGrp T β) (by
    intro c c' h x y hx hy
    exact comm_blockGrp S h x hx y hy)

theorem blockHom_injective (S : ProdSetup N T) : Function.Injective (blockHom (β := β) S) :=
  Subgroup.injective_noncommPiCoprod_of_iSupIndep (blockGrp_indep S)

theorem blockHom_range (S : ProdSetup N T) : (blockHom (β := β) S).range = N := by
  unfold blockHom
  rw [Subgroup.noncommPiCoprod_range]; exact iSup_blockGrp S

theorem blockHom_mulSingle (S : ProdSetup N T) (c : Fin d) (y : blockGrp T β c) :
    blockHom S (Pi.mulSingle c y) = (y : G) := by
  simp [blockHom]

theorem map_ker_eq (S : ProdSetup N T) (c : Fin d) :
    ((Pi.evalMonoidHom (fun c => ↥(blockGrp T β c)) c).ker).map (blockHom S) = othBlk T β c := by
  apply le_antisymm
  · rintro _ ⟨y, hy, rfl⟩
    have hy' : y c = 1 := hy
    rw [blockHom, Subgroup.noncommPiCoprod_apply]
    refine Subgroup.noncommProd_mem _ _ (fun c' _ => ?_)
    by_cases hc : c' = c
    · subst hc; rw [hy']; exact one_mem _
    · exact blockGrp_le_othBlk hc (y c').2
  · refine iSup_le fun c' => iSup_le fun hc' x hx => ?_
    refine ⟨Pi.mulSingle c' ⟨x, hx⟩, ?_, blockHom_mulSingle S c' ⟨x, hx⟩⟩
    show (Pi.mulSingle c' (⟨x, hx⟩ : blockGrp T β c') : ∀ c, blockGrp T β c) c = 1
    rw [Pi.mulSingle_eq_of_ne hc'.symm]

theorem map_conj_inv {A B : Subgroup G} {g : G} (h : A.map (MulAut.conj g).toMonoidHom = B) :
    B.map (MulAut.conj g⁻¹).toMonoidHom = A := by
  subst h
  ext x
  simp only [Subgroup.mem_map]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; simpa [MulAut.conj_apply, mul_assoc] using ha
  · intro hx; exact ⟨_, ⟨x, hx, rfl⟩, by simp [MulAut.conj_apply, mul_assoc]⟩

theorem map_blockGrp_le (hconj : ∀ (x : G) (i : Fin m),
      ∃ j, (T i).map (MulAut.conj x).toMonoidHom = T j)
    (hβi : BlockInvariant T β) {g : G} {i0 j0 : Fin m}
    (h0 : (T i0).map (MulAut.conj g).toMonoidHom = T j0) :
    (blockGrp T β (β i0)).map (MulAut.conj g).toMonoidHom ≤ blockGrp T β (β j0) := by
  rw [blockGrp, Subgroup.map_iSup]
  refine iSup_le fun i => ?_
  rw [Subgroup.map_iSup]
  refine iSup_le fun hi => ?_
  obtain ⟨j, hj⟩ := hconj g i
  rw [hj]
  exact le_iSup₂_of_le j (hβi g i i0 j j0 hi hj h0) le_rfl

theorem exists_blk_conj (hconj : ∀ (x : G) (i : Fin m),
      ∃ j, (T i).map (MulAut.conj x).toMonoidHom = T j)
    (hβ : Function.Surjective β) (hβi : BlockInvariant T β) (g : G) (c : Fin d) :
    ∃ c', (blockGrp T β c).map (MulAut.conj g).toMonoidHom = blockGrp T β c' := by
  obtain ⟨i0, rfl⟩ := hβ c
  obtain ⟨j0, hj0⟩ := hconj g i0
  refine ⟨β j0, le_antisymm (map_blockGrp_le hconj hβi hj0) ?_⟩
  intro x hx
  have := map_blockGrp_le hconj hβi (map_conj_inv hj0)
  have hy : (MulAut.conj g⁻¹).toMonoidHom x ∈ blockGrp T β (β i0) :=
    this (Subgroup.mem_map_of_mem _ hx)
  exact ⟨_, hy, by simp [MulAut.conj_apply, mul_assoc]⟩

theorem blockGrp_ne_bot (hnab : ∀ i, ¬ IsMulCommutative (T i)) (hβ : Function.Surjective β)
    (c : Fin d) : blockGrp T β c ≠ ⊥ := by
  obtain ⟨i, rfl⟩ := hβ c
  intro h
  exact ne_bot_of_nonab (hnab i) (eq_bot_iff.2 (h ▸ T_le_blockGrp i))

theorem blockGrp_injective (S : ProdSetup N T) (hne : ∀ c, blockGrp T β c ≠ ⊥) :
    Function.Injective (blockGrp T β) := by
  intro c c2 h
  by_contra hc
  have h1 : blockGrp T β c ≤ othBlk T β c := h ▸ blockGrp_le_othBlk (Ne.symm hc)
  exact hne c (le_bot_iff.1 ((blockGrp_indep S c) le_rfl h1))

theorem exists_blk_perm (S : ProdSetup N T) (hne : ∀ c, blockGrp T β c ≠ ⊥)
    (hconj : ∀ (x : G) (i : Fin m), ∃ j, (T i).map (MulAut.conj x).toMonoidHom = T j)
    (hβ : Function.Surjective β) (hβi : BlockInvariant T β) (g : G) :
    ∃ π : Equiv.Perm (Fin d), ∀ c,
      (blockGrp T β c).map (MulAut.conj g).toMonoidHom = blockGrp T β (π c) := by
  choose f hf using exists_blk_conj hconj hβ hβi g
  have hinj : Function.Injective f := by
    intro a b hab
    apply blockGrp_injective S hne
    have h1 := hf a
    have h2 := hf b
    rw [hab, ← h2] at h1
    have := congrArg (Subgroup.map (MulAut.conj g⁻¹).toMonoidHom) h1
    rwa [map_conj_inv rfl, map_conj_inv rfl] at this
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), hf⟩

theorem map_othBlk {g : G} {π : Equiv.Perm (Fin d)}
    (hπ : ∀ c, (blockGrp T β c).map (MulAut.conj g).toMonoidHom = blockGrp T β (π c))
    (c : Fin d) : (othBlk T β c).map (MulAut.conj g).toMonoidHom = othBlk T β (π c) := by
  unfold othBlk
  rw [Subgroup.map_iSup]
  apply le_antisymm
  · refine iSup_le fun c' => ?_
    rw [Subgroup.map_iSup]
    refine iSup_le fun hc' => ?_
    rw [hπ]
    exact blockGrp_le_othBlk (fun e => hc' (π.injective e))
  · refine iSup_le fun c'' => iSup_le fun hc'' => ?_
    refine le_iSup_of_le (π.symm c'') ?_
    rw [Subgroup.map_iSup]
    refine le_iSup_of_le (fun e => hc'' (by rw [← e]; simp)) ?_
    rw [hπ]; simp

theorem exists_blk_trans [N.Normal] (S : ProdSetup N T)
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N)
    (hne : ∀ c, blockGrp T β c ≠ ⊥)
    (hconj : ∀ (x : G) (i : Fin m), ∃ j, (T i).map (MulAut.conj x).toMonoidHom = T j)
    (hβ : Function.Surjective β) (hβi : BlockInvariant T β) (c0 c : Fin d) :
    ∃ g : G, (blockGrp T β c0).map (MulAut.conj g).toMonoidHom = blockGrp T β c := by
  by_contra hcon
  push Not at hcon
  have hle : Subgroup.normalClosure (blockGrp T β c0 : Set G) ≤ othBlk T β c := by
    rw [Subgroup.normalClosure, Subgroup.closure_le]
    intro x hx
    obtain ⟨a, ha, hconjd⟩ := Group.mem_conjugatesOfSet_iff.1 hx
    obtain ⟨k, rfl⟩ := isConj_iff.1 hconjd
    obtain ⟨c', hc'⟩ := exists_blk_conj hconj hβ hβi k c0
    have hc'c : c' ≠ c := fun e => hcon k (hc'.trans (e ▸ rfl))
    have : k * a * k⁻¹ ∈ blockGrp T β c' := by
      rw [← hc']; exact ⟨a, ha, by simp [MulAut.conj_apply]⟩
    exact blockGrp_le_othBlk hc'c this
  have hN : Subgroup.normalClosure (blockGrp T β c0 : Set G) ≤ N :=
    Subgroup.normalClosure_le_normal (blockGrp_le S c0)
  rcases hmin _ inferInstance hN with h | h
  · exact hne c0 (le_bot_iff.1 (h ▸ Subgroup.le_normalClosure))
  · have h1 : blockGrp T β c ≤ othBlk T β c := (blockGrp_le S c).trans (h ▸ hle)
    exact hne c (le_bot_iff.1 ((blockGrp_indep S c) le_rfl h1))

end Blocks

/-- **P3.**  In the product case of `RelComm.onanScott_lite` (blocks `β : Fin m → Fin d`,
`d ≥ 2`, `N_α = ∏_c H_c` with `H_c = N_α ⊓ N_c < N_c`, `N_c = blockGrp T β c`), `Ω` carries a
`G`-invariant Cartesian decomposition with `d` coordinates of a common size `k ≥ 2`.
Proof: `Ω ≃ N ⧸ N_α ≃ ∏_c N_c ⧸ H_c` (transitivity of `N`, `N = ∏_c N_c` internally); `G`
permutes the blocks transitively (`BlockInvariant` + minimality of `N`), so all `|N_c : H_c|`
are equal to some `k ≥ 2`; the `c`-th coordinate partition is the orbit partition of
`∏_{c' ≠ c} N_{c'}`, and `g` maps it to the partition of `π c`, where `g N_c g⁻¹ = N_{π c}`. -/
theorem cart_of_prodCase {G : Type u} [Group G] [Finite G] {Ω : Type u} [MulAction G Ω]
    [Finite Ω] [FaithfulSMul G Ω] [MulAction.IsPreprimitive G Ω] (N : Subgroup G) [N.Normal]
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N)
    (m : ℕ) (T : Fin m → Subgroup G)
    (hT : ∀ i, T i ≤ N) (hsimp : ∀ i, IsSimpleGroup (T i))
    (hnab : ∀ i, ¬ IsMulCommutative (T i))
    (hcomm : ∀ i j, i ≠ j → ∀ a ∈ T i, ∀ b ∈ T j, a * b = b * a)
    (hsup : (⨆ i, T i) = N) (hcard : Nat.card N = ∏ i, Nat.card (T i))
    (hconj : ∀ (x : G) (i : Fin m), ∃ j, (T i).map (MulAut.conj x).toMonoidHom = T j)
    (α : Ω) (d : ℕ) (β : Fin m → Fin d) (hd : 2 ≤ d) (hβ : Function.Surjective β)
    (hβi : BlockInvariant T β)
    (hprod : N ⊓ MulAction.stabilizer G α =
      ⨆ c, (N ⊓ MulAction.stabilizer G α) ⊓ blockGrp T β c)
    (hprop : ∀ c, (N ⊓ MulAction.stabilizer G α) ⊓ blockGrp T β c < blockGrp T β c) :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ e : Ω ≃ (Fin d → Fin k), ∀ g : G, ∃ π : Equiv.Perm (Fin d),
      ∀ ω ω' : Ω, ∀ i, (e ω i = e ω' i ↔ e (g • ω) (π i) = e (g • ω') (π i)) := by
  classical
  have S : ProdSetup N T := ⟨hT, hcomm, hsup, hcard⟩
  have hfaith : ∀ g : G, (∀ ω : Ω, g • ω = ω) → g = 1 := fun g hg =>
    FaithfulSMul.eq_of_smul_eq_smul (α := Ω) (fun ω => by rw [hg ω, one_smul])
  have hd0 : 0 < d := by omega
  have hm : 0 < m := by
    by_contra h0
    obtain ⟨i, _⟩ := hβ ⟨0, hd0⟩
    have := i.2
    omega
  have hN : N ≠ ⊥ := fun h =>
    ne_bot_of_nonab (hnab ⟨0, hm⟩) (eq_bot_iff.2 (h ▸ hT _))
  haveI : MulAction.IsPretransitive N Ω := by
    refine MulAction.IsQuasiPreprimitive.isPretransitive_of_normal (G := G) (X := Ω) (N := N) ?_
    intro hfix
    apply hN
    rw [eq_bot_iff]
    intro n hn
    rw [Subgroup.mem_bot]
    apply hfaith
    intro ω
    have : ω ∈ MulAction.fixedPoints N Ω := hfix ▸ Set.mem_univ ω
    exact (MulAction.mem_fixedPoints.1 this) ⟨n, hn⟩
  have hne : ∀ c, blockGrp T β c ≠ ⊥ := blockGrp_ne_bot hnab hβ
  set φ : (∀ c, blockGrp T β c) →* G := blockHom S with hφ
  set Hs : ∀ c, Subgroup (blockGrp T β c) := fun c =>
    (MulAction.stabilizer G α).comap (blockGrp T β c).subtype with hHs
  have hsurj : ∀ ω, ∃ x, φ x • α = ω := by
    intro ω
    obtain ⟨n, rfl⟩ := MulAction.exists_smul_eq N α ω
    have : (n : G) ∈ φ.range := by rw [hφ, blockHom_range S]; exact n.2
    obtain ⟨x, hx⟩ := this
    exact ⟨x, by rw [hx]; rfl⟩
  have hHle : N ⊓ MulAction.stabilizer G α ≤ (Subgroup.pi Set.univ Hs).map φ := by
    rw [hprod]
    refine iSup_le fun c => ?_
    intro g hg
    have hg1 := Subgroup.mem_inf.1 hg
    have hgs : g ∈ MulAction.stabilizer G α := (Subgroup.mem_inf.1 hg1.1).2
    refine ⟨(Pi.mulSingle c ⟨g, hg1.2⟩ : ∀ c, blockGrp T β c), ?_, blockHom_mulSingle S c _⟩
    refine (Subgroup.mem_pi Set.univ).2 fun i _ => ?_
    by_cases hi : i = c
    · subst hi; rw [Pi.mulSingle_eq_same]; exact hgs
    · rw [Pi.mulSingle_eq_of_ne hi]; exact one_mem _
  have hstab : ∀ x : (∀ c, blockGrp T β c), φ x • α = α ↔ ∀ c, x c ∈ Hs c := by
    intro x
    constructor
    · intro hx
      have hxN : φ x ∈ N := by rw [← blockHom_range S]; exact ⟨x, rfl⟩
      obtain ⟨z, hz, hzx⟩ := hHle ⟨hxN, hx⟩
      have : z = x := blockHom_injective S hzx
      subst this
      exact fun c => (Subgroup.mem_pi Set.univ).1 hz c (Set.mem_univ c)
    · intro hx
      have : φ x ∈ MulAction.stabilizer G α := by
        rw [hφ, blockHom, Subgroup.noncommPiCoprod_apply]
        exact Subgroup.noncommProd_mem _ _ (fun c _ => hx c)
      exact this
  obtain ⟨Θ, hΘb, hΘ⟩ := core_bij φ α Hs hsurj hstab
  have hΘ' : ∀ c ω ω', Θ ω c = Θ ω' c ↔ ∃ q ∈ othBlk T β c, q • ω = ω' := fun c ω ω' => by
    rw [hΘ, hφ, map_ker_eq S c]
  -- invariance
  have hinv : ∀ g : G, ∃ π : Equiv.Perm (Fin d), (∀ c, (blockGrp T β c).map
      (MulAut.conj g).toMonoidHom = blockGrp T β (π c)) ∧ ∀ c ω ω',
      (Θ ω c = Θ ω' c ↔ Θ (g • ω) (π c) = Θ (g • ω') (π c)) := by
    intro g
    obtain ⟨π, hπ⟩ := exists_blk_perm S hne hconj hβ hβi g
    refine ⟨π, hπ, fun c ω ω' => ?_⟩
    have hmap := map_othBlk hπ c
    rw [hΘ', hΘ']
    constructor
    · rintro ⟨q, hq, h⟩
      have h3 : (MulAut.conj g).toMonoidHom q ∈ othBlk T β (π c) := by
        rw [← hmap]; exact Subgroup.mem_map_of_mem _ hq
      refine ⟨g * q * g⁻¹, by simpa [MulAut.conj_apply] using h3, ?_⟩
      rw [mul_smul, mul_smul, inv_smul_smul, h]
    · rintro ⟨q', hq', h⟩
      rw [← hmap] at hq'
      obtain ⟨q, hq, rfl⟩ := hq'
      refine ⟨q, hq, ?_⟩
      have h2 : g • (q • ω) = g • ω' := by
        rw [← h]; simp [MulAut.conj_apply, mul_smul]
      exact MulAction.injective g h2
  -- sizes
  have hsize : ∀ c0 c, Nat.card (↥(blockGrp T β c0) ⧸ Hs c0) =
      Nat.card (↥(blockGrp T β c) ⧸ Hs c) := by
    intro c0 c
    obtain ⟨g, hg⟩ := exists_blk_trans S hmin hne hconj hβ hβi c0 c
    obtain ⟨π, hπ, hπ2⟩ := hinv g
    have hπc : π c0 = c := blockGrp_injective S hne ((hπ c0).symm.trans hg)
    have hsurjc : ∀ c, Function.Surjective (fun ω => Θ ω c) := by
      intro c q
      obtain ⟨ω, hω⟩ := hΘb.2 (Function.update
          (fun i => (QuotientGroup.mk 1 : ↥(blockGrp T β i) ⧸ Hs i)) c q)
      exact ⟨ω, by simp [hω]⟩
    refine card_eq_of_ker (fun ω => Θ ω c0) (fun ω => Θ ω c) (hsurjc c0) (hsurjc c)
      (MulAction.toPerm g) fun ω ω' => ?_
    have := hπ2 c0 ω ω'
    rw [hπc] at this
    exact this
  have hk2 : ∀ c, 2 ≤ Nat.card (↥(blockGrp T β c) ⧸ Hs c) := by
    intro c
    obtain ⟨y, hy, hyn⟩ := SetLike.exists_of_lt (hprop c)
    have hnt : Nontrivial (↥(blockGrp T β c) ⧸ Hs c) := by
      refine ⟨⟨QuotientGroup.mk ⟨y, hy⟩, QuotientGroup.mk 1, fun h => ?_⟩⟩
      rw [QuotientGroup.eq] at h
      apply hyn
      have h0 : (⟨y, hy⟩ : blockGrp T β c) ∈ Hs c := by simpa using h
      have h' : y ∈ MulAction.stabilizer G α := h0
      exact ⟨⟨blockGrp_le S c hy, h'⟩, hy⟩
    exact Finite.one_lt_card_iff_nontrivial.2 hnt
  refine ⟨Nat.card (↥(blockGrp T β ⟨0, hd0⟩) ⧸ Hs ⟨0, hd0⟩), hk2 _, ?_⟩
  set k := Nat.card (↥(blockGrp T β ⟨0, hd0⟩) ⧸ Hs ⟨0, hd0⟩) with hk
  let f : ∀ c, (↥(blockGrp T β c) ⧸ Hs c) ≃ Fin k := fun c =>
    (Finite.equivFin _).trans (finCongr (hsize ⟨0, hd0⟩ c).symm)
  refine ⟨(Equiv.ofBijective Θ hΘb).trans (Equiv.piCongrRight f), fun g => ?_⟩
  obtain ⟨π, -, hπ2⟩ := hinv g
  refine ⟨π, fun ω ω' i => ?_⟩
  show f i (Θ ω i) = f i (Θ ω' i) ↔ f (π i) (Θ (g • ω) (π i)) = f (π i) (Θ (g • ω') (π i))
  rw [(f i).injective.eq_iff, (f (π i)).injective.eq_iff]
  exact hπ2 i ω ω'

end NikolovSegal.MS.ONS
