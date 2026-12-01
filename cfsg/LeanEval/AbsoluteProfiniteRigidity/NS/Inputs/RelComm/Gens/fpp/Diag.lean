module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.fpp.Basic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.Structure

/-! # Diagonal-type fixed point counts (NS12 Subcase 2.1)

Helper lemmas for `PrimSet.diag_fixed_le`, `PrimSet.diag_fpp`. -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u

section PiLemma

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Group (A i)]

/-- A homomorphism from a product that kills all coordinates but `i` depends only on the
`i`-th coordinate. -/
theorem pi_hom_eq_of_apply_eq {B : Type*} [Group B] (φ : (∀ i, A i) →* B) (i : ι)
    (hφ : ∀ j, j ≠ i → ∀ a, φ (Pi.mulSingle j a) = 1) (f f' : ∀ i, A i) (h : f i = f' i) :
    φ f = φ f' := by
  have key : ∀ s : Finset ι, ∀ d : ∀ i, A i, (∀ j, j ∉ s → d j = 1) →
      φ d = φ (Pi.mulSingle i (d i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro d hd
      have : d = 1 := funext fun j => hd j (by simp)
      subst this
      simp
    | insert a s ha ih =>
      intro d hd
      set d' : ∀ i, A i := d * Pi.mulSingle a (d a)⁻¹ with hd'
      have hd's : ∀ j, j ∉ s → d' j = 1 := by
        intro j hj
        by_cases hja : j = a
        · subst hja; simp [hd']
        · have := hd j (by simp [hja, hj])
          simp [hd', this, Pi.mulSingle_eq_of_ne hja]
      have hdd : d = d' * Pi.mulSingle a (d a) := by
        ext j
        by_cases hja : j = a
        · subst hja; simp [hd']
        · simp [hd', Pi.mulSingle_eq_of_ne hja]
      have hih := ih d' hd's
      rw [hdd, map_mul, hih]
      by_cases hai : a = i
      · subst hai
        have : d' a = 1 := by simp [hd']
        simp [this]
      · have h1 : φ (Pi.mulSingle a (d a)) = 1 := hφ a hai _
        have h2 : d' i = d i := by simp [hd', Pi.mulSingle_eq_of_ne (Ne.symm hai)]
        simp [h1, h2, Pi.mulSingle_eq_of_ne (Ne.symm hai)]
  rw [key Finset.univ f (by simp), key Finset.univ f' (by simp), h]

/-- Fixed points of an endomorphism of a product permuting the factors are determined by
the coordinates in a set `R` which meets every `σ`-orbit. -/
theorem card_fix_pi_le [∀ i, Finite (A i)] (τ : (∀ i, A i) →* (∀ i, A i)) (σ : Equiv.Perm ι)
    (hτ : ∀ i a j, j ≠ σ i → τ (Pi.mulSingle i a) j = 1) (R : Finset ι)
    (hR : ∀ i, ∃ r ∈ R, ∃ n : ℕ, (σ ^ n) r = i) :
    Nat.card {f : ∀ i, A i // τ f = f} ≤ ∏ r ∈ R, Nat.card (A r) := by
  have hK : ∀ j (f f' : ∀ i, A i), f j = f' j → τ f (σ j) = τ f' (σ j) := by
    intro j f f' h
    exact pi_hom_eq_of_apply_eq ((Pi.evalMonoidHom A (σ j)).comp τ) j
      (fun l hl a => hτ l a (σ j) (fun h => hl (σ.injective h).symm)) f f' h
  let Φ : {f : ∀ i, A i // τ f = f} → (∀ r : R, A r) := fun f r => f.1 r
  have hΦ : Function.Injective Φ := by
    intro f f' h
    apply Subtype.ext
    funext i
    obtain ⟨r, hr, n, rfl⟩ := hR i
    induction n with
    | zero => exact congrFun h ⟨r, hr⟩
    | succ n ih =>
      have := hK _ f.1 f'.1 ih
      rw [f.2, f'.2] at this
      rwa [pow_succ', Equiv.Perm.mul_apply]
  calc Nat.card {f : ∀ i, A i // τ f = f} ≤ Nat.card (∀ r : R, A r) :=
        Nat.card_le_card_of_injective Φ hΦ
    _ = ∏ r : R, Nat.card (A r) := Nat.card_pi
    _ = ∏ r ∈ R, Nat.card (A r) := Finset.prod_coe_sort R fun r => Nat.card (A r)

end PiLemma

/-- A permutation moving three points has a pair `u ≠ v` such that every point is reached
from a point other than `u, v` by iterating `σ`. -/
theorem perm_exists_cover {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι)
    (h : 3 ≤ Nat.card {i // σ i ≠ i}) :
    ∃ u v : ι, u ≠ v ∧ ∀ i, ∃ r, r ≠ u ∧ r ≠ v ∧ ∃ n : ℕ, (σ ^ n) r = i := by
  classical
  have hc : 2 < (Finset.univ.filter fun i => σ i ≠ i).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    omega
  obtain ⟨a, ha, b, hb, c, hc', hab, hac, hbc⟩ := Finset.two_lt_card.1 hc
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc'
  -- a good pair
  have good : ∀ u v : ι, u ≠ v → σ u ≠ u → σ v ≠ v → σ u ≠ v → σ v ≠ u →
      ∃ u v : ι, u ≠ v ∧ ∀ i, ∃ r, r ≠ u ∧ r ≠ v ∧ ∃ n : ℕ, (σ ^ n) r = i := by
    intro u v huv hu hv h1 h2
    have hs : ∀ x y, σ.symm x = y → σ y = x := fun x y h => by subst h; simp
    refine ⟨u, v, huv, fun i => ?_⟩
    by_cases hiu : i = u
    · subst hiu
      refine ⟨σ.symm i, ?_, ?_, 1, by simp⟩
      · intro h; exact hu (by simpa using hs _ _ h)
      · intro h; exact h2 (hs _ _ h)
    by_cases hiv : i = v
    · subst hiv
      refine ⟨σ.symm i, ?_, ?_, 1, by simp⟩
      · intro h; exact h1 (hs _ _ h)
      · intro h; exact hv (by simpa using hs _ _ h)
    exact ⟨i, hiu, hiv, 0, by simp⟩
  by_cases h1 : σ a = b ∨ σ b = a
  · by_cases h2 : σ a = c ∨ σ c = a
    · by_cases h3 : σ b = c ∨ σ c = b
      · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
        · exact absurd (h1.symm.trans h2) hbc
        · exact absurd (h1.symm.trans h2) hbc
        · refine ⟨a, b, hab, fun i => ?_⟩
          by_cases hia : i = a
          · exact ⟨c, hac.symm, hbc.symm, 1, by simp [hia, h2]⟩
          by_cases hib : i = b
          · exact ⟨c, hac.symm, hbc.symm, 2, by simp [hib, h2, h1, h3, pow_succ]⟩
          exact ⟨i, hia, hib, 0, by simp⟩
        · exfalso; simp_all
        · exfalso; simp_all
        · refine ⟨a, b, hab, fun i => ?_⟩
          by_cases hia : i = a
          · exact ⟨c, hac.symm, hbc.symm, 2, by simp [hia, h2, h1, h3, pow_succ]⟩
          by_cases hib : i = b
          · exact ⟨c, hac.symm, hbc.symm, 1, by simp [hib, h3]⟩
          exact ⟨i, hia, hib, 0, by simp⟩
        · exfalso; simp_all
        · exfalso; simp_all
      · push Not at h3
        exact good b c hbc hb hc' h3.1 h3.2
    · push Not at h2
      exact good a c hac ha hc' h2.1 h2.2
  · push Not at h1
    exact good a b hab ha hb h1.1 h1.2

section Decomp

variable {G : Type u} [Group G] {N : Subgroup G} {m : ℕ} {T : Fin m → Subgroup G}

/-- `N` is the internal direct product of the non-abelian subgroups `T i`, permuted by
conjugation. -/
structure DecompData (N : Subgroup G) {m : ℕ} (T : Fin m → Subgroup G) : Prop where
  le : ∀ i, T i ≤ N
  nonab : ∀ i, ¬ IsMulCommutative (T i)
  comm : ∀ i j, i ≠ j → ∀ a ∈ T i, ∀ b ∈ T j, a * b = b * a
  sup : (⨆ i, T i) = N
  card : Nat.card N = ∏ i, Nat.card (T i)
  conj : ∀ (x : G) (i : Fin m), ∃ j, cjSub x (T i) = T j

theorem DecompData.t_injective (hD : DecompData N T) : Function.Injective T := by
  intro i j h
  by_contra hij
  apply hD.nonab i
  refine ⟨⟨fun a b => ?_⟩⟩
  have hb : (b : G) ∈ T j := h ▸ b.2
  exact Subtype.ext (hD.comm i j hij a a.2 b hb)

theorem cjSub_injective (g : G) : Function.Injective (cjSub g) := by
  intro S S' h
  have := congrArg (cjSub g⁻¹) h
  rwa [cj_cj, cj_cj, inv_mul_cancel, cj_one, cj_one] at this

theorem DecompData.exists_perm (hD : DecompData N T) (g : G) :
    ∃ σ : Equiv.Perm (Fin m), ∀ i, cjSub g (T i) = T (σ i) := by
  choose f hf using hD.conj g
  have hinj : Function.Injective f := by
    intro i j h
    apply hD.t_injective
    apply cjSub_injective g
    rw [hf, hf, h]
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), fun i => hf i⟩

theorem DecompData.exists_pi_equiv [Finite G] (hD : DecompData N T) :
    ∃ e : (∀ i, T i) ≃* N, ∀ (i : Fin m) (a : T i), (e (Pi.mulSingle i a) : G) = a := by
  classical
  have hcomm : Pairwise fun i j : Fin m => ∀ x y : G, x ∈ T i → y ∈ T j → Commute x y :=
    fun i j hij x y hx hy => hD.comm i j hij x hx y hy
  set φ := Subgroup.noncommPiCoprod hcomm with hφ
  have hrange : φ.range = N := by rw [hφ, Subgroup.noncommPiCoprod_range]; exact hD.sup
  have hmem : ∀ f, φ f ∈ N := fun f => hrange ▸ ⟨f, rfl⟩
  have hsurj : Function.Surjective (φ.codRestrict N hmem) := by
    intro x
    have : (x : G) ∈ φ.range := hrange ▸ x.2
    obtain ⟨f, hf⟩ := this
    exact ⟨f, Subtype.ext hf⟩
  have hbij : Function.Bijective (φ.codRestrict N hmem) :=
    hsurj.bijective_of_nat_card_le (by rw [Nat.card_pi, hD.card])
  refine ⟨MulEquiv.ofBijective (φ.codRestrict N hmem) hbij, fun i a => ?_⟩
  simp [hφ]

/-- The centralizer in `N` of an element moving at least three factors has at most `k^(m-2)`
elements, `k = |T i|`. -/
theorem DecompData.card_centralizer_le [Finite G] [N.Normal] (hD : DecompData N T) {k : ℕ}
    (hk : ∀ i, Nat.card (T i) = k) (g : G)
    (hg : 3 ≤ Nat.card {i : Fin m // cjSub g (T i) ≠ T i}) :
    Nat.card {d : N // g * d = d * g} ≤ k ^ (m - 2) := by
  classical
  obtain ⟨σ, hσ⟩ := hD.exists_perm g
  obtain ⟨e, he⟩ := hD.exists_pi_equiv
  have hmoved : Nat.card {i : Fin m // σ i ≠ i} = Nat.card {i : Fin m // cjSub g (T i) ≠ T i} := by
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro i
    rw [hσ i, Ne, Ne, hD.t_injective.eq_iff]
  obtain ⟨u, v, huv, hcov⟩ := perm_exists_cover σ (hmoved ▸ hg)
  let τ : (∀ i, T i) →* (∀ i, T i) :=
    e.symm.toMonoidHom.comp ((MulAut.conjNormal (H := N) g).toMonoidHom.comp e.toMonoidHom)
  have hτ : ∀ i a j, j ≠ σ i → τ (Pi.mulSingle i a) j = 1 := by
    intro i a j hj
    have h1 : ((MulAut.conjNormal (H := N) g) (e (Pi.mulSingle i a)) : G) = g * a * g⁻¹ := by
      rw [MulAut.conjNormal_apply, he]
    have h2 : g * (a : G) * g⁻¹ ∈ T (σ i) := by
      rw [← hσ i, mem_cj]
      have : g⁻¹ * (g * (a : G) * g⁻¹) * g = a := by group
      rw [this]; exact a.2
    have h3 : e (Pi.mulSingle (σ i) (⟨g * a * g⁻¹, h2⟩ : T (σ i))) =
        MulAut.conjNormal (H := N) g (e (Pi.mulSingle i a)) := by
      apply Subtype.ext
      rw [he, h1]
    have h4 : τ (Pi.mulSingle i a) = Pi.mulSingle (σ i) ⟨g * a * g⁻¹, h2⟩ := by
      apply e.injective
      rw [h3]
      simp [τ]
    rw [h4, Pi.mulSingle_eq_of_ne hj]
  have hR : ∀ i, ∃ r ∈ (((Finset.univ : Finset (Fin m)).erase u).erase v), ∃ n : ℕ, (σ ^ n) r = i := by
    intro i
    obtain ⟨r, h1, h2, n, hn⟩ := hcov i
    exact ⟨r, by simp [h1, h2], n, hn⟩
  have hfix := card_fix_pi_le τ σ hτ _ hR
  have hcard : Nat.card {d : N // g * d = d * g} = Nat.card {f : ∀ i, T i // τ f = f} := by
    apply Nat.card_congr
    refine (Equiv.subtypeEquiv e.toEquiv ?_).symm
    intro f
    have h1 : τ f = f ↔ MulAut.conjNormal (H := N) g (e f) = e f := by
      show e.symm (MulAut.conjNormal (H := N) g (e f)) = f ↔ _
      rw [e.symm_apply_eq]
    rw [h1, Subtype.ext_iff, MulAut.conjNormal_apply, mul_inv_eq_iff_eq_mul]
    exact Iff.rfl
  rw [hcard]
  refine hfix.trans ?_
  rw [Finset.prod_congr rfl (fun r _ => hk r), Finset.prod_const]
  have : ((((Finset.univ : Finset (Fin m)).erase u).erase v)).card = m - 2 := by
    rw [Finset.card_erase_of_mem (by simp [huv.symm]), Finset.card_erase_of_mem (by simp)]
    simp
    omega
  rw [this]

theorem DecompData.cj_of_mem (hD : DecompData N T) {w : G} (hw : w ∈ N) (i : Fin m) :
    cjSub w (T i) = T i := by
  have key : ∀ i, N ≤ Subgroup.normalizer (T i : Set G) := by
    intro i
    rw [← hD.sup]
    refine iSup_le fun j => ?_
    by_cases hji : j = i
    · subst hji; exact Subgroup.le_normalizer
    · intro w hw
      rw [Subgroup.mem_normalizer_iff]
      intro x
      have c1 : ∀ b ∈ T i, w * b = b * w := fun b hb => hD.comm j i hji w hw b hb
      constructor
      · intro hx
        have : w * x * w⁻¹ = x := by rw [c1 x hx, mul_inv_cancel_right]
        rw [this]; exact hx
      · intro hx
        have h2 := c1 _ hx
        have h3 : w * x * w⁻¹ = x := by
          have : w * (w * x * w⁻¹) = w * x := by rw [h2]; group
          exact mul_left_cancel this
        rwa [h3] at hx
  ext x
  rw [mem_cj]
  have := Subgroup.mem_normalizer_iff.1 (inv_mem (key i hw)) x
  rw [inv_inv] at this
  exact this.symm

theorem DecompData.cj_mul_of_mem (hD : DecompData N T) {w : G} (hw : w ∈ N) (y : G) (i : Fin m) :
    cjSub (w * y) (T i) = cjSub y (T i) := by
  rw [← cj_cj]
  obtain ⟨j, hj⟩ := hD.conj y i
  rw [hj, hD.cj_of_mem hw]

end Decomp

section FixCount

theorem diag_aux {G : Type*} [Group G] {w y x x' : G} (e1 : y * x = x * w * y)
    (e2 : y * x' = x' * w * y) : (w * y) * (x'⁻¹ * x) = (x'⁻¹ * x) * (w * y) := by
  calc w * y * (x'⁻¹ * x) = x'⁻¹ * (x' * w * y) * x'⁻¹ * x := by group
    _ = x'⁻¹ * (y * x') * x'⁻¹ * x := by rw [← e2]
    _ = x'⁻¹ * (y * x) := by group
    _ = x'⁻¹ * (x * w * y) := by rw [e1]
    _ = x'⁻¹ * x * (w * y) := by group

variable {G : Type u} [Group G] {Ω : Type u} [MulAction G Ω]

/-- Counting fixed points of `y` through centralizers in a transitive normal subgroup `N`:
if `|C_N(w y)| ≤ B` for all `w ∈ N` then `y` has at most `B` fixed points. -/
theorem card_fix_le_of_centralizer_le [Finite G] [Finite Ω] (N : Subgroup G) [hN : N.Normal]
    [MulAction.IsPretransitive N Ω] (α : Ω) (y : G) (B : ℕ)
    (hB : ∀ w ∈ N, Nat.card {d : N // (w * y) * d = d * (w * y)} ≤ B) :
    Nat.card {ω : Ω // y • ω = ω} ≤ B := by
  classical
  set H : Subgroup G := N ⊓ MulAction.stabilizer G α with hH
  haveI : Fintype H := Fintype.ofFinite H
  obtain ⟨z, hz⟩ := MulAction.exists_smul_eq N α (y • α)
  have hz' : (z : G) • α = y • α := hz
  let X := {x : N // y • ((x : G) • α) = (x : G) • α}
  -- the map `c`
  let c : X → H := fun x => ⟨(x.1 : G)⁻¹ * (y * x.1 * y⁻¹) * z, by
    refine Subgroup.mem_inf.2 ⟨mul_mem (mul_mem (inv_mem x.1.2) (hN.conj_mem _ x.1.2 y)) z.2, ?_⟩
    show ((x.1 : G)⁻¹ * (y * x.1 * y⁻¹) * z) • α = α
    have hx := x.2
    simp only [mul_smul, hz', inv_smul_smul, hx]⟩
  have hc : ∀ x : X, (y : G) * x.1 = x.1 * ((c x : G) * (z : G)⁻¹) * y := by
    intro x
    simp only [c]
    group
  -- Step 1
  have step1 : Nat.card {ω : Ω // y • ω = ω} * Nat.card H ≤ Nat.card X := by
    rw [← Nat.card_prod]
    choose xs hxs using fun ω : Ω => MulAction.exists_smul_eq N α ω
    refine Nat.card_le_card_of_injective
      (fun p : {ω : Ω // y • ω = ω} × H => (⟨⟨(xs p.1.1 : G) * p.2.1, ?_⟩, ?_⟩ : X)) ?_
    · exact mul_mem (xs p.1.1).2 (Subgroup.mem_inf.1 p.2.2).1
    · have h1 : (p.2.1 : G) • α = α := p.2.2.2
      have h2 : ((xs p.1.1 : G)) • α = p.1.1 := hxs p.1.1
      simp only [mul_smul, h1, h2]
      exact p.1.2
    · rintro ⟨⟨ω, hω⟩, ⟨h, hh⟩⟩ ⟨⟨ω', hω'⟩, ⟨h', hh'⟩⟩ heq
      have e1 := congrArg (fun x : X => (x.1 : G)) heq
      simp only at e1
      have h1 : h • α = α := hh.2
      have h1' : h' • α = α := hh'.2
      have e2 := congrArg (· • α) e1
      simp only [mul_smul, h1, h1'] at e2
      have e3 : ω = ω' := by
        rw [← hxs ω, ← hxs ω']
        exact e2
      subst e3
      have : h = h' := mul_left_cancel e1
      subst this
      rfl
  -- Step 2
  have step2 : Nat.card X ≤ Nat.card H * B := by
    let x0 : H → N := fun h => if hh : ∃ x : X, c x = h then (Classical.choose hh).1 else 1
    let C : H → Type _ := fun h => {d : N // ((h : G) * (z : G)⁻¹ * y) * d = d * ((h : G) * (z : G)⁻¹ * y)}
    have hCB : ∀ h : H, Nat.card (C h) ≤ B := fun h => hB ((h : G) * (z : G)⁻¹)
      (mul_mem (Subgroup.mem_inf.1 h.2).1 (inv_mem z.2))
    have hmem : ∀ x : X, ((c x : G) * (z : G)⁻¹ * y) * (((x0 (c x))⁻¹ * x.1 : N) : G) =
        (((x0 (c x))⁻¹ * x.1 : N) : G) * ((c x : G) * (z : G)⁻¹ * y) := by
      intro x
      have hx0 : ∃ x' : X, c x' = c x := ⟨x, rfl⟩
      have hx0' : c (Classical.choose hx0) = c x := Classical.choose_spec hx0
      have hdef : x0 (c x) = (Classical.choose hx0).1 := by simp only [x0, dif_pos hx0]
      rw [hdef]
      set x' := Classical.choose hx0
      have e1 := hc x
      have e2 := hc x'
      rw [hx0'] at e2
      push_cast
      exact diag_aux e1 e2
    let F : X → Σ h : H, C h := fun x => ⟨c x, ⟨(x0 (c x))⁻¹ * x.1, hmem x⟩⟩
    have hF : Function.Injective F := by
      let P : (Σ h : H, C h) → H × N := fun p => (p.1, p.2.1)
      have hP : Function.Injective P := by
        rintro ⟨h, d, hd⟩ ⟨h', d', hd'⟩ hh
        simp only [P, Prod.mk.injEq] at hh
        obtain ⟨rfl, rfl⟩ := hh
        rfl
      intro x x' hxx'
      have h3 := congrArg P hxx'
      simp only [P, F, Prod.mk.injEq] at h3
      obtain ⟨h1, h2⟩ := h3
      rw [h1] at h2
      exact Subtype.ext (mul_left_cancel h2)
    calc Nat.card X ≤ Nat.card (Σ h : H, C h) := Nat.card_le_card_of_injective F hF
      _ = ∑ h : H, Nat.card (C h) := Nat.card_sigma
      _ ≤ ∑ _h : H, B := Finset.sum_le_sum fun h _ => hCB h
      _ = Nat.card H * B := by simp [Nat.card_eq_fintype_card]
  have hHpos : 0 < Nat.card H := Nat.card_pos
  have := step1.trans step2
  rw [mul_comm (Nat.card H)] at this
  exact Nat.le_of_mul_le_mul_right this hHpos

/-- Orbit–stabilizer for a transitive subgroup. -/
theorem card_omega_mul_card_stabilizer [Finite G] [Finite Ω] (N : Subgroup G)
    [MulAction.IsPretransitive N Ω] (α : Ω) :
    Nat.card Ω * Nat.card ↥(N ⊓ MulAction.stabilizer G α) = Nat.card N := by
  have h1 := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup N α)
  rw [Nat.card_prod] at h1
  have h2 : Nat.card (MulAction.orbit N α) = Nat.card Ω := by
    rw [MulAction.orbit_eq_univ N α]
    exact Nat.card_congr (Equiv.Set.univ Ω)
  have h3 : Nat.card (MulAction.stabilizer N α) = Nat.card ↥(N ⊓ MulAction.stabilizer G α) := by
    apply Nat.card_congr
    exact
      { toFun := fun x => ⟨x.1.1, Subgroup.mem_inf.2 ⟨x.1.2, x.2⟩⟩
        invFun := fun x => ⟨⟨x.1, (Subgroup.mem_inf.1 x.2).1⟩, (Subgroup.mem_inf.1 x.2).2⟩
        left_inv := fun x => rfl
        right_inv := fun x => rfl }
  rw [← h2, ← h3, h1]

end FixCount

section Simple

theorem five_le_index_of_simple {T : Type*} [Group T] [Finite T] [IsSimpleGroup T]
    (hT : ¬ ∀ a b : T, a * b = b * a) (C : Subgroup T) (hC : C ≠ ⊤) : 5 ≤ C.index := by
  by_contra hlt
  push Not at hlt
  have hker : (MulAction.toPermHom T (T ⧸ C)).ker = ⊥ := by
    rcases (MonoidHom.normal_ker (MulAction.toPermHom T (T ⧸ C))).eq_bot_or_eq_top with h | h
    · exact h
    · exfalso
      apply hC
      rw [eq_top_iff]
      intro g _
      have : g ∈ (MulAction.toPermHom T (T ⧸ C)).ker := h ▸ Subgroup.mem_top g
      have h2 : g • ((1 : T) : T ⧸ C) = ((1 : T) : T ⧸ C) := by
        have := congrFun (congrArg DFunLike.coe ((MonoidHom.mem_ker).1 this)) ((1 : T) : T ⧸ C)
        simpa using this
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one] at h2
      simpa using QuotientGroup.eq.1 h2
  have hinj : Function.Injective (MulAction.toPermHom T (T ⧸ C)) :=
    (MonoidHom.ker_eq_bot_iff _).1 hker
  haveI : Finite (T ⧸ C) := inferInstance
  have hsolv : Group.IsSolvable (Equiv.Perm (T ⧸ C)) := Equiv.Perm.isSolvable (by
    have : C.index = Nat.card (T ⧸ C) := rfl
    omega)
  have := Group.isSolvable_of_isSolvable_injective hinj
  exact hT (IsSimpleGroup.comm_iff_isSolvable.2 this)

theorem five_le_card_of_simple {T : Type*} [Group T] [Finite T] [IsSimpleGroup T]
    (hT : ¬ ∀ a b : T, a * b = b * a) : 5 ≤ Nat.card T := by
  have h := five_le_index_of_simple hT ⊥ (by
    intro h
    apply hT
    intro a b
    have ha : a = 1 := by
      have : a ∈ (⊥ : Subgroup T) := h ▸ Subgroup.mem_top a
      simpa using this
    simp [ha])
  rwa [Subgroup.index_bot] at h

theorem five_mul_card_centralizer_le {T : Type*} [Group T] [Finite T] [IsSimpleGroup T]
    (hT : ¬ ∀ a b : T, a * b = b * a) {a : T} (ha : a ≠ 1) :
    5 * Nat.card (Subgroup.centralizer {a}) ≤ Nat.card T := by
  have h := five_le_index_of_simple hT (Subgroup.centralizer {a}) (by
    intro h
    have hmem : a ∈ Subgroup.center T := by
      rw [Subgroup.mem_center_iff]
      intro g
      have : g ∈ Subgroup.centralizer {a} := h ▸ Subgroup.mem_top g
      exact ((Subgroup.mem_centralizer_iff.1 this) a rfl).symm
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center T) with hc | hc
    · rw [hc] at hmem; exact ha (by simpa using hmem)
    · apply hT
      intro x y
      have : x ∈ Subgroup.center T := hc ▸ Subgroup.mem_top x
      exact ((Subgroup.mem_center_iff.1 this) y).symm)
  rw [← Subgroup.index_mul_card (Subgroup.centralizer {a})]
  exact Nat.mul_le_mul_right _ h

end Simple

section DiagFixed

variable {G : Type u} [Group G] [Finite G] {Ω : Type u} [MulAction G Ω] [Finite Ω]
  {N : Subgroup G} {m : ℕ} {T : Fin m → Subgroup G}

/-- `|Ω| = k^(m-1)` and `|T i| = k` in the diagonal situation. -/
theorem diag_card_omega [N.Normal] [MulAction.IsPretransitive N Ω] (hD : DecompData N T) (α : Ω)
    (hdiag : ∀ i, Nat.card ↥(N ⊓ MulAction.stabilizer G α) = Nat.card (T i)) (hm : 1 ≤ m) :
    Nat.card Ω = Nat.card ↥(N ⊓ MulAction.stabilizer G α) ^ (m - 1) := by
  set k := Nat.card ↥(N ⊓ MulAction.stabilizer G α) with hk
  have h1 := card_omega_mul_card_stabilizer N α
  rw [hD.card, Finset.prod_congr rfl (fun i _ => (hdiag i).symm), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← hk] at h1
  have hkpos : 0 < k := Nat.card_pos
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [pow_succ'] at h1
  simpa using Nat.eq_of_mul_eq_mul_left hkpos (by rw [mul_comm] at h1; simpa [mul_comm] using h1)

theorem diag_fixed_le_aux [N.Normal] [MulAction.IsPretransitive N Ω] (hD : DecompData N T)
    (hsimp : ∀ i, IsSimpleGroup (T i)) (α : Ω)
    (hdiag : ∀ i, Nat.card ↥(N ⊓ MulAction.stabilizer G α) = Nat.card (T i))
    (y : G) (hy : 3 ≤ Nat.card {i : Fin m // cjSub y (T i) ≠ T i}) :
    5 * Nat.card {ω : Ω // y • ω = ω} ≤ Nat.card Ω := by
  have hm : 3 ≤ m := by
    have := Nat.card_le_card_of_injective (Subtype.val : {i : Fin m // cjSub y (T i) ≠ T i} → Fin m)
      Subtype.val_injective
    rw [Nat.card_eq_fintype_card (α := Fin m), Fintype.card_fin] at this
    omega
  set k := Nat.card ↥(N ⊓ MulAction.stabilizer G α) with hk
  have hk' : ∀ i, Nat.card (T i) = k := fun i => (hdiag i).symm
  have hfix : Nat.card {ω : Ω // y • ω = ω} ≤ k ^ (m - 2) := by
    apply card_fix_le_of_centralizer_le N α y
    intro w hw
    apply hD.card_centralizer_le hk' (w * y)
    simpa only [hD.cj_mul_of_mem hw] using hy
  have hk5 : 5 ≤ k := by
    obtain ⟨i0⟩ : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    letI := hsimp i0
    have := five_le_card_of_simple (T := T i0) (fun h => (hD.nonab i0) ⟨⟨h⟩⟩)
    rwa [hk'] at this
  rw [diag_card_omega hD α hdiag (by omega)]
  calc 5 * Nat.card {ω : Ω // y • ω = ω} ≤ 5 * k ^ (m - 2) := Nat.mul_le_mul_left _ hfix
    _ ≤ k * k ^ (m - 2) := Nat.mul_le_mul_right _ hk5
    _ = k ^ (m - 1) := by rw [← pow_succ']; congr 1; omega

/-- Two factors: `y = v u` with `u ∈ T a` non-trivial and `v ∈ T b` fixes at most `|Ω|/5`
points. -/
theorem diag_two_fixed_le [N.Normal] [MulAction.IsPretransitive N Ω] (hD : DecompData N T)
    (hsimp : ∀ i, IsSimpleGroup (T i)) (α : Ω)
    (hdiag : ∀ i, (N ⊓ MulAction.stabilizer G α) ⊓ (⨆ (j : Fin m) (_ : j ≠ i), T j) = ⊥ ∧
        Nat.card ↥(N ⊓ MulAction.stabilizer G α) = Nat.card (T i))
    (a b : Fin m) (hab : a ≠ b) (hall : ∀ i, i = a ∨ i = b) {u v : G} (hu : u ∈ T a) (hu1 : u ≠ 1)
    (hv : v ∈ T b) :
    5 * Nat.card {ω : Ω // (v * u) • ω = ω} ≤ Nat.card Ω := by
  classical
  set H : Subgroup G := N ⊓ MulAction.stabilizer G α with hH
  have hm : m = 2 := by
    have : (Finset.univ : Finset (Fin m)) = {a, b} := by
      ext i; simpa using hall i
    have h2 := congrArg Finset.card this
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_pair hab] at h2
    exact h2
  -- `T a ∩ H = 1`
  have hTH : ∀ s ∈ T a, s ∈ H → s = 1 := by
    intro s hs hsH
    have hmem : s ∈ ⨆ (j : Fin m) (_ : j ≠ b), T j :=
      Subgroup.mem_iSup_of_mem a (Subgroup.mem_iSup_of_mem hab hs)
    have : s ∈ H ⊓ ⨆ (j : Fin m) (_ : j ≠ b), T j := ⟨hsH, hmem⟩
    rw [(hdiag b).1] at this
    simpa using this
  let sA : T a → Ω := fun s => (s : G) • α
  have hsA_inj : Function.Injective sA := by
    intro s s' h
    have h1 : ((s : G)⁻¹ * s') • α = α := by
      have : (s' : G) • α = (s : G) • α := h.symm
      rw [mul_smul, this, inv_smul_smul]
    have h2 : ((s : G)⁻¹ * s') ∈ H :=
      Subgroup.mem_inf.2 ⟨mul_mem (inv_mem (hD.le a s.2)) (hD.le a s'.2),
        MulAction.mem_stabilizer_iff.2 h1⟩
    have h3 := hTH _ (mul_mem (inv_mem s.2) s'.2) h2
    apply Subtype.ext
    exact (inv_mul_eq_one.1 h3)
  have hcardΩ : Nat.card Ω = Nat.card (T a) := by
    have := diag_card_omega hD α (fun i => (hdiag i).2) (by omega)
    rw [hm] at this
    have h1 : (2 : ℕ) - 1 = 1 := rfl
    rw [h1, pow_one] at this
    rw [this]; exact (hdiag a).2
  have hbij : Function.Bijective sA :=
    hsA_inj.bijective_of_nat_card_le (by rw [hcardΩ])
  let eqv : T a ≃ Ω := Equiv.ofBijective sA hbij
  have hcomm_ab : ∀ x ∈ T a, ∀ y ∈ T b, x * y = y * x := fun x hx y hy => hD.comm a b hab x hx y hy
  -- the key identity
  have hU : ∀ s : T a, (v * u) • ((s : G) • α) = (s : G) • α →
      ((s : G)⁻¹ * u * s) * v ∈ H := by
    intro s hs
    have e1 : ((s : G)⁻¹ * u * s) * v = (s : G)⁻¹ * (v * u) * s := by
      have hvs : (s : G) * v = v * s := hcomm_ab s s.2 v hv
      have huv : u * v = v * u := hcomm_ab u hu v hv
      calc ((s : G)⁻¹ * u * s) * v = (s : G)⁻¹ * u * ((s : G) * v) := by group
        _ = (s : G)⁻¹ * u * (v * s) := by rw [hvs]
        _ = (s : G)⁻¹ * (u * v) * s := by group
        _ = (s : G)⁻¹ * (v * u) * s := by rw [huv]
    have hsT : (s : G) ∈ T a := s.2
    refine Subgroup.mem_inf.2 ⟨?_, MulAction.mem_stabilizer_iff.2 ?_⟩
    · exact mul_mem (mul_mem (mul_mem (inv_mem (hD.le a hsT)) (hD.le a hu)) (hD.le a hsT))
        (hD.le b hv)
    · rw [e1, mul_smul, mul_smul, hs, inv_smul_smul]
  -- the counting
  by_cases hne : Nonempty {ω : Ω // (v * u) • ω = ω}
  swap
  · rw [not_nonempty_iff] at hne
    rw [Nat.card_of_isEmpty]; simp
  obtain ⟨⟨ω0, h0⟩⟩ := hne
  set s0 : T a := eqv.symm ω0 with hs0
  have hs0' : (s0 : G) • α = ω0 := by
    have := eqv.apply_symm_apply ω0
    exact this
  letI := hsimp a
  have hnc : ¬ ∀ x y : T a, x * y = y * x := fun h => hD.nonab a ⟨⟨h⟩⟩
  have hu' : (⟨u, hu⟩ : T a) ≠ 1 := fun h => hu1 (congrArg Subtype.val h)
  have h5 := five_mul_card_centralizer_le hnc hu'
  let Ψ : {ω : Ω // (v * u) • ω = ω} → Subgroup.centralizer ({(⟨u, hu⟩ : T a)} : Set (T a)) :=
    fun ω => ⟨s0 * (eqv.symm ω.1)⁻¹, by
      rw [Subgroup.mem_centralizer_iff]
      intro h hh
      rw [Set.mem_singleton_iff] at hh
      subst hh
      set s := eqv.symm ω.1 with hs
      have hsω : (s : G) • α = ω.1 := eqv.apply_symm_apply ω.1
      have h1 := hU s (by rw [hsω]; exact ω.2)
      have h2 := hU s0 (by rw [hs0']; exact h0)
      have hq := mul_mem h1 (inv_mem h2)
      have e1 : ((s : G)⁻¹ * u * s * v) * ((s0 : G)⁻¹ * u * s0 * v)⁻¹ =
          ((s : G)⁻¹ * u * s) * ((s0 : G)⁻¹ * u * s0)⁻¹ := by group
      rw [e1] at hq
      have hmemT : ((s : G)⁻¹ * u * s) * ((s0 : G)⁻¹ * u * s0)⁻¹ ∈ T a :=
        mul_mem (mul_mem (mul_mem (inv_mem s.2) hu) s.2)
          (inv_mem (mul_mem (mul_mem (inv_mem s0.2) hu) s0.2))
      have h3 := hTH _ hmemT hq
      have E : (s : G)⁻¹ * u * s = (s0 : G)⁻¹ * u * s0 := mul_inv_eq_one.1 h3
      apply Subtype.ext
      show u * ((s0 : G) * (s : G)⁻¹) = ((s0 : G) * (s : G)⁻¹) * u
      calc u * ((s0 : G) * (s : G)⁻¹) = s0 * ((s0 : G)⁻¹ * u * s0) * (s : G)⁻¹ := by group
        _ = s0 * ((s : G)⁻¹ * u * s) * (s : G)⁻¹ := by rw [E]
        _ = ((s0 : G) * (s : G)⁻¹) * u := by group⟩
  have hΨ : Function.Injective Ψ := by
    intro ω ω' h
    have := congrArg Subtype.val h
    simp only [Ψ, mul_right_inj, inv_inj] at this
    exact Subtype.ext (eqv.symm.injective this)
  have h6 := Nat.card_le_card_of_injective Ψ hΨ
  rw [← hcardΩ] at h5
  omega

end DiagFixed

section Trick

variable {G : Type u} [Group G] {Ω : Type u} [MulAction G Ω]

/-- Moved points plus fixed points. -/
theorem card_moved_add_card_fix [Finite Ω] (g : G) :
    Nat.card {ω : Ω // g • ω ≠ ω} + Nat.card {ω : Ω // g • ω = ω} = Nat.card Ω := by
  classical
  rw [← Nat.card_sum]
  exact Nat.card_congr ((Equiv.sumComm _ _).trans (Equiv.sumCompl (fun ω : Ω => g • ω = ω)))

/-- The commutator trick: `Fix(y₁) ∩ g⁻¹ Fix(y₁) ⊆ Fix([y₁, g])`. -/
theorem two_mul_card_fix_le [Finite Ω] (y₁ g : G) :
    2 * Nat.card {ω : Ω // y₁ • ω = ω} ≤
      Nat.card Ω + Nat.card {ω : Ω // (y₁⁻¹ * g⁻¹ * y₁ * g) • ω = ω} := by
  classical
  haveI := Fintype.ofFinite Ω
  set A : Finset Ω := Finset.univ.filter fun ω => y₁ • ω = ω with hA
  set B : Finset Ω := Finset.univ.filter fun ω => y₁ • (g • ω) = g • ω with hB
  set F : Finset Ω := Finset.univ.filter fun ω => (y₁⁻¹ * g⁻¹ * y₁ * g) • ω = ω with hF
  have hBA : B.card = A.card := by
    apply Finset.card_bij (fun ω _ => g • ω)
    · intro ω hω; simpa [hA, hB] using hω
    · intro ω _ ω' _ h; exact MulAction.injective g h
    · intro ω hω
      refine ⟨g⁻¹ • ω, ?_, by simp⟩
      simpa [hA, hB] using hω
  have hsub : A ∩ B ⊆ F := by
    intro ω hω
    simp only [hA, hB, hF, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    obtain ⟨h1, h2⟩ := hω
    simp only [mul_smul]
    rw [h2, inv_smul_smul]
    exact inv_smul_eq_iff.2 h1.symm
  have h1 := Finset.card_union_add_card_inter A B
  have h2 : (A ∪ B).card ≤ Fintype.card Ω := Finset.card_le_univ _
  have h3 := Finset.card_le_card hsub
  have e1 : Nat.card {ω : Ω // y₁ • ω = ω} = A.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have e2 : Nat.card {ω : Ω // (y₁⁻¹ * g⁻¹ * y₁ * g) • ω = ω} = F.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [e1, e2, Nat.card_eq_fintype_card]
  omega

end Trick

section PermAction

variable {G : Type u} [Group G] {N : Subgroup G} {m : ℕ} {T : Fin m → Subgroup G}

/-- `σ` is the permutation of the factors induced by conjugation with `x`. -/
def PermOf (T : Fin m → Subgroup G) (x : G) (σ : Equiv.Perm (Fin m)) : Prop :=
  ∀ i, cjSub x (T i) = T (σ i)

theorem PermOf.mul {x y : G} {σ τ : Equiv.Perm (Fin m)} (hx : PermOf T x σ) (hy : PermOf T y τ) :
    PermOf T (x * y) (σ * τ) := by
  intro i
  rw [← cj_cj, hy i, hx, Equiv.Perm.mul_apply]

theorem PermOf.inv {x : G} {σ : Equiv.Perm (Fin m)} (hx : PermOf T x σ) :
    PermOf T x⁻¹ σ⁻¹ := by
  intro i
  have := hx (σ⁻¹ i)
  have h2 : σ (σ⁻¹ i) = i := σ.apply_symm_apply i
  rw [h2] at this
  rw [← this, cj_cj, inv_mul_cancel, cj_one]

theorem DecompData.card_moved_eq [Finite G] (hD : DecompData N T) {x : G}
    {σ : Equiv.Perm (Fin m)} (hx : PermOf T x σ) :
    Nat.card {i : Fin m // cjSub x (T i) ≠ T i} = Nat.card {i : Fin m // σ i ≠ i} := by
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro i
  rw [hx i, Ne, Ne, hD.t_injective.eq_iff]

/-- `G` is transitive on the factors. -/
theorem DecompData.exists_conj_eq [Finite G] (hD : DecompData N T)
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N) (a b : Fin m) :
    ∃ g : G, cjSub g (T a) = T b := by
  set M : Subgroup G := ⨆ g : G, cjSub g (T a) with hM
  have hMn : M.Normal := by
    refine ⟨fun x hx g => ?_⟩
    refine Subgroup.iSup_induction (fun g' : G => cjSub g' (T a))
      (C := fun x => g * x * g⁻¹ ∈ M) hx ?_ ?_ ?_
    · intro g' x hx
      refine Subgroup.mem_iSup_of_mem (g * g') ?_
      rw [mem_cj] at hx ⊢
      have e : (g * g')⁻¹ * (g * x * g⁻¹) * (g * g') = g'⁻¹ * x * g' := by group
      rw [e]; exact hx
    · simp
    · intro x y hx hy
      have := mul_mem hx hy
      convert this using 1
      group
  have hMN : M ≤ N := by
    refine iSup_le fun g => ?_
    obtain ⟨j, hj⟩ := hD.conj g a
    rw [hj]; exact hD.le j
  have hTa : T a ≤ M := by
    intro x hx
    exact Subgroup.mem_iSup_of_mem (1 : G) (by rw [cj_one]; exact hx)
  have hM0 : M ≠ ⊥ := by
    intro h
    apply hD.nonab a
    refine ⟨⟨fun x y => ?_⟩⟩
    have hx : (x : G) = 1 := by
      have : (x : G) ∈ M := hTa x.2
      rw [h] at this; simpa using this
    apply Subtype.ext
    simp [hx]
  have hMeq : M = N := (hmin M hMn hMN).resolve_left hM0
  by_contra hne
  push Not at hne
  apply hD.nonab b
  refine ⟨⟨fun x y => ?_⟩⟩
  have hy : (y : G) ∈ M := hMeq ▸ hD.le b y.2
  have := comm_iSup_right (fun g' : G => cjSub g' (T a)) (x : G) (fun g' z hz => by
    obtain ⟨j, hj⟩ := hD.conj g' a
    have hjb : b ≠ j := fun h => hne g' (h ▸ hj)
    rw [hj] at hz
    exact hD.comm b j hjb x x.2 z hz) y hy
  exact Subtype.ext this

/-- The commutator of a transposition with a permutation moving one of its points off its
support moves at least three points. -/
theorem perm_comm_moves {ι : Type*} [Fintype ι] [DecidableEq ι] (σ γ : Equiv.Perm ι) (a b c : ι)
    (hne : a ≠ b) (hab : σ a = b) (hba : σ b = a) (hfix : ∀ x, x ≠ a → x ≠ b → σ x = x)
    (hca : c ≠ a) (hcb : c ≠ b) (hγ : γ b = c) :
    3 ≤ Nat.card {x // (σ⁻¹ * γ⁻¹ * σ * γ) x ≠ x} := by
  classical
  set σ' : Equiv.Perm ι := σ⁻¹ * γ⁻¹ * σ * γ with hσ'
  have hσinv : ∀ x, σ⁻¹ x = σ.symm x := fun x => rfl
  have hb : σ' b = a := by
    have h1 : σ' b = σ.symm (γ.symm (σ (γ b))) := rfl
    rw [hγ, hfix c hca hcb] at h1
    have h2 : γ.symm c = b := by rw [← hγ]; simp
    rw [h2] at h1
    rw [h1]
    exact (Equiv.symm_apply_eq σ).2 hab.symm
  have hbm : σ' b ≠ b := by rw [hb]; exact hne
  have ha : σ' a ≠ a := by
    intro h
    apply hne
    apply σ'.injective
    rw [h, hb]
  have hthird : ∃ x, σ' x ≠ x ∧ x ≠ a ∧ x ≠ b := by
    by_contra hcon
    push Not at hcon
    have hσ'a : σ' a = b := by
      have hm : σ' (σ' a) ≠ σ' a := fun h => ha (σ'.injective h)
      exact hcon _ hm ha
    have hEq : σ' = σ := by
      ext x
      by_cases hx : σ' x = x
      · have hxa : x ≠ a := fun h => ha (h ▸ hx)
        have hxb : x ≠ b := fun h => hbm (h ▸ hx)
        rw [hx, hfix x hxa hxb]
      · by_cases hxa : x = a
        · rw [hxa, hσ'a, hab]
        · rw [hcon x hx hxa, hb, hba]
    have hσσ : σ * σ = 1 := by
      ext x
      by_cases hxa : x = a
      · simp [hxa, hab, hba]
      by_cases hxb : x = b
      · simp [hxb, hab, hba]
      simp [hfix x hxa hxb]
    have h1 : σ * σ = γ⁻¹ * σ * γ := by
      have : σ = σ⁻¹ * (γ⁻¹ * σ * γ) := by
        calc σ = σ' := hEq.symm
          _ = σ⁻¹ * (γ⁻¹ * σ * γ) := by rw [hσ']; group
      calc σ * σ = σ * (σ⁻¹ * (γ⁻¹ * σ * γ)) := by rw [← this]
        _ = γ⁻¹ * σ * γ := by group
    have h2 : σ = 1 := by
      have : γ⁻¹ * σ * γ = 1 := by rw [← h1, hσσ]
      calc σ = γ * (γ⁻¹ * σ * γ) * γ⁻¹ := by group
        _ = 1 := by rw [this]; group
    apply hne
    have := congrArg (fun f : Equiv.Perm ι => f a) h2
    simp only [hab, Equiv.Perm.coe_one, id] at this
    exact this.symm
  obtain ⟨x, hx, hxa, hxb⟩ := hthird
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have : 2 < (Finset.univ.filter fun x => σ' x ≠ x).card := by
    rw [Finset.two_lt_card]
    exact ⟨a, by simpa using ha, b, by simpa using hbm, x, by simpa using hx, hne, Ne.symm hxa, Ne.symm hxb⟩
  omega

/-- A permutation moving at most two points but moving `a` is a transposition. -/
theorem perm_eq_swap_of_card_le_two {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι)
    (a : ι) (ha : σ a ≠ a) (h : Nat.card {x // σ x ≠ x} ≤ 2) :
    σ (σ a) = a ∧ ∀ x, x ≠ a → x ≠ σ a → σ x = x := by
  classical
  have hb : σ (σ a) ≠ σ a := fun h' => ha (σ.injective h')
  have hfix : ∀ x, x ≠ a → x ≠ σ a → σ x = x := by
    intro x hxa hxb
    by_contra hx
    have : 2 < (Finset.univ.filter fun x => σ x ≠ x).card := by
      rw [Finset.two_lt_card]
      exact ⟨a, by simpa using ha, σ a, by simpa using hb, x, by simpa using hx, Ne.symm ha,
        Ne.symm hxa, Ne.symm hxb⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    omega
  refine ⟨?_, hfix⟩
  by_contra hne
  exact hb (σ.injective (hfix (σ (σ a)) hne hb))

end PermAction

section DiagFpp

variable {G : Type u} [Group G] [Finite G] {Ω : Type u} [MulAction G Ω] [Finite Ω]
  {N : Subgroup G} {m : ℕ} {T : Fin m → Subgroup G}

/-- **Diagonal type** (NS12 Subcase 2.1): some `y i` moves at least `1/3` of the points. -/
theorem diag_fpp_aux [N.Normal] [MulAction.IsPretransitive N Ω] (hD : DecompData N T)
    (hsimp : ∀ i, IsSimpleGroup (T i))
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N) (hm : 2 ≤ m) (α : Ω)
    (hdiag : ∀ i, (N ⊓ MulAction.stabilizer G α) ⊓ (⨆ (j : Fin m) (_ : j ≠ i), T j) = ⊥ ∧
        Nat.card ↥(N ⊓ MulAction.stabilizer G α) = Nat.card (T i))
    {r : ℕ} (y : Fin r → G) (hmove : ∃ i j, cjSub (y i) (T j) ≠ T j) :
    ∃ i, Nat.card Ω ≤ 3 * Nat.card {ω : Ω // y i • ω ≠ ω} := by
  classical
  by_cases hA : ∃ i, 3 ≤ Nat.card {j : Fin m // cjSub (y i) (T j) ≠ T j}
  · obtain ⟨i, hi⟩ := hA
    refine ⟨i, ?_⟩
    have h5 := diag_fixed_le_aux hD hsimp α (fun i => (hdiag i).2) (y i) hi
    have h := card_moved_add_card_fix (Ω := Ω) (y i)
    omega
  push Not at hA
  obtain ⟨i0, a, ha⟩ := hmove
  refine ⟨i0, ?_⟩
  set y1 := y i0 with hy1
  obtain ⟨σ, hσ⟩ := hD.exists_perm y1
  have hcard : Nat.card {j : Fin m // σ j ≠ j} ≤ 2 := by
    rw [← hD.card_moved_eq hσ]
    have h3 : Nat.card {j : Fin m // cjSub y1 (T j) ≠ T j} < 3 := hA i0
    omega
  have haσ : σ a ≠ a := by
    intro h; apply ha; rw [hσ a, h]
  obtain ⟨hσσ, hfix⟩ := perm_eq_swap_of_card_le_two σ a haσ hcard
  set b := σ a with hb
  have hab : a ≠ b := fun h => haσ h.symm
  have hfixed_n : ∀ n : Nat, True := fun _ => trivial
  have key : ∀ (y' : G), 5 * Nat.card {ω : Ω // y' • ω = ω} ≤ Nat.card Ω → 
      2 * Nat.card {ω : Ω // y1 • ω = ω} ≤ Nat.card Ω + Nat.card {ω : Ω // y' • ω = ω} →
      Nat.card Ω ≤ 3 * Nat.card {ω : Ω // y1 • ω ≠ ω} := by
    intro y' h1 h2
    have := card_moved_add_card_fix (Ω := Ω) y1
    omega
  rcases (by omega : m = 2 ∨ 3 ≤ m) with hm2 | hm3
  · -- two factors
    have hall : ∀ i : Fin m, i = a ∨ i = b := by
      intro i
      have h1 := i.2; have h2 := a.2; have h3 := b.2
      have h4 : (a : ℕ) ≠ b := fun h => hab (Fin.ext h)
      by_cases h5 : i = a
      · exact Or.inl h5
      · right; apply Fin.ext; have : (i : ℕ) ≠ a := fun h => h5 (Fin.ext h)
        omega
    obtain ⟨u, hu1⟩ : ∃ u : T a, u ≠ 1 := by
      by_contra hcon
      push Not at hcon
      exact hD.nonab a ⟨⟨fun x y => by rw [hcon x, hcon y]⟩⟩
    have hv : y1⁻¹ * (u : G)⁻¹ * y1 ∈ T b := by
      have h1 : y1⁻¹ * (u : G)⁻¹ * y1 ∈ cjSub y1⁻¹ (T a) := by
        rw [mem_cj]
        have : (y1⁻¹)⁻¹ * (y1⁻¹ * (u : G)⁻¹ * y1) * y1⁻¹ = (u : G)⁻¹ := by group
        rw [this]; exact inv_mem u.2
      rw [PermOf.inv (σ := σ) hσ a] at h1
      have h2 : σ⁻¹ a = b := (Equiv.Perm.inv_eq_iff_eq).2 hσσ.symm
      rwa [h2] at h1
    have h5 := diag_two_fixed_le hD hsimp α hdiag a b hab hall u.2
      (fun h => hu1 (Subtype.ext h)) hv
    exact key _ h5 (two_mul_card_fix_le y1 u)
  · -- at least three factors
    obtain ⟨c, hca, hcb⟩ : ∃ c : Fin m, c ≠ a ∧ c ≠ b := by
      by_contra hno
      push Not at hno
      have hsub : (Finset.univ : Finset (Fin m)) ⊆ {a, b} := by
        intro c _
        by_cases hca : c = a
        · simp [hca]
        · simp [hno c hca]
      have := Finset.card_le_card hsub
      rw [Finset.card_univ, Fintype.card_fin] at this
      have h2 := Finset.card_le_two (a := a) (b := b)
      omega
    obtain ⟨g, hg⟩ := hD.exists_conj_eq hmin b c
    obtain ⟨γ, hγ⟩ := hD.exists_perm g
    have hγb : γ b = c := hD.t_injective ((hγ b).symm.trans hg)
    have hperm : PermOf T (y1⁻¹ * g⁻¹ * y1 * g) (σ⁻¹ * γ⁻¹ * σ * γ) :=
      (((PermOf.inv (σ := σ) hσ).mul (PermOf.inv (σ := γ) hγ)).mul hσ).mul hγ
    have hmoved3 : 3 ≤ Nat.card {i : Fin m // cjSub (y1⁻¹ * g⁻¹ * y1 * g) (T i) ≠ T i} := by
      rw [hD.card_moved_eq hperm]
      exact perm_comm_moves σ γ a b c hab rfl hσσ hfix hca hcb hγb
    have h5 := diag_fixed_le_aux hD hsimp α (fun i => (hdiag i).2) _ hmoved3
    exact key _ h5 (two_mul_card_fix_le y1 g)

end DiagFpp

end NikolovSegal.RelComm
