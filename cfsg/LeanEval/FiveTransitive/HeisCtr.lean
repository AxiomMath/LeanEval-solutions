module

public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

public section

/-! **Heisenberg × central part orbit bound.**  An abstract orbit lemma for a class-2 group `E` whose
commutator subgroup is a (small) central subgroup `Z`, with a larger centre `A ⊇ Z`, normalised by a
group `D` containing a subgroup `L` which centralises `Z` and acts irreducibly on `E/A`. -/

namespace CFSG.Applications.LeanEval.FiveTransitive

open MulAction

namespace HeisCtr

variable {K : Type} [Group K]

/-- The conjugate `g W g⁻¹`. -/
@[expose] def cj (g : K) (W : Subgroup K) : Subgroup K where
  carrier := {x | g⁻¹ * x * g ∈ W}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => by
    have : g⁻¹ * (a * b) * g = (g⁻¹ * a * g) * (g⁻¹ * b * g) := by group
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    rw [this]; exact W.mul_mem ha hb
  inv_mem' := fun {a} ha => by
    have : g⁻¹ * a⁻¹ * g = (g⁻¹ * a * g)⁻¹ := by group
    simp only [Set.mem_setOf_eq] at ha ⊢
    rw [this]; exact W.inv_mem ha

theorem mem_cj {g : K} {W : Subgroup K} {x : K} : x ∈ cj g W ↔ g⁻¹ * x * g ∈ W := Iff.rfl

theorem cj_one (W : Subgroup K) : cj 1 W = W := by
  ext x; simp [mem_cj]

theorem cj_mul (g h : K) (W : Subgroup K) : cj (g * h) W = cj g (cj h W) := by
  ext x
  simp only [mem_cj]
  have : (g * h)⁻¹ * x * (g * h) = h⁻¹ * (g⁻¹ * x * g) * h := by group
  rw [this]

theorem cj_injective (g : K) : Function.Injective (cj g) := by
  intro W W' h
  ext x
  have h1 := congrArg (fun V => (g * x * g⁻¹ ∈ V)) h
  have e : g⁻¹ * (g * x * g⁻¹) * g = x := by group
  simpa [mem_cj, e] using h1

theorem cj_inf (g : K) (W W' : Subgroup K) : cj g (W ⊓ W') = cj g W ⊓ cj g W' := by
  ext x; simp [mem_cj]

theorem cj_of_normal (g : K) (W : Subgroup K) [W.Normal] : cj g W = W := by
  ext x
  rw [mem_cj]
  constructor
  · intro h
    have := Subgroup.Normal.conj_mem inferInstance _ h g
    have e : g * (g⁻¹ * x * g) * g⁻¹ = x := by group
    rwa [e] at this
  · intro h
    exact Subgroup.Normal.conj_mem inferInstance _ h g⁻¹ |> fun h' => by simpa [mul_assoc] using h'



/-- The stabiliser of `W` in `L` under conjugation. -/
@[expose] def cjStab (L W : Subgroup K) : Subgroup K where
  carrier := {l | l ∈ L ∧ cj l W = W}
  one_mem' := ⟨L.one_mem, cj_one W⟩
  mul_mem' := fun {a b} ha hb => ⟨L.mul_mem ha.1 hb.1, by rw [cj_mul, hb.2, ha.2]⟩
  inv_mem' := fun {a} ha => ⟨L.inv_mem ha.1, by
    have h := congrArg (cj a⁻¹) ha.2
    rw [← cj_mul, inv_mul_cancel, cj_one] at h
    exact h.symm⟩

theorem cjStab_le (L W : Subgroup K) : cjStab L W ≤ L := fun _ h => h.1

theorem mem_cjStab {L W : Subgroup K} {l : K} : l ∈ cjStab L W ↔ l ∈ L ∧ cj l W = W := Iff.rfl

/-- The number of `L`-conjugates of `W` is at least the relative index of the stabiliser. -/
theorem relIndex_le_card_conj [Finite K] (L W : Subgroup K) :
    (cjStab L W).relIndex L ≤ Nat.card (Set.range fun l : L => cj l.1 W) := by
  classical
  let N' : Subgroup L := (cjStab L W).subgroupOf L
  let f : L ⧸ N' → Set.range fun l : L => cj l.1 W :=
    Quotient.lift (fun l : L => (⟨cj l.1 W, l, rfl⟩ : Set.range fun l : L => cj l.1 W))
      (fun a b hab => by
        have hab := QuotientGroup.leftRel_apply.mp hab
        have hab' : (a⁻¹ * b : L).1 ∈ cjStab L W := hab
        have h1 := hab'.2
        apply Subtype.ext
        show cj a.1 W = cj b.1 W
        have : b.1 = a.1 * (a⁻¹ * b : L).1 := by simp
        rw [this, cj_mul, h1])
  have hinj : Function.Injective f := by
    intro x y
    induction x using QuotientGroup.induction_on
    induction y using QuotientGroup.induction_on
    rename_i a b
    intro h
    have h' : cj a.1 W = cj b.1 W := congrArg Subtype.val h
    rw [QuotientGroup.eq]
    show (a⁻¹ * b : L).1 ∈ cjStab L W
    refine ⟨(a⁻¹ * b : L).2, ?_⟩
    have : (a⁻¹ * b : L).1 = a.1⁻¹ * b.1 := by simp
    have h2 := congrArg (cj a.1⁻¹) h'
    rw [← cj_mul, inv_mul_cancel, cj_one] at h2
    rw [this, cj_mul]
    exact h2.symm
  exact Nat.card_le_card_of_injective f hinj



theorem card_cj (g : K) (W : Subgroup K) : Nat.card (cj g W) = Nat.card W := by
  refine Nat.card_congr ⟨fun x => ⟨g⁻¹ * x.1 * g, x.2⟩, fun w => ⟨g * w.1 * g⁻¹, by
    rw [mem_cj]; simpa [mul_assoc] using w.2⟩, ?_, ?_⟩
  · intro x; ext; simp [mul_assoc]
  · intro w; ext; simp [mul_assoc]

theorem cj_sup (g : K) (X Y : Subgroup K) : cj g (X ⊔ Y) = cj g X ⊔ cj g Y := by
  apply le_antisymm
  · intro x hx
    have hT : X ⊔ Y ≤ cj g⁻¹ (cj g X ⊔ cj g Y) := by
      refine sup_le (fun a ha => ?_) (fun a ha => ?_)
      · rw [mem_cj]
        exact Subgroup.mem_sup_left (by rw [mem_cj]; simpa [mul_assoc] using ha)
      · rw [mem_cj]
        exact Subgroup.mem_sup_right (by rw [mem_cj]; simpa [mul_assoc] using ha)
    have := hT hx
    rw [mem_cj] at this
    simpa [mul_assoc] using this
  · refine sup_le (fun a ha => ?_) (fun a ha => ?_)
    · rw [mem_cj] at ha ⊢; exact Subgroup.mem_sup_left ha
    · rw [mem_cj] at ha ⊢; exact Subgroup.mem_sup_right ha

section Count

variable {Ω : Type} [MulAction K Ω]

theorem mem_stab_smul (g : K) (z : Ω) (x : K) :
    x ∈ stabilizer K (g • z) ↔ g⁻¹ * x * g ∈ stabilizer K z := by
  simp only [mem_stabilizer_iff, mul_smul]
  exact inv_smul_eq_iff.symm

theorem card_orbit_E (E : Subgroup K) (z : Ω) :
    (orbit ↥E z).ncard * Nat.card ↥(E ⊓ stabilizer K z) = Nat.card E := by
  rw [← MulAction.index_stabilizer]
  have h := Subgroup.index_mul_card (stabilizer ↥E z)
  have e : Nat.card ↥(stabilizer ↥E z) = Nat.card ↥(E ⊓ stabilizer K z) := by
    refine Nat.card_congr ⟨fun x => ⟨x.1.1, x.1.2, x.2⟩, fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩, ?_, ?_⟩
    · intro x; rfl
    · intro x; rfl
  rw [← e]
  exact h

theorem inf_stab_smul (E D : Subgroup K) (hDE : ∀ d ∈ D, cj d E = E) (d : K) (hd : d ∈ D) (y : Ω) :
    E ⊓ stabilizer K (d • y) = cj d (E ⊓ stabilizer K y) := by
  ext x
  have hx : x ∈ E ↔ d⁻¹ * x * d ∈ E := by rw [← mem_cj, hDE d hd]
  rw [Subgroup.mem_inf, mem_stab_smul, cj_inf, Subgroup.mem_inf, mem_cj, mem_cj, hx]

/-- Counting: if `τ` is constant on `E`-orbits, the `D`-translates of `y` realise at least `n` different
values of `τ`, then the `K`-orbit of `y` has at least `n · |E| / |E_y|` points. -/
theorem card_ge_of_types [Finite K] [Finite Ω] (E D : Subgroup K) (hDE : ∀ d ∈ D, cj d E = E)
    {X : Type} (τ : Ω → X) (hτ : ∀ e ∈ E, ∀ z, τ (e • z) = τ z) (y : Ω) (n : ℕ)
    (hn : n ≤ Nat.card (Set.range fun d : D => τ (d.1 • y))) :
    n * (Nat.card E / Nat.card ↥(E ⊓ stabilizer K y)) ≤ (orbit K y).ncard := by
  classical
  letI : Fintype Ω := Fintype.ofFinite Ω
  have hVfin : (Set.range fun d : D => τ (d.1 • y)).Finite := Set.finite_range _
  let V : Finset X := hVfin.toFinset
  have hVcard : n ≤ V.card := by
    have : V.card = Nat.card (Set.range fun d : D => τ (d.1 • y)) := by
      rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hVfin]
    omega
  let dsel : X → D := fun v => if h : v ∈ Set.range (fun d : D => τ (d.1 • y)) then h.choose else 1
  have hdsel : ∀ v ∈ V, τ ((dsel v).1 • y) = v := by
    intro v hv
    have hv' : v ∈ Set.range (fun d : D => τ (d.1 • y)) := hVfin.mem_toFinset.mp hv
    simp only [dsel, dif_pos hv']
    exact hv'.choose_spec
  let Yf : X → Finset Ω := fun v => (orbit ↥E ((dsel v).1 • y)).toFinset
  have hsize : ∀ v ∈ V, (Yf v).card = Nat.card E / Nat.card ↥(E ⊓ stabilizer K y) := by
    intro v hv
    have h1 := card_orbit_E E ((dsel v).1 • y)
    rw [inf_stab_smul E D hDE (dsel v).1 (dsel v).2 y, card_cj] at h1
    have hpos : 0 < Nat.card ↥(E ⊓ stabilizer K y) := Nat.card_pos
    have : (Yf v).card = (orbit ↥E ((dsel v).1 • y)).ncard := by
      simp only [Yf]; rw [Set.ncard_eq_toFinset_card']
    rw [this]
    exact (Nat.div_eq_of_eq_mul_left hpos h1.symm).symm
  have hdisj : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → Disjoint (Yf v) (Yf w) := by
    intro v hv w hw hvw
    rw [Finset.disjoint_left]
    intro z hz hz'
    simp only [Yf, Set.mem_toFinset] at hz hz'
    obtain ⟨⟨e1, he1⟩, rfl⟩ := hz
    obtain ⟨⟨e2, he2⟩, h2⟩ := hz'
    apply hvw
    rw [← hdsel v hv, ← hdsel w hw]
    have a1 := hτ e1 he1 ((dsel v).1 • y)
    have a2 := hτ e2 he2 ((dsel w).1 • y)
    have : e2 • (dsel w).1 • y = e1 • (dsel v).1 • y := h2
    rw [← a1, ← a2]
    exact congrArg τ this.symm
  have hsub : V.biUnion Yf ⊆ (orbit K y).toFinset := by
    intro z hz
    rw [Finset.mem_biUnion] at hz
    obtain ⟨v, hv, hz⟩ := hz
    simp only [Yf, Set.mem_toFinset] at hz
    obtain ⟨⟨e, he⟩, rfl⟩ := hz
    simp only [Set.mem_toFinset]
    exact ⟨e * (dsel v).1, by simp [mul_smul]⟩
  have h3 := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hsize, Finset.sum_const, smul_eq_mul] at h3
  rw [← Set.ncard_eq_toFinset_card'] at h3
  exact le_trans (Nat.mul_le_mul_right _ hVcard) h3


theorem card_inf_le [Finite K] (Z A B : Subgroup K) (hZA : Z ≤ A) (hBA : B ≤ A) :
    Nat.card B * Nat.card Z ≤ Nat.card ↥(B ⊓ Z) * Nat.card A := by
  have h1 : Nat.card B = (B ⊓ Z).relIndex B * Nat.card ↥(B ⊓ Z) := by
    have h := Subgroup.relIndex_inf_mul_relIndex (⊥ : Subgroup K) (B ⊓ Z) B
    rw [Subgroup.relIndex_bot_left, bot_inf_eq, Subgroup.relIndex_bot_left] at h
    have e : (B ⊓ Z) ⊓ B = B ⊓ Z := by simp [inf_assoc, inf_comm, inf_left_comm]
    rw [e] at h
    linarith [h]
  have h2 : Nat.card A = Z.relIndex A * Nat.card Z := by
    have h := Subgroup.relIndex_inf_mul_relIndex (⊥ : Subgroup K) Z A
    rw [Subgroup.relIndex_bot_left, bot_inf_eq, Subgroup.relIndex_bot_left] at h
    have e : Z ⊓ A = Z := inf_eq_left.mpr hZA
    rw [e] at h
    linarith [h]
  have h3 : (B ⊓ Z).relIndex B ≤ Z.relIndex A := by
    rw [Subgroup.inf_relIndex_left]
    exact Subgroup.relIndex_le_of_le_right hBA (by
      have : Z.relIndex A ∣ Nat.card A := Subgroup.relIndex_dvd_card Z A
      intro h0; rw [h0] at this; have := Nat.card_pos (α := A); omega)
  rw [h1, h2]
  have := Nat.mul_le_mul (Nat.mul_le_mul_right (Nat.card ↥(B ⊓ Z)) h3) (le_refl (Nat.card Z))
  calc (B ⊓ Z).relIndex B * Nat.card ↥(B ⊓ Z) * Nat.card Z
      ≤ Z.relIndex A * Nat.card ↥(B ⊓ Z) * Nat.card Z := this
    _ = Nat.card ↥(B ⊓ Z) * (Z.relIndex A * Nat.card Z) := by ring


/-- Product of the number of `D`-conjugates of `Z0` and the number of `L`-conjugates of `W` is a lower
bound for the number of values of `d ↦ (d Z0 d⁻¹, d W d⁻¹)`. -/
theorem count_pairs [Finite K] (D L : Subgroup K) (hLD : L ≤ D) (Z0 W : Subgroup K)
    (hLZ0 : ∀ l ∈ L, cj l Z0 = Z0) :
    Nat.card (Set.range fun d : D => cj d.1 Z0) * Nat.card (Set.range fun l : L => cj l.1 W) ≤
      Nat.card (Set.range fun d : D => (cj d.1 Z0, cj d.1 W)) := by
  classical
  let C1 := Set.range fun d : D => cj d.1 Z0
  let C2 := Set.range fun l : L => cj l.1 W
  have ht : ∀ c : C1, ∃ d : D, cj d.1 Z0 = c.1 := fun c => c.2
  have hs : ∀ X : C2, ∃ l : L, cj l.1 W = X.1 := fun X => X.2
  choose t ht using ht
  choose s hs using hs
  let Φ : C1 × C2 → Set.range fun d : D => (cj d.1 Z0, cj d.1 W) := fun p =>
    ⟨(cj (t p.1).1 Z0, cj (t p.1).1 (cj (s p.2).1 W)), ⟨t p.1 * ⟨(s p.2).1, hLD (s p.2).2⟩, by
      simp only [Subgroup.coe_mul, cj_mul]
      rw [hLZ0 _ (s p.2).2]⟩⟩
  have hΦ : Function.Injective Φ := by
    intro p p' h
    have h1 := congrArg (fun x => x.1.1) h
    have h2 := congrArg (fun x => x.1.2) h
    simp only [Φ] at h1 h2
    have hc : p.1 = p'.1 := Subtype.ext (by rw [← ht p.1, ← ht p'.1, h1])
    have hX : p.2 = p'.2 := by
      have h3 : cj (t p.1).1 (cj (s p.2).1 W) = cj (t p.1).1 (cj (s p'.2).1 W) := by
        rw [h2, hc]
      have h4 := cj_injective _ h3
      exact Subtype.ext (by rw [← hs p.2, ← hs p'.2, h4])
    exact Prod.ext hc hX
  have := Nat.card_le_card_of_injective Φ hΦ
  rwa [Nat.card_prod] at this


/-- The invariant of a point: its `Z`-stabiliser and the join of its `E`-stabiliser with `A`. -/
@[expose] def tau (E A Z : Subgroup K) (z : Ω) : Subgroup K × Subgroup K :=
  (Z ⊓ stabilizer K z, (E ⊓ stabilizer K z) ⊔ A)

theorem tau_E (E A Z : Subgroup K) (hZA : Z ≤ A)
    (hcomm : ∀ a ∈ E, ∀ b ∈ E, a * b * a⁻¹ * b⁻¹ ∈ Z)
    (hcent : ∀ e ∈ E, ∀ z ∈ Z, e * z * e⁻¹ = z) (e : K) (he : e ∈ E) (z : Ω) :
    tau E A Z (e • z) = tau E A Z z := by
  have key : ∀ e ∈ E, ∀ z : Ω, E ⊓ stabilizer K (e • z) ≤ (E ⊓ stabilizer K z) ⊔ A := by
    intro e he z s hs
    obtain ⟨hsE, hsst⟩ := hs
    have hs' : e⁻¹ * s * e ∈ stabilizer K z := (mem_stab_smul e z s).mp hsst
    have hs'E : e⁻¹ * s * e ∈ E := E.mul_mem (E.mul_mem (E.inv_mem he) hsE) he
    have hc : e * (e⁻¹ * s * e) * e⁻¹ * (e⁻¹ * s * e)⁻¹ ∈ Z := hcomm e he _ hs'E
    have e1 : e * (e⁻¹ * s * e) * e⁻¹ * (e⁻¹ * s * e)⁻¹ * (e⁻¹ * s * e) = s := by group
    have hmem : e * (e⁻¹ * s * e) * e⁻¹ * (e⁻¹ * s * e)⁻¹ * (e⁻¹ * s * e) ∈
        A ⊔ (E ⊓ stabilizer K z) :=
      Subgroup.mul_mem_sup (hZA hc) (show e⁻¹ * s * e ∈ E ⊓ stabilizer K z from ⟨hs'E, hs'⟩)
    rw [e1, sup_comm] at hmem
    exact hmem
  have key2 : ∀ e ∈ E, ∀ z : Ω, (E ⊓ stabilizer K (e • z)) ⊔ A = (E ⊓ stabilizer K z) ⊔ A := by
    intro e he z
    apply le_antisymm
    · exact sup_le (le_trans (key e he z) le_rfl) le_sup_right
    · refine sup_le ?_ le_sup_right
      have := key e⁻¹ (E.inv_mem he) (e • z)
      rw [inv_smul_smul] at this
      exact this
  refine Prod.ext ?_ (key2 e he z)
  show Z ⊓ stabilizer K (e • z) = Z ⊓ stabilizer K z
  ext x
  rw [Subgroup.mem_inf, Subgroup.mem_inf, mem_stab_smul]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    have := hcent e⁻¹ (E.inv_mem he) x hx
    rw [inv_inv] at this
    rwa [this] at h
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    have := hcent e⁻¹ (E.inv_mem he) x hx
    rw [inv_inv] at this
    rwa [this]


theorem tau_D (E A Z D : Subgroup K) (hDE : ∀ d ∈ D, cj d E = E) (hDA : ∀ d ∈ D, cj d A = A)
    (hDZ : ∀ d ∈ D, cj d Z = Z) (d : K) (hd : d ∈ D) (z : Ω) :
    tau E A Z (d • z) = (cj d (Z ⊓ stabilizer K z), cj d ((E ⊓ stabilizer K z) ⊔ A)) := by
  unfold tau
  rw [inf_stab_smul Z D hDZ d hd z, inf_stab_smul E D hDE d hd z, cj_sup, hDA d hd]

/-- **Heisenberg × central part orbit bound.** -/
theorem orbit_bound [Finite K] [Finite Ω]
    (E A Z D L : Subgroup K) (q M Rr : ℕ)
    (hZA : Z ≤ A) (hAE : A ≤ E) (hLD : L ≤ D)
    (hDE : ∀ d ∈ D, cj d E = E) (hDA : ∀ d ∈ D, cj d A = A) (hDZ : ∀ d ∈ D, cj d Z = Z)
    (hcomm : ∀ a ∈ E, ∀ b ∈ E, a * b * a⁻¹ * b⁻¹ ∈ Z)
    (hcent : ∀ e ∈ E, ∀ z ∈ Z, e * z * e⁻¹ = z)
    (hZc : Nat.card Z = q) (hq : 2 ≤ q)
    (hEc : Nat.card E = Nat.card A * M * M)
    (hiso : ∀ Z0 : Subgroup K, Z0 ≤ Z → Z0 ≠ Z → ∀ S : Subgroup K, S ≤ E →
      (∀ s ∈ S, ∀ s' ∈ S, s * s' * s⁻¹ * s'⁻¹ ∈ Z0) → Nat.card S ≤ M * Nat.card ↥(S ⊓ A))
    (hconj : ∀ Z0 : Subgroup K, Z0 ≤ Z → Z0 ≠ Z →
      Nat.card Z0 ≤ Nat.card (Set.range fun d : D => cj d.1 Z0))
    (hLZ : ∀ l ∈ L, ∀ z ∈ Z, l * z * l⁻¹ = z)
    (hL : ∀ N : Subgroup K, N ≤ L → N ≠ L → Rr ≤ N.relIndex L)
    (hirr : ∀ Z0 : Subgroup K, Z0 ≤ Z → Z0 ≠ Z → ∀ S : Subgroup K, S ≤ E →
      (∀ s ∈ S, ∀ s' ∈ S, s * s' * s⁻¹ * s'⁻¹ ∈ Z0) → (∀ l ∈ L, cj l (S ⊔ A) = S ⊔ A) → S ≤ A)
    (hRM : Rr ≤ M)
    (hfaith : ∀ g : K, (∀ y : Ω, g • y = y) → g = 1) :
    ∃ y : Ω, q * M * Rr ≤ (orbit K y).ncard := by
  classical
  have hZE : Z ≤ E := hZA.trans hAE
  -- a point not fixed by `Z`
  obtain ⟨y, hy⟩ : ∃ y : Ω, Z ⊓ stabilizer K y ≠ Z := by
    by_contra hcon
    push Not at hcon
    have : Z = ⊥ := by
      rw [eq_bot_iff]
      intro z hz
      rw [Subgroup.mem_bot]
      apply hfaith
      intro y
      have h1 : z ∈ Z ⊓ stabilizer K y := by rw [hcon y]; exact hz
      exact mem_stabilizer_iff.mp h1.2
    rw [this, Subgroup.card_bot] at hZc
    omega
  refine ⟨y, ?_⟩
  set st := stabilizer K y with hst
  set S : Subgroup K := E ⊓ st with hS
  set Z0 : Subgroup K := Z ⊓ st with hZ0
  have hZ0Z : Z0 ≤ Z := inf_le_left
  have hSE : S ≤ E := inf_le_left
  have hcommS : ∀ s ∈ S, ∀ s' ∈ S, s * s' * s⁻¹ * s'⁻¹ ∈ Z0 := by
    intro s hs s' hs'
    refine ⟨hcomm s hs.1 s' hs'.1, ?_⟩
    exact st.mul_mem (st.mul_mem (st.mul_mem hs.2 hs'.2) (st.inv_mem hs.2)) (st.inv_mem hs'.2)
  have hSB := hiso Z0 hZ0Z hy S hSE hcommS
  have hB : (S ⊓ A) ⊓ Z = Z0 := by
    ext x
    simp only [Subgroup.mem_inf, hS, hZ0]
    constructor
    · rintro ⟨⟨⟨_, h1⟩, _⟩, h3⟩; exact ⟨h3, h1⟩
    · rintro ⟨h3, h1⟩; exact ⟨⟨⟨hZE h3, h1⟩, hZA h3⟩, h3⟩
  have hBq := card_inf_le Z A (S ⊓ A) hZA inf_le_right
  rw [hB, hZc] at hBq
  -- the invariant
  have hτ : ∀ e ∈ E, ∀ z : Ω, tau E A Z (e • z) = tau E A Z z := fun e he z =>
    tau_E E A Z hZA hcomm hcent e he z
  have hLZ0 : ∀ l ∈ L, cj l Z0 = Z0 := by
    intro l hl
    ext x
    rw [mem_cj]
    have hc : ∀ z ∈ Z, l⁻¹ * z * l = z := fun z hz => by
      simpa using hLZ l⁻¹ (L.inv_mem hl) z hz
    constructor
    · intro hx
      have hw := hZ0Z hx
      have := hLZ l hl _ hw
      have e : l * (l⁻¹ * x * l) * l⁻¹ = x := by group
      rw [e] at this
      rw [this]; exact hx
    · intro hx
      rw [hc x (hZ0Z hx)]; exact hx
  have hrange : Set.range (fun d : D => tau E A Z (d.1 • y)) =
      Set.range (fun d : D => (cj d.1 Z0, cj d.1 (S ⊔ A))) := by
    congr 1
    funext d
    rw [tau_D E A Z D hDE hDA hDZ d.1 d.2 y]
  have hcnt := count_pairs D L hLD Z0 (S ⊔ A) hLZ0
  have hC1 := hconj Z0 hZ0Z hy
  have hC2pos : 1 ≤ Nat.card (Set.range fun l : L => cj l.1 (S ⊔ A)) := by
    have : Nonempty (Set.range fun l : L => cj l.1 (S ⊔ A)) := ⟨⟨_, ⟨1, rfl⟩⟩⟩
    exact Nat.card_pos
  obtain ⟨t, ht⟩ : Nat.card S ∣ Nat.card E := Subgroup.card_dvd_of_le hSE
  have hnS : 0 < Nat.card S := Nat.card_pos
  have hdivE : Nat.card E / Nat.card S = t := by
    rw [ht]; exact Nat.mul_div_cancel_left t hnS
  have hMpos : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · rw [h] at hEc
      simp at hEc
      exact absurd hEc Nat.card_pos.ne'
    · exact h
  set a := Nat.card A with ha
  set nS := Nat.card S with hnSdef
  set nB := Nat.card ↥(S ⊓ A) with hnBdef
  set nZ := Nat.card Z0 with hnZdef
  have hnZpos : 0 < nZ := Nat.card_pos
  have hrng : Nat.card (Set.range fun d : D => (cj d.1 Z0, cj d.1 (S ⊔ A))) =
      Nat.card (Set.range fun d : D => tau E A Z (d.1 • y)) := by rw [hrange]
  have hEeq : nS * t = a * M * M := by rw [← hEc]; exact ht.symm
  by_cases hc : ∀ l ∈ L, cj l (S ⊔ A) = S ⊔ A
  · have hSA : S ≤ A := hirr Z0 hZ0Z hy S hSE hcommS hc
    have hSB' : S ⊓ A = S := inf_eq_left.mpr hSA
    have hnB : nB = nS := by rw [hnBdef, hSB']
    rw [hnB] at hBq
    have hn : nZ ≤ Nat.card (Set.range fun d : D => tau E A Z (d.1 • y)) := by
      rw [← hrng]
      calc nZ ≤ Nat.card (Set.range fun d : D => cj d.1 Z0) := hC1
        _ ≤ Nat.card (Set.range fun d : D => cj d.1 Z0) *
            Nat.card (Set.range fun l : L => cj l.1 (S ⊔ A)) := Nat.le_mul_of_pos_right _ hC2pos
        _ ≤ _ := hcnt
    have hge := card_ge_of_types E D hDE (tau E A Z) hτ y nZ hn
    rw [hdivE] at hge
    have h1 : q * M * M ≤ nZ * t := by
      refine Nat.le_of_mul_le_mul_left ?_ hnS
      calc nS * (q * M * M) = (nS * q) * M * M := by ring
        _ ≤ (nZ * a) * M * M := by gcongr
        _ = nZ * (a * M * M) := by ring
        _ = nZ * (nS * t) := by rw [hEeq]
        _ = nS * (nZ * t) := by ring
    calc q * M * Rr ≤ q * M * M := Nat.mul_le_mul_left _ hRM
      _ ≤ nZ * t := h1
      _ ≤ _ := hge
  · push Not at hc
    obtain ⟨l, hl, hlne⟩ := hc
    have hN : cjStab L (S ⊔ A) ≠ L := by
      intro h
      apply hlne
      have : l ∈ cjStab L (S ⊔ A) := by rw [h]; exact hl
      exact this.2
    have hR := hL (cjStab L (S ⊔ A)) (cjStab_le L _) hN
    have hC2 := relIndex_le_card_conj L (S ⊔ A)
    have hn : nZ * Rr ≤ Nat.card (Set.range fun d : D => tau E A Z (d.1 • y)) := by
      rw [← hrng]
      calc nZ * Rr ≤ Nat.card (Set.range fun d : D => cj d.1 Z0) *
            Nat.card (Set.range fun l : L => cj l.1 (S ⊔ A)) :=
            Nat.mul_le_mul hC1 (hR.trans hC2)
        _ ≤ _ := hcnt
    have hge := card_ge_of_types E D hDE (tau E A Z) hτ y (nZ * Rr) hn
    rw [hdivE] at hge
    have h1 : q * M ≤ nZ * t := by
      refine Nat.le_of_mul_le_mul_left ?_ hnS
      calc nS * (q * M) = (q * nS) * M := by ring
        _ ≤ (q * (M * nB)) * M := by gcongr
        _ = M * M * (nB * q) := by ring
        _ ≤ M * M * (nZ * a) := by gcongr
        _ = nZ * (a * M * M) := by ring
        _ = nZ * (nS * t) := by rw [hEeq]
        _ = nS * (nZ * t) := by ring
    calc q * M * Rr = (q * M) * Rr := rfl
      _ ≤ (nZ * t) * Rr := Nat.mul_le_mul_right _ h1
      _ = nZ * Rr * t := by ring
      _ ≤ _ := hge

end Count

end HeisCtr

end CFSG.Applications.LeanEval.FiveTransitive
