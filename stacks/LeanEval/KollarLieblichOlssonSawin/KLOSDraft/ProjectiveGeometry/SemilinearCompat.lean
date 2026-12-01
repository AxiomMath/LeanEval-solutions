module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.SemilinearMultilinear

set_option maxSynthPendingDepth 3

/-!
# Compatible scalings of semilinear maps (KLOS Z4 and N4.2.6b)

* `KLOS.multilinear_compat` (N4.2.6b, abstract multilinear form): `γ₁ : V₁ → W₁` and
  `γₘ : Vₘ → Wₘ` injective `σ`-semilinear, `P : V₁^m → Vₘ` and `Q : W₁^m → Wₘ` multilinear without
  zero divisors. If `γₘ (P v)` is proportional to `Q (γ₁ ∘ v)` on a Zariski-dense set of tuples then
  `γₘ (P v) = c • Q (γ₁ ∘ v)` for all tuples, with one constant `c ≠ 0`.
* `KLOS.exists_smul_of_ptwise_proj_eq` (Z4): two injective `σ`-semilinear maps inducing the same map
  on a Zariski-dense set of points are proportional.
-/

@[expose] public noncomputable section

open Module Function

namespace KLOS

variable {k k' : Type*} [Field k] [Field k']

theorem exists_smul_of_minors {W : Type*} [AddCommGroup W] [Module k' W] {x y : W} (hx : x ≠ 0)
    (h : ∀ φ ψ : Dual k' W, φ y * ψ x = ψ y * φ x) : ∃ c : k', y = c • x := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Dual k' W, φ x ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hx ((Module.forall_dual_apply_eq_zero_iff k' x).1 hc)
  refine ⟨φ y / φ x, ?_⟩
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k']
  intro ψ
  have := h φ ψ
  simp only [map_sub, map_smul, smul_eq_mul]
  rw [div_mul_eq_mul_div, sub_eq_zero, eq_div_iff hφ]
  exact this.symm

/-- **N4.2.6b** (abstract multilinear form). -/
theorem multilinear_compat [Infinite k] (σ : k ≃+* k') {V₁ Vm : Type*} [AddCommGroup V₁]
    [Module k V₁] [FiniteDimensional k V₁] [AddCommGroup Vm] [Module k Vm] {W₁ Wm : Type*}
    [AddCommGroup W₁] [Module k' W₁] [AddCommGroup Wm] [Module k' Wm] (m : ℕ)
    (P : MultilinearMap k (fun _ : Fin m => V₁) Vm)
    (Q : MultilinearMap k' (fun _ : Fin m => W₁) Wm)
    (γ₁ : V₁ →ₛₗ[(σ : k →+* k')] W₁) (γm : Vm →ₛₗ[(σ : k →+* k')] Wm)
    (hγ₁ : Injective γ₁) (hγm : Injective γm)
    (hP : ∀ v, (∀ i, v i ≠ 0) → P v ≠ 0) (hQ : ∀ w, (∀ i, w i ≠ 0) → Q w ≠ 0)
    {S : Set (Fin m → V₁)} (hS : IsZariskiDense (k := k) S)
    (hSprop : ∀ v ∈ S, (∀ i, v i ≠ 0) → ∃ c : k', γm (P v) = c • Q (fun i => γ₁ (v i))) :
    ∃ c : k', c ≠ 0 ∧ ∀ v, γm (P v) = c • Q (fun i => γ₁ (v i)) := by
  classical
  set G : (Fin m → V₁) → Wm := fun v => γm (P v) with hGdef
  set H : (Fin m → V₁) → Wm := fun v => Q (fun i => γ₁ (v i)) with hHdef
  have hcu : ∀ (v : Fin m → V₁) i z, (fun j => γ₁ (update v i z j)) =
      update (fun j => γ₁ (v j)) i (γ₁ z) := fun v i z => Function.comp_update γ₁ v i z
  have hG : MultiSemilinear σ G :=
    ⟨fun v i x y => by simp [hGdef, P.map_update_add],
     fun v i a x => by simp [hGdef, P.map_update_smul]⟩
  have hH : MultiSemilinear σ H :=
    ⟨fun v i x y => by simp [hHdef, hcu, Q.map_update_add],
     fun v i a x => by simp [hHdef, hcu, Q.map_update_smul]⟩
  have hnzH : ∀ v : Fin m → V₁, (∀ i, v i ≠ 0) → H v ≠ 0 := fun v hv =>
    hQ _ fun i => (map_ne_zero_iff γ₁ hγ₁).2 (hv i)
  have hnzG : ∀ v : Fin m → V₁, (∀ i, v i ≠ 0) → G v ≠ 0 := fun v hv =>
    (map_ne_zero_iff γm hγm).2 (hP v hv)
  have hzero : ∀ v : Fin m → V₁, (∃ i, v i = 0) → G v = 0 ∧ H v = 0 := by
    rintro v ⟨i, hi⟩
    refine ⟨?_, ?_⟩
    · simp [hGdef, P.map_coord_zero i hi]
    · show Q (fun j => γ₁ (v j)) = 0
      exact Q.map_coord_zero i (by simp [hi])
  have hminS : ∀ v ∈ S, ∀ φ ψ : Dual k' Wm, φ (G v) * ψ (H v) = ψ (G v) * φ (H v) := by
    intro v hv φ ψ
    by_cases hnz : ∀ i, v i ≠ 0
    · obtain ⟨c, hc⟩ := hSprop v hv hnz
      change G v = c • H v at hc
      rw [hc]
      simp only [map_smul, smul_eq_mul]
      ring
    · push Not at hnz
      obtain ⟨h1, h2⟩ := hzero v hnz
      simp [h1, h2]
  have hall := minors_eq_zero σ G H hG hH hS hminS
  have hex : ∀ v : Fin m → V₁, (∀ i, v i ≠ 0) → ∃ c : k', G v = c • H v := fun v hv =>
    exists_smul_of_minors (hnzH v hv) fun φ ψ => hall v φ ψ
  have hu : ∀ v : Fin m → V₁, (∀ i, v i ≠ 0) → ∀ c c' : k', G v = c • H v → G v = c' • H v →
      c = c' := by
    intro v hv c c' h1 h2
    have : (c - c') • H v = 0 := by rw [sub_smul, ← h1, ← h2, sub_self]
    rcases smul_eq_zero.1 this with h | h
    · exact sub_eq_zero.1 h
    · exact absurd h (hnzH v hv)
  -- independence of the two slot values
  have hind : ∀ (v : Fin m → V₁), (∀ i, v i ≠ 0) → ∀ i (x' : V₁), x' ≠ 0 →
      (¬ ∃ a : k, x' = a • v i) → ∀ a b : k', a • H v + b • H (update v i x') = 0 →
      a = 0 ∧ b = 0 := by
    intro v hv i x' hx' hdep a b hab
    set w : Fin m → W₁ := fun j => γ₁ (v j) with hw
    have e1 : H v = Q (update w i (γ₁ (v i))) := by
      simp [hHdef, hw]
    have e2 : H (update v i x') = Q (update w i (γ₁ x')) := by
      simp [hHdef, hcu, hw]
    have e3 : a • H v + b • H (update v i x') =
        Q (update w i (a • γ₁ (v i) + b • γ₁ x')) := by
      rw [e1, e2, Q.map_update_add, Q.map_update_smul, Q.map_update_smul]
    rw [e3] at hab
    have hz : a • γ₁ (v i) + b • γ₁ x' = 0 := by
      by_contra hne
      refine hQ _ (fun j => ?_) hab
      by_cases hj : j = i
      · subst hj; simpa using hne
      · simpa [hj, hw] using (map_ne_zero_iff γ₁ hγ₁).2 (hv j)
    have hz' : γ₁ (σ.symm a • v i + σ.symm b • x') = 0 := by
      simpa using hz
    have hz'' := hγ₁ (hz'.trans (map_zero γ₁).symm)
    by_cases hb : σ.symm b = 0
    · rw [hb, zero_smul, add_zero] at hz''
      have ha : σ.symm a = 0 := (smul_eq_zero.1 hz'').resolve_right (hv i)
      exact ⟨σ.symm.injective (by simpa using ha), σ.symm.injective (by simpa using hb)⟩
    · exfalso
      apply hdep
      refine ⟨-(σ.symm a / σ.symm b), ?_⟩
      have : σ.symm b • x' = -(σ.symm a • v i) := eq_neg_of_add_eq_zero_right hz''
      calc x' = (σ.symm b)⁻¹ • σ.symm b • x' := by rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
        _ = -(σ.symm a / σ.symm b) • v i := by
          rw [this, smul_neg, smul_smul, neg_smul, div_eq_inv_mul]
  -- changing one slot does not change the constant
  have hslot : ∀ (v : Fin m → V₁), (∀ i, v i ≠ 0) → ∀ i (x' : V₁), x' ≠ 0 → ∀ c c' : k',
      G v = c • H v → G (update v i x') = c' • H (update v i x') → c = c' := by
    intro v hv i x' hx' c c' hc hc'
    by_cases hdep : ∃ a : k, x' = a • v i
    · obtain ⟨a, rfl⟩ := hdep
      have ha : a ≠ 0 := by rintro rfl; simp at hx'
      have e1 : G (update v i (a • v i)) = σ a • G v := by rw [hG.2, update_eq_self]
      have e2 : H (update v i (a • v i)) = σ a • H v := by rw [hH.2, update_eq_self]
      rw [e1, e2, hc] at hc'
      have : (σ a * c - c' * σ a) • H v = 0 := by
        rw [sub_smul, mul_smul, mul_smul, hc', sub_self]
      have hσa : σ a ≠ 0 := by simpa using ha
      rcases smul_eq_zero.1 this with h | h
      · have : σ a * (c - c') = 0 := by linear_combination h
        exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hσa)
      · exact absurd h (hnzH v hv)
    · have hx'' : v i + x' ≠ 0 := by
        intro h0
        exact hdep ⟨-1, by rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_right h0⟩
      have hv'' : ∀ j, update v i (v i + x') j ≠ 0 := by
        intro j
        by_cases hj : j = i
        · subst hj; simpa using hx''
        · simpa [hj] using hv j
      obtain ⟨c'', hc''⟩ := hex _ hv''
      have eG : G (update v i (v i + x')) = G v + G (update v i x') := by
        rw [hG.1, update_eq_self]
      have eH : H (update v i (v i + x')) = H v + H (update v i x') := by
        rw [hH.1, update_eq_self]
      rw [eG, eH, hc, hc', smul_add] at hc''
      have h0 : (c'' - c) • H v + (c'' - c') • H (update v i x') = 0 := by
        rw [sub_smul, sub_smul]
        linear_combination (norm := module) -hc''
      obtain ⟨h1, h2⟩ := hind v hv i x' hx' hdep _ _ h0
      exact (sub_eq_zero.1 h1).symm.trans (sub_eq_zero.1 h2)
  -- any two nonzero tuples have the same constant
  have hconst : ∀ v v' : Fin m → V₁, (∀ i, v i ≠ 0) → (∀ i, v' i ≠ 0) → ∀ c c' : k',
      G v = c • H v → G v' = c' • H v' → c = c' := by
    intro v v' hv hv' c c' hc hc'
    let u : Finset (Fin m) → Fin m → V₁ := fun s j => if j ∈ s then v' j else v j
    have hu_nz : ∀ s j, u s j ≠ 0 := by
      intro s j
      by_cases hj : j ∈ s <;> simp [u, hj, hv j, hv' j]
    have key : ∀ s : Finset (Fin m), ∀ cs : k', G (u s) = cs • H (u s) → cs = c := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro cs hcs
        have : u ∅ = v := by funext j; simp [u]
        rw [this] at hcs
        exact hu v hv _ _ hcs hc
      | insert a s has ih =>
        intro cs hcs
        have hus : u (insert a s) = update (u s) a (v' a) := by
          funext j
          by_cases hj : j = a
          · subst hj; simp [u]
          · simp [u, hj]
        obtain ⟨c0, hc0⟩ := hex (u s) (hu_nz s)
        rw [hus] at hcs
        have := hslot (u s) (hu_nz s) a (v' a) (hv' a) c0 cs hc0 hcs
        exact this ▸ ih c0 hc0 |>.symm ▸ rfl
    have hfull : u Finset.univ = v' := by funext j; simp [u]
    have := key Finset.univ c' (by rw [hfull]; exact hc')
    exact this.symm
  by_cases hne : ∃ v0 : Fin m → V₁, ∀ i, v0 i ≠ 0
  · obtain ⟨v0, hv0⟩ := hne
    obtain ⟨c0, hc0⟩ := hex v0 hv0
    refine ⟨c0, ?_, fun v => ?_⟩
    · rintro rfl
      exact hnzG v0 hv0 (by simpa using hc0)
    · by_cases hv : ∀ i, v i ≠ 0
      · obtain ⟨c, hc⟩ := hex v hv
        rw [← hconst v v0 hv hv0 c c0 hc hc0]
        exact hc
      · push Not at hv
        obtain ⟨h1, h2⟩ := hzero v hv
        change G v = c0 • H v
        rw [h1, h2, smul_zero]
  · refine ⟨1, one_ne_zero, fun v => ?_⟩
    push Not at hne
    obtain ⟨h1, h2⟩ := hzero v (hne v)
    change G v = (1 : k') • H v
    rw [h1, h2, smul_zero]

/-- The identity of a module, as a multilinear map in one variable. -/
def evalZero (R : Type*) [Semiring R] (V : Type*) [AddCommMonoid V] [Module R V] :
    MultilinearMap R (fun _ : Fin 1 => V) V where
  toFun v := v 0
  map_update_add' := by
    intro inst v i x y
    obtain rfl := Subsingleton.elim i 0
    simp
  map_update_smul' := by
    intro inst v i c x
    obtain rfl := Subsingleton.elim i 0
    simp

/-- The linear equivalence `V ≃ V^1` as a semilinear map along `RingEquiv.refl`. -/
def constFin1 (V : Type*) [AddCommGroup V] [Module k V] :
    V →ₛₗ[((RingEquiv.refl k : k ≃+* k) : k →+* k)] (Fin 1 → V) where
  toFun x _ := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem constFin1_bijective (V : Type*) [AddCommGroup V] [Module k V] :
    Function.Bijective (constFin1 (k := k) V) := by
  constructor
  · intro x y h
    exact congrFun h 0
  · intro v
    refine ⟨v 0, ?_⟩
    funext i
    obtain rfl := Subsingleton.elim i 0
    rfl

/-- **Z4** (proportionality of semilinear maps): two injective `σ`-semilinear maps `γ, γ'` with the
same induced map on `ℙ(V)` on a Zariski-dense set are proportional. -/
theorem exists_smul_of_projectivization_eq [Infinite k] (σ : k ≃+* k') {V W : Type*}
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] [AddCommGroup W] [Module k' W]
    (γ γ' : V →ₛₗ[(σ : k →+* k')] W) (hγ : Injective γ) (hγ' : Injective γ')
    {S : Set V} (hS : IsZariskiDense (k := k) S)
    (h : ∀ v ∈ S, ∀ hv : v ≠ 0,
      Projectivization.mk k' (γ v) ((map_ne_zero_iff γ hγ).2 hv) =
        Projectivization.mk k' (γ' v) ((map_ne_zero_iff γ' hγ').2 hv)) :
    ∃ c : k', c ≠ 0 ∧ ∀ v, γ' v = c • γ v := by
  have hS' : IsZariskiDense (k := k) (constFin1 (k := k) V '' S) :=
    IsZariskiDense.image_of_bijective (RingEquiv.refl k) _ (constFin1_bijective V) hS
  obtain ⟨c, hc, hall⟩ := multilinear_compat (m := 1) σ (evalZero k V) (evalZero k' W) γ γ'
    hγ hγ' (fun v hv => hv 0) (fun v hv => hv 0) hS' (by
      rintro _ ⟨x, hx, rfl⟩ hnz
      have hx0 : x ≠ 0 := hnz 0
      obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' k' _ _ _ _).1 (h x hx hx0).symm
      exact ⟨a, ha.symm⟩)
  exact ⟨c, hc, fun v => hall (constFin1 (k := k) V v)⟩

/-- **N4.2.6b** (ring form, e.g. function fields `K(X)`, `K(Y)`): `V₁, Vₘ ⊆ A` are `k`-subspaces with
`V₁` finite-dimensional and all `m`-fold products of elements of `V₁` in `Vₘ`; likewise
`W₁, Wₘ ⊆ B` over `k'`; `γ₁ : V₁ → W₁`, `γₘ : Vₘ → Wₘ` injective `σ`-semilinear. If
`γₘ (v₁⋯vₘ)` is a `k'`-multiple of `γ₁ v₁ ⋯ γ₁ vₘ` for `(v₁,…,vₘ)` in a Zariski-dense subset of
`V₁^m`, then `γₘ (v₁⋯vₘ) = c • γ₁ v₁ ⋯ γ₁ vₘ` for all tuples, with one constant `c ≠ 0`. -/
theorem ring_compat [Infinite k] (σ : k ≃+* k') {A B : Type*} [CommRing A] [CommRing B]
    [IsDomain A] [IsDomain B] [Algebra k A] [Algebra k' B] (m : ℕ)
    (V₁ Vm : Submodule k A) [FiniteDimensional k V₁] (W₁ Wm : Submodule k' B)
    (hV : ∀ v : Fin m → V₁, ∏ i, (v i : A) ∈ Vm) (hW : ∀ w : Fin m → W₁, ∏ i, (w i : B) ∈ Wm)
    (γ₁ : V₁ →ₛₗ[(σ : k →+* k')] W₁) (γm : Vm →ₛₗ[(σ : k →+* k')] Wm)
    (hγ₁ : Injective γ₁) (hγm : Injective γm)
    {S : Set (Fin m → V₁)} (hS : IsZariskiDense (k := k) S)
    (hSprop : ∀ v ∈ S, (∀ i, v i ≠ 0) → ∃ c : k',
      ((γm ⟨∏ i, (v i : A), hV v⟩ : Wm) : B) = c • ∏ i, ((γ₁ (v i) : W₁) : B)) :
    ∃ c : k', c ≠ 0 ∧ ∀ v : Fin m → V₁,
      ((γm ⟨∏ i, (v i : A), hV v⟩ : Wm) : B) = c • ∏ i, ((γ₁ (v i) : W₁) : B) := by
  let P : MultilinearMap k (fun _ : Fin m => V₁) Vm :=
    ((MultilinearMap.mkPiAlgebra k (Fin m) A).compLinearMap (fun _ => V₁.subtype)).codRestrict Vm
      (fun v => by simpa using hV v)
  let Q : MultilinearMap k' (fun _ : Fin m => W₁) Wm :=
    ((MultilinearMap.mkPiAlgebra k' (Fin m) B).compLinearMap (fun _ => W₁.subtype)).codRestrict Wm
      (fun w => by simpa using hW w)
  have hPv : ∀ v, ((P v : Vm) : A) = ∏ i, (v i : A) := fun v => by simp [P]
  have hQw : ∀ w, ((Q w : Wm) : B) = ∏ i, (w i : B) := fun w => by simp [Q]
  have hPeq : ∀ v, P v = ⟨∏ i, (v i : A), hV v⟩ := fun v => Subtype.ext (hPv v)
  obtain ⟨c, hc, hall⟩ := multilinear_compat (m := m) σ P Q γ₁ γm hγ₁ hγm
    (fun v hv h0 => by
      have : ∏ i, (v i : A) = 0 := by rw [← hPv, h0]; rfl
      obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.1 this
      exact hv i (Subtype.ext hi))
    (fun w hw h0 => by
      have : ∏ i, (w i : B) = 0 := by rw [← hQw, h0]; rfl
      obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.1 this
      exact hw i (Subtype.ext hi)) hS
    (fun v hv hnz => by
      obtain ⟨c, hc⟩ := hSprop v hv hnz
      refine ⟨c, Subtype.ext ?_⟩
      rw [hPeq]
      simpa [hQw] using hc)
  refine ⟨c, hc, fun v => ?_⟩
  have := congrArg (fun x : Wm => (x : B)) (hall v)
  simp only [hPeq, Submodule.coe_smul, hQw] at this
  exact this

end KLOS

end
