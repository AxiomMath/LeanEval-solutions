module

public import Mathlib

/-!
# Commuting matrix algebras: a dimension bound

If `ψ i : M_{d i}(K) →ₐ End_K(V)` are pairwise commuting unital algebra homomorphisms
(`V ≠ 0` finite dimensional), then `∏ d i ≤ dim V`.  Proof by matrix units: `V ≅ K^{d} ⊗ V₁`
with `V₁ = e₁₁ V`, the centraliser of `ψ(M_d)` restricts to `End V₁`.
-/

@[expose] public section

namespace NikolovSegal.MS.PSL.TensorDims

open Module Matrix

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

section MatrixUnits

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (ψ : Matrix ι ι K →ₐ[K] Module.End K V)

/-- Matrix units. -/
def eU (i j : ι) : Module.End K V := ψ (Matrix.single i j (1 : K))

theorem eU_mul (i j k l : ι) : eU ψ i j * eU ψ k l = if j = k then eU ψ i l else 0 := by
  unfold eU
  rw [← map_mul]
  by_cases h : j = k
  · subst h; simp [Matrix.single_mul_single_same]
  · simp [h]

theorem sum_eU : ∑ i, eU ψ i i = 1 := by
  unfold eU
  rw [← map_sum, ← map_one ψ]
  congr 1
  rw [Matrix.sum_single_eq_diagonal (fun _ => (1 : K))]
  exact Matrix.diagonal_one

/-- The corner `e_{i₀ i₀} V`. -/
def corner (i0 : ι) : Submodule K V := LinearMap.range (eU ψ i0 i0)

theorem eU_apply_mem (i0 i : ι) (v : V) : eU ψ i0 i v ∈ corner ψ i0 := by
  refine ⟨eU ψ i0 i v, ?_⟩
  show (eU ψ i0 i0 * eU ψ i0 i) v = _
  rw [eU_mul]; simp

theorem eU_fix (i0 : ι) (v : V) (hv : v ∈ corner ψ i0) : eU ψ i0 i0 v = v := by
  obtain ⟨w, rfl⟩ := hv
  show (eU ψ i0 i0 * eU ψ i0 i0) w = _
  rw [eU_mul]; simp

/-- `V ≅ ι → corner`. -/
def splitEquiv (i0 : ι) : V ≃ₗ[K] (ι → corner ψ i0) :=
  LinearEquiv.ofLinear
    (LinearMap.pi fun i => (eU ψ i0 i).codRestrict (corner ψ i0) (eU_apply_mem ψ i0 i))
    (∑ i, (eU ψ i i0) ∘ₗ ((corner ψ i0).subtype ∘ₗ LinearMap.proj i))
    (by
      refine LinearMap.ext fun f => funext fun k => Subtype.ext ?_
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.sum_apply,
        LinearMap.pi_apply, LinearMap.codRestrict_apply, LinearMap.proj_apply,
        Submodule.subtype_apply]
      rw [map_sum, Finset.sum_eq_single k]
      · rw [← Module.End.mul_apply, eU_mul]
        simp only [if_true]
        exact eU_fix ψ i0 _ (f k).2
      · intro i _ hik
        rw [← Module.End.mul_apply, eU_mul]
        simp [Ne.symm hik]
      · simp)
    (by
      refine LinearMap.ext fun v => ?_
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.sum_apply,
        LinearMap.pi_apply, LinearMap.codRestrict_apply, LinearMap.proj_apply,
        Submodule.subtype_apply]
      simp_rw [← Module.End.mul_apply, eU_mul]
      simp only [if_true]
      rw [← LinearMap.sum_apply, sum_eU]
      rfl)

theorem finrank_eq_card_mul (i0 : ι) [Module.Finite K V] :
    finrank K V = Fintype.card ι * finrank K (corner ψ i0) := by
  rw [(splitEquiv ψ i0).finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    smul_eq_mul]

theorem mapsTo_corner (i0 : ι) (y : Module.End K V)
    (hy : ∀ g ∈ Set.range ψ, g * y = y * g) (v : V) (hv : v ∈ corner ψ i0) :
    y v ∈ corner ψ i0 := by
  obtain ⟨w, rfl⟩ := hv
  refine ⟨y w, ?_⟩
  have := hy (eU ψ i0 i0) ⟨_, rfl⟩
  show (eU ψ i0 i0 * y) w = _
  rw [this]; rfl

/-- Restriction of the centraliser of `ψ(M_ι)` to the corner. -/
def resCorner (i0 : ι) : Subalgebra.centralizer K (Set.range ψ) →ₐ[K] Module.End K (corner ψ i0) where
  toFun y := (y.1).restrict (mapsTo_corner ψ i0 y.1 ((Subalgebra.mem_centralizer_iff _).1 y.2))
  map_one' := LinearMap.ext fun x => Subtype.ext (by simp)
  map_mul' a b := LinearMap.ext fun x => Subtype.ext (by simp)
  map_zero' := LinearMap.ext fun x => Subtype.ext (by simp)
  map_add' a b := LinearMap.ext fun x => Subtype.ext (by simp)
  commutes' r := LinearMap.ext fun x => Subtype.ext (by
    simp [Algebra.algebraMap_eq_smul_one])

end MatrixUnits

/-- **Dimension bound.**  Pairwise commuting unital algebra homomorphisms `M_{d i}(K) → End V`
force `∏ d i ≤ dim V`. -/
theorem prod_le_finrank : ∀ (m : ℕ) (V : Type*) [AddCommGroup V] [Module K V] [Module.Finite K V]
    (_ : 0 < finrank K V) (d : Fin m → ℕ) (_ : ∀ i, 0 < d i)
    (ψ : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K →ₐ[K] Module.End K V)
    (_ : ∀ i j, i ≠ j → ∀ x y, ψ i x * ψ j y = ψ j y * ψ i x), ∏ i, d i ≤ finrank K V := by
  intro m
  induction m with
  | zero => intro V _ _ _ hV d hd ψ hc; simpa using Nat.succ_le_of_lt hV
  | succ m ih =>
    intro V _ _ _ hV d hd ψ hc
    classical
    let i0 : Fin (d 0) := ⟨0, hd 0⟩
    have hfin := finrank_eq_card_mul (ψ 0) i0
    rw [Fintype.card_fin] at hfin
    have hCpos : 0 < finrank K (corner (ψ 0) i0) := by
      rcases Nat.eq_zero_or_pos (finrank K (corner (ψ 0) i0)) with h | h
      · rw [h] at hfin; omega
      · exact h
    have hmem : ∀ j : Fin m, ∀ x, ψ j.succ x ∈ Subalgebra.centralizer K (Set.range (ψ 0)) := by
      intro j x
      rw [Subalgebra.mem_centralizer_iff K]
      rintro _ ⟨y, rfl⟩
      exact hc 0 j.succ (Fin.succ_ne_zero j).symm y x
    have key := ih (corner (ψ 0) i0) hCpos (fun j => d j.succ) (fun j => hd _)
      (fun j => (resCorner (ψ 0) i0).comp ((ψ j.succ).codRestrict _ (hmem j)))
      (by
        intro i j hij x y
        have h1 := hc i.succ j.succ (fun h => hij (Fin.succ_injective _ h)) x y
        have h2 : ((ψ i.succ x : Module.End K V)) * ψ j.succ y =
          ψ j.succ y * ψ i.succ x := h1
        refine LinearMap.ext fun v => Subtype.ext ?_
        simp [resCorner]
        exact congrArg (fun f : Module.End K V => f (v : V)) h2)
    rw [Fin.prod_univ_succ, hfin]
    exact Nat.mul_le_mul_left _ key

section Wedderburn

/-- A nontrivial finite semisimple algebra over a finite field `K` whose centre is `K` is a
matrix algebra over `K`. -/
theorem exists_algEquiv_matrix_of_center {K A : Type*} [Field K] [Finite K] [Ring A] [Algebra K A]
    [Module.Finite K A] [Nontrivial A] [IsSemisimpleRing A]
    (hc : ∀ z : A, (∀ a : A, z * a = a * z) → ∃ c : K, z = algebraMap K A c) :
    ∃ d : ℕ, 0 < d ∧ Nonempty (A ≃ₐ[K] Matrix (Fin d) (Fin d) K) := by
  classical
  obtain ⟨n, D, d, hDr, hDa, hDf, hd, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing_finite K A
  haveI : ∀ i, Module.Finite K (D i) := hDf
  haveI : ∀ i, Finite (D i) := fun i => Module.finite_of_finite K
  have hcE : ∀ y : (Π i, Matrix (Fin (d i)) (Fin (d i)) (D i)), (∀ b, y * b = b * y) →
      ∃ c : K, y = algebraMap K _ c := by
    intro y hy
    obtain ⟨c, hc'⟩ := hc (e.symm y) (fun a => by
      apply e.injective
      simp [hy (e a)])
    exact ⟨c, by simpa using congrArg e hc'⟩
  have hsurj : ∀ i, Function.Surjective (algebraMap K (D i)) := by
    intro i x
    have hcomm : ∀ a b : D i, a * b = b * a := fun a b => by
      letI := littleWedderburn (D i); exact mul_comm a b
    obtain ⟨c, hc'⟩ := hcE (Pi.single i (Matrix.scalar (Fin (d i)) x)) (by
      intro b
      funext k
      by_cases hk : k = i
      · subst hk
        ext r s
        simp [Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, hcomm]
      · simp [hk])
    have := congrFun hc' i
    simp at this
    have h00 := congrFun (congrFun this 0) 0
    simp [Matrix.algebraMap_matrix_apply] at h00
    exact ⟨c, h00.symm⟩
  have hn0 : n ≠ 0 := by
    rintro rfl
    haveI : Subsingleton (Π i : Fin 0, Matrix (Fin (d i)) (Fin (d i)) (D i)) := inferInstance
    haveI : Subsingleton A := e.toEquiv.subsingleton
    exact not_subsingleton A ‹_›
  have hn1 : n = 1 := by
    by_contra hne
    have h2 : 1 < n := by omega
    let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, h2⟩
    have hij : j ≠ i := by simp [Fin.ext_iff, i, j]
    obtain ⟨c, hc'⟩ := hcE (Pi.single i 1) (by
      intro b
      funext k
      by_cases hk : k = i
      · subst hk; simp
      · simp [hk])
    have h1 := congrFun hc' i
    have h0 := congrFun hc' j
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne hij, Pi.algebraMap_apply] at h1 h0
    have hc1 : c = 1 := by
      apply (algebraMap K (Matrix (Fin (d i)) (Fin (d i)) (D i))).injective
      rw [map_one]; exact h1.symm
    have hc0 : c = 0 := by
      apply (algebraMap K (Matrix (Fin (d j)) (Fin (d j)) (D j))).injective
      rw [map_zero]; exact h0.symm
    exact one_ne_zero (hc1.symm.trans hc0)
  subst hn1
  let ev : (Π i : Fin 1, Matrix (Fin (d i)) (Fin (d i)) (D i)) →ₐ[K]
      Matrix (Fin (d 0)) (Fin (d 0)) (D 0) := Pi.evalAlgHom K _ 0
  have hbij : Function.Bijective ev := by
    constructor
    · intro x y h
      funext k
      have : k = 0 := Subsingleton.elim k 0
      subst this; exact h
    · intro y
      exact ⟨Pi.single 0 y, by simp [ev]⟩
  let ψ : K ≃ₐ[K] D 0 :=
    AlgEquiv.ofBijective (Algebra.ofId K (D 0)) ⟨(algebraMap K (D 0)).injective, hsurj 0⟩
  exact ⟨d 0, Nat.pos_of_ne_zero (NeZero.ne _),
    ⟨(e.trans (AlgEquiv.ofBijective ev hbij)).trans (AlgEquiv.mapMatrix ψ.symm)⟩⟩

end Wedderburn

section Clifford

variable [Module.Finite K V] (A : Subalgebra K (Module.End K V))

/-- The `A`-submodule `g N` for `g` normalising `A`. -/
def conjSub (g : (Module.End K V)ˣ) (hg : ∀ a ∈ A, ((g⁻¹ : (Module.End K V)ˣ) : Module.End K V) * a * g ∈ A)
    (N : Submodule A V) : Submodule A V where
  carrier := {v | ((g⁻¹ : (Module.End K V)ˣ) : Module.End K V) v ∈ N}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, map_add] at *
    exact N.add_mem ha hb
  zero_mem' := by simp
  smul_mem' := by
    intro a v hv
    simp only [Set.mem_setOf_eq] at *
    have : ((g⁻¹ : (Module.End K V)ˣ) : Module.End K V) (a • v) =
        (⟨_, hg a a.2⟩ : A) • (((g⁻¹ : (Module.End K V)ˣ) : Module.End K V) v) := by
      show _ = (((g⁻¹ : (Module.End K V)ˣ) : Module.End K V) * (a : Module.End K V) * g)
        (((g⁻¹ : (Module.End K V)ˣ) : Module.End K V) v)
      have hgg : ∀ w, (g : Module.End K V) (((g⁻¹ : (Module.End K V)ˣ) : Module.End K V) w) = w :=
        fun w => by rw [← Module.End.mul_apply, Units.mul_inv]; rfl
      simp only [Module.End.mul_apply, hgg]
      rfl
    rw [this]
    exact N.smul_mem _ hv

theorem mem_conjSub {g : (Module.End K V)ˣ}
    {hg : ∀ a ∈ A, ((g⁻¹ : (Module.End K V)ˣ) : Module.End K V) * a * g ∈ A}
    {N : Submodule A V} {v : V} :
    v ∈ conjSub A g hg N ↔ ((g⁻¹ : (Module.End K V)ˣ) : Module.End K V) v ∈ N := Iff.rfl

/-- **Clifford.**  If `Γ ≤ GL(V)` is irreducible and normalises the subalgebra `A`, then `V` is a
semisimple `A`-module, and `A` is a semisimple ring. -/
theorem isSemisimpleRing_of_normalised [Nontrivial V] (Γ : Subgroup (Module.End K V)ˣ)
    (hirr : ∀ W : Submodule K V, (∀ g ∈ Γ, ∀ v ∈ W, (g : Module.End K V) v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hconj : ∀ g ∈ Γ, ∀ a ∈ A, (g : Module.End K V) * a * ((g⁻¹ : (Module.End K V)ˣ) : Module.End K V) ∈ A) :
    IsSemisimpleRing A := by
  classical
  have hconj' : ∀ g ∈ Γ, ∀ a ∈ A, ((g⁻¹ : (Module.End K V)ˣ) : Module.End K V) * a * g ∈ A := by
    intro g hg a ha
    have := hconj g⁻¹ (Γ.inv_mem hg) a ha
    simpa using this
  haveI : IsArtinian A V := isArtinian_of_tower K inferInstance
  obtain ⟨W0, hW0⟩ : ∃ W0 : Submodule A V, IsAtom W0 := by
    rcases eq_bot_or_exists_atom_le (⊤ : Submodule A V) with h | ⟨a, ha, -⟩
    · exact absurd h top_ne_bot
    · exact ⟨a, ha⟩
  let C : Γ → Submodule A V := fun g => conjSub A g.1 (hconj' g.1 g.2) W0
  have hinv1 : ∀ (u : (Module.End K V)ˣ) (w : V),
      ((u⁻¹ : (Module.End K V)ˣ) : Module.End K V) ((u : Module.End K V) w) = w := fun u w => by
    rw [← Module.End.mul_apply, Units.inv_mul]; rfl
  have hinv2 : ∀ (u : (Module.End K V)ˣ) (w : V),
      (u : Module.End K V) (((u⁻¹ : (Module.End K V)ˣ) : Module.End K V) w) = w := fun u w => by
    rw [← Module.End.mul_apply, Units.mul_inv]; rfl
  have hCatom : ∀ g : Γ, IsAtom (C g) := by
    intro g
    let g' : Γ := g⁻¹
    let e : Submodule A V ≃o Submodule A V :=
      { toFun := fun N => conjSub A g.1 (hconj' g.1 g.2) N
        invFun := fun N => conjSub A g'.1 (hconj' g'.1 g'.2) N
        left_inv := fun N => by
          ext v
          show ((g.1⁻¹ : (Module.End K V)ˣ) : Module.End K V)
            ((g.1 : Module.End K V) v) ∈ N ↔ v ∈ N
          rw [hinv1]
        right_inv := fun N => by
          ext v
          show (g.1 : Module.End K V) (((g.1⁻¹ : (Module.End K V)ˣ) : Module.End K V) v) ∈ N ↔ v ∈ N
          rw [hinv2]
        map_rel_iff' := fun {N M} => by
          constructor
          · intro h v hv
            have : (g.1 : Module.End K V) v ∈ conjSub A g.1 (hconj' g.1 g.2) N := by
              show ((g.1⁻¹ : (Module.End K V)ˣ) : Module.End K V) ((g.1 : Module.End K V) v) ∈ N
              rw [hinv1]; exact hv
            have := h this
            change ((g.1⁻¹ : (Module.End K V)ˣ) : Module.End K V) ((g.1 : Module.End K V) v) ∈ M at this
            rwa [hinv1] at this
          · intro h v hv
            exact h hv }
    exact (e.isAtom_iff W0).mpr hW0
  have hsup : ⨆ g : Γ, C g = ⊤ := by
    have hinv : ∀ h ∈ Γ, ∀ v ∈ (⨆ g : Γ, C g).restrictScalars K, (h : Module.End K V) v ∈ (⨆ g : Γ, C g).restrictScalars K := by
      intro h hh v hv
      change (h : Module.End K V) v ∈ ⨆ g : Γ, C g
      refine Submodule.iSup_induction (fun g : Γ => C g)
        (motive := fun x => (h : Module.End K V) x ∈ ⨆ g : Γ, C g) hv ?_ ?_ ?_
      · intro g x hx
        refine Submodule.mem_iSup_of_mem (⟨h, hh⟩ * g) ?_
        show ((((⟨h, hh⟩ * g : Γ).1⁻¹ : (Module.End K V)ˣ) : Module.End K V))
          ((h : Module.End K V) x) ∈ W0
        have : ((((⟨h, hh⟩ * g : Γ).1⁻¹ : (Module.End K V)ˣ) : Module.End K V))
            ((h : Module.End K V) x) = ((g.1⁻¹ : (Module.End K V)ˣ) : Module.End K V) x := by
          show (((g.1⁻¹ * h⁻¹ : (Module.End K V)ˣ) : Module.End K V)) ((h : Module.End K V) x) = _
          rw [Units.val_mul, Module.End.mul_apply, hinv1]
        rw [this]; exact hx
      · simp
      · intro x y hx hy
        rw [map_add]; exact add_mem hx hy
    rcases hirr _ hinv with h | h
    · exfalso
      refine hW0.1 (eq_bot_iff.mpr fun v hv => ?_)
      have : v ∈ (⨆ g : Γ, C g) := Submodule.mem_iSup_of_mem 1 (by
        show ((((1 : Γ).1⁻¹ : (Module.End K V)ˣ) : Module.End K V)) v ∈ W0
        simpa using hv)
      have h' : v ∈ (⨆ g : Γ, C g).restrictScalars K := this
      rw [h] at h'
      simpa using h'
    · refine eq_top_iff.mpr fun v _ => ?_
      have : v ∈ (⨆ g : Γ, C g).restrictScalars K := by rw [h]; trivial
      exact this
  have hss : IsSemisimpleModule A V := by
    refine IsSemisimpleModule.of_sSup_simples_eq_top (eq_top_iff.mpr ?_)
    rw [← hsup]
    refine iSup_le fun g => le_sSup ?_
    exact isSimpleModule_iff_isAtom.mpr (hCatom g)
  let b := Module.finBasis K V
  let f : A →ₗ[A] (Fin (finrank K V) → V) :=
    LinearMap.pi fun i => LinearMap.toSpanSingleton A V (b i)
  haveI : IsSemisimpleModule A (Fin (finrank K V) → V) := inferInstance
  refine IsSemisimpleModule.of_injective f ?_
  intro a a' h
  refine Subtype.ext (b.ext fun i => ?_)
  have := congrFun h i
  exact this

end Clifford

section Main

variable [Module.Finite K V] [Finite K]

/-- **Abstract tensor-dimension theorem.**  Let `Γ ≤ GL(V)` be irreducible, and let `S i` be sets of
endomorphisms, pairwise commuting, normalised by `Γ` (modulo the algebra they generate), with no
common non-scalar commutant.  Then the algebras `K[S i]` are matrix algebras `M_{d i}(K)` with
`∏ d i ≤ dim V`. -/
theorem exists_matrix_dims [Nontrivial V] {m : ℕ} (Γ : Subgroup (Module.End K V)ˣ)
    (hirr : ∀ W : Submodule K V, (∀ g ∈ Γ, ∀ v ∈ W, (g : Module.End K V) v ∈ W) → W = ⊥ ∨ W = ⊤)
    (S : Fin m → Set (Module.End K V))
    (hconj : ∀ g ∈ Γ, ∀ i, ∀ s ∈ S i,
      (g : Module.End K V) * s * ((g⁻¹ : (Module.End K V)ˣ) : Module.End K V) ∈ Algebra.adjoin K (S i))
    (hcomm : ∀ i j, i ≠ j → ∀ s ∈ S i, ∀ t ∈ S j, s * t = t * s)
    (hsc : ∀ X : Module.End K V, (∀ i, ∀ s ∈ S i, X * s = s * X) → ∃ c : K, X = algebraMap K _ c) :
    ∃ (d : Fin m → ℕ) (φ : ∀ i, Algebra.adjoin K (S i) ≃ₐ[K] Matrix (Fin (d i)) (Fin (d i)) K),
      (∀ i, 0 < d i) ∧ ∏ i, d i ≤ finrank K V := by
  classical
  let A : Fin m → Subalgebra K (Module.End K V) := fun i => Algebra.adjoin K (S i)
  have hAconj : ∀ g ∈ Γ, ∀ i, ∀ a ∈ A i,
      (g : Module.End K V) * a * ((g⁻¹ : (Module.End K V)ˣ) : Module.End K V) ∈ A i := by
    intro g hg i a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact hconj g hg i x hx
    | algebraMap r =>
      have : (g : Module.End K V) * algebraMap K (Module.End K V) r *
          ((g⁻¹ : (Module.End K V)ˣ) : Module.End K V) = algebraMap K (Module.End K V) r := by
        rw [← Algebra.commutes, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
      rw [this]; exact Subalgebra.algebraMap_mem _ r
    | add x y _ _ hx hy =>
      rw [mul_add, add_mul]; exact add_mem hx hy
    | mul x y _ _ hx hy =>
      have : (g : Module.End K V) * (x * y) * ((g⁻¹ : (Module.End K V)ˣ) : Module.End K V) =
          ((g : Module.End K V) * x * ((g⁻¹ : (Module.End K V)ˣ) : Module.End K V)) *
          ((g : Module.End K V) * y * ((g⁻¹ : (Module.End K V)ˣ) : Module.End K V)) := by
        simp only [mul_assoc]
        rw [← mul_assoc ((g⁻¹ : (Module.End K V)ˣ) : Module.End K V), ← Units.val_mul,
          inv_mul_cancel, Units.val_one, one_mul]
      rw [this]; exact mul_mem hx hy
  have hAcomm : ∀ i j, i ≠ j → ∀ a ∈ A i, ∀ b ∈ A j, a * b = b * a := by
    intro i j hij a ha b hb
    have h1 : ∀ s ∈ S i, ∀ b ∈ A j, s * b = b * s := by
      intro s hs b hb
      have : A j ≤ Subalgebra.centralizer K {s} := by
        refine Algebra.adjoin_le fun t ht => ?_
        rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
        intro g hg
        rw [Set.mem_singleton_iff] at hg
        subst hg
        exact (hcomm j i hij.symm t ht g hs).symm
      have := (Subalgebra.mem_centralizer_iff K).1 (this hb) s rfl
      exact this
    have : A i ≤ Subalgebra.centralizer K {b} := by
      refine Algebra.adjoin_le fun s hs => ?_
      rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
      intro g hg
      rw [Set.mem_singleton_iff] at hg
      subst hg
      exact (h1 s hs g hb).symm
    exact ((Subalgebra.mem_centralizer_iff K).1 (this ha) b rfl).symm
  have hAss : ∀ i, IsSemisimpleRing (A i) := fun i =>
    isSemisimpleRing_of_normalised (A i) Γ hirr (hAconj · · i)
  have hAcenter : ∀ i, ∀ z : A i, (∀ a : A i, z * a = a * z) → ∃ c : K, z = algebraMap K (A i) c := by
    intro i z hz
    obtain ⟨c, hc⟩ := hsc z.1 (by
      intro j s hs
      by_cases hij : j = i
      · subst hij
        have := hz ⟨s, Algebra.subset_adjoin hs⟩
        exact congrArg Subtype.val this
      · exact (hAcomm j i hij _ (Algebra.subset_adjoin hs) _ z.2).symm)
    exact ⟨c, Subtype.ext hc⟩
  have hW := fun i => exists_algEquiv_matrix_of_center (K := K) (A := A i) (hAcenter i)
  choose d hd φ using hW
  have hφ := fun i => (φ i).some
  refine ⟨d, hφ, hd, ?_⟩
  have hpos : 0 < finrank K V := Module.finrank_pos
  refine prod_le_finrank m V hpos d hd (fun i => (A i).val.comp (hφ i).symm.toAlgHom) ?_
  intro i j hij x y
  exact hAcomm i j hij _ ((hφ i).symm x).2 _ ((hφ j).symm y).2

end Main

end NikolovSegal.MS.PSL.TensorDims
