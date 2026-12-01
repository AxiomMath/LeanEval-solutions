module

public import Mathlib
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.ClassS.AschbacherLinearDefs
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.ClassS.ClassCount

/-!
# Common tools for counting Aschbacher classes in `PSL_n(q)`

* `pslPreimage_eq_of_le`: the preimage `M̂` of a coatom `M` of `PSL_n(K)` is maximal among the
  proper subgroups of `SL_n(K)` (they all contain the centre once they contain `M̂`): a proper
  `H ≥ M̂` equals `M̂`.
* `pslPreimage_map_conj`: preimages commute with conjugation.
* `classCount_le_of_preimage_eq_stab`: if `SL_n(K)` acts on a set `X` of "structures", `S x` is an
  equivariant family of subgroups (e.g. the stabiliser of `x`), and every member of a family `𝒳` of
  subgroups of `PSL_n(K)` has preimage `S x` for some `x ∈ Y`, then `classCount 𝒳` is at most the
  number of `SL_n(K)`-orbits meeting `Y`.
* `ncard_slOrbits_le`: inside one orbit of `GL_n(K)` on which the scalars act trivially there are
  at most `n` orbits of `SL_n(K)` (in fact `gcd(n, q - 1) = |K^×/(K^×)^n|`: `GL_n = SL_n · T` with
  `T = {diag(a, 1, …, 1)}`, and `diag(a,1,…,1)` with `a = det(c·1) = cⁿ` acts like an element of
  `SL_n` modulo scalars).
-/

@[expose] public section

namespace RandomGeneration

open Matrix
open scoped Pointwise

variable {K : Type*} [Field K] {n : ℕ}

/-- The preimage of a coatom of `PSL_n(K)` is maximal among proper subgroups of `SL_n(K)`. -/
theorem pslPreimage_eq_of_le {M : Subgroup (ProjectiveSpecialLinearGroup (Fin n) K)}
    (hM : IsCoatom M) {H : Subgroup (SpecialLinearGroup (Fin n) K)} (hH : pslPreimage M ≤ H)
    (hne : H ≠ ⊤) : H = pslPreimage M := by
  set π := QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup (Fin n) K)) with hπ
  have hker : π.ker ≤ H := by
    refine le_trans ?_ hH
    intro x hx
    show π x ∈ M
    rw [MonoidHom.mem_ker.mp hx]
    exact M.one_mem
  have hsurj : Function.Surjective π := QuotientGroup.mk'_surjective _
  have hHc : H = (H.map π).comap π := by
    rw [Subgroup.comap_map_eq, sup_eq_left.mpr hker]
  have hMle : M ≤ H.map π := by
    have : M = (pslPreimage M).map π := by
      unfold pslPreimage; rw [Subgroup.map_comap_eq_self_of_surjective hsurj]
    rw [this]; exact Subgroup.map_mono hH
  have hmap : H.map π ≠ ⊤ := by
    intro h
    apply hne
    rw [hHc, h, Subgroup.comap_top]
  have heq : H.map π = M := by
    by_contra hc
    exact hmap (hM.2 _ (lt_of_le_of_ne hMle (Ne.symm hc)))
  rw [hHc, heq]; rfl

/-- Preimages commute with conjugation. -/
theorem pslPreimage_map_conj (g : SpecialLinearGroup (Fin n) K)
    (M : Subgroup (ProjectiveSpecialLinearGroup (Fin n) K)) :
    pslPreimage (M.map (MulAut.conj
      (QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup (Fin n) K)) g)).toMonoidHom) =
      (pslPreimage M).map (MulAut.conj g).toMonoidHom := by
  ext x
  have h1 := (Subgroup.mem_map_equiv (f := MulAut.conj
      (QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup (Fin n) K)) g)) (K := M)
      (x := QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup (Fin n) K)) x))
  have h2 := (Subgroup.mem_map_equiv (f := MulAut.conj g) (K := pslPreimage M) (x := x))
  simp only [pslPreimage, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom] at h1 h2 ⊢
  rw [h1, h2]
  simp [MulAut.conj_symm_apply]

/-- Classes of maximal subgroups that are preimage-stabilisers of structures are bounded by the
number of `SL_n(K)`-orbits of structures.  (The finiteness hypothesis `hY` is needed since
`Set.ncard` of an infinite set is `0`.) -/
theorem classCount_le_of_preimage_eq_stab [Finite K] {X : Type*}
    [MulAction (SpecialLinearGroup (Fin n) K) X]
    (S : X → Subgroup (SpecialLinearGroup (Fin n) K))
    (hS : ∀ (g : SpecialLinearGroup (Fin n) K) (x : X),
      S (g • x) = (S x).map (MulAut.conj g).toMonoidHom)
    (Y : Set X) (𝒳 : Set (Subgroup (ProjectiveSpecialLinearGroup (Fin n) K)))
    (h : ∀ M ∈ 𝒳, ∃ x ∈ Y, pslPreimage M = S x)
    (hY : ((Quotient.mk (MulAction.orbitRel (SpecialLinearGroup (Fin n) K) X)) '' Y).Finite) :
    classCount 𝒳 ≤
      Set.ncard ((Quotient.mk (MulAction.orbitRel (SpecialLinearGroup (Fin n) K) X)) '' Y) := by
  set π := QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup (Fin n) K)) with hπ
  have hsurj : Function.Surjective π := QuotientGroup.mk'_surjective _
  let F : Quotient (MulAction.orbitRel (SpecialLinearGroup (Fin n) K) X) →
      Quotient (MulAction.orbitRel (ConjAct (ProjectiveSpecialLinearGroup (Fin n) K))
        (Subgroup (ProjectiveSpecialLinearGroup (Fin n) K))) :=
    Quotient.lift (fun y : X =>
      Quotient.mk (MulAction.orbitRel (ConjAct (ProjectiveSpecialLinearGroup (Fin n) K))
        (Subgroup (ProjectiveSpecialLinearGroup (Fin n) K))) ((S y).map π))
      (by
        intro a b hab
        obtain ⟨g, rfl⟩ := hab
        apply Quotient.sound
        refine ⟨ConjAct.toConjAct (π g), ?_⟩
        show ConjAct.toConjAct (π g) • (S b).map π = (S (g • b)).map π
        rw [hS, Subgroup.map_map]
        ext x
        rw [Subgroup.mem_smul_pointwise_iff_exists]
        simp only [Subgroup.mem_map, ConjAct.smul_def]
        simp only [ConjAct.ofConjAct_toConjAct]
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          exact ⟨y, hy, by simp⟩
        · rintro ⟨y, hy, rfl⟩
          exact ⟨π y, ⟨y, hy, rfl⟩, by simp⟩)
  have hsub : ((fun M : Subgroup (ProjectiveSpecialLinearGroup (Fin n) K) =>
      (Quotient.mk (MulAction.orbitRel (ConjAct (ProjectiveSpecialLinearGroup (Fin n) K))
        (Subgroup (ProjectiveSpecialLinearGroup (Fin n) K))) M)) '' 𝒳) ⊆
      F '' ((Quotient.mk (MulAction.orbitRel (SpecialLinearGroup (Fin n) K) X)) '' Y) := by
    rintro _ ⟨M, hM, rfl⟩
    obtain ⟨x, hx, hMx⟩ := h M hM
    refine ⟨_, ⟨x, hx, rfl⟩, ?_⟩
    show Quotient.mk _ ((S x).map π) = _
    rw [← hMx]
    unfold pslPreimage
    rw [Subgroup.map_comap_eq_self_of_surjective hsurj]
  exact (Set.ncard_le_ncard hsub (hY.image F)).trans
    (Set.ncard_image_le hY)

/-- A `GL_n(K)`-orbit on which the scalars act trivially contains at most `n` orbits of
`SL_n(K)` (acting through `Matrix.SpecialLinearGroup.toGL`). -/
theorem ncard_slOrbits_le [Fintype K] [DecidableEq K] (hn : 1 ≤ n) {X : Type*}
    [MulAction (GL (Fin n) K) X]
    (x : X) (hscalar : ∀ c : Kˣ, (Matrix.GeneralLinearGroup.scalar (Fin n) c) • x = x) :
    Set.ncard ((Quotient.mk (MulAction.orbitRel
        (Matrix.SpecialLinearGroup.toGL : SpecialLinearGroup (Fin n) K →* GL (Fin n) K).range X))
      '' MulAction.orbit (GL (Fin n) K) x) ≤ n := by
  classical
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set R := (Matrix.SpecialLinearGroup.toGL : SpecialLinearGroup (Fin n) K →* GL (Fin n) K).range
    with hR
  have hmemR : ∀ s : GL (Fin n) K, s ∈ R ↔ Matrix.GeneralLinearGroup.det s = 1 := by
    intro s
    rw [hR, Matrix.SpecialLinearGroup.range_toGL_eq_ker_det]
    exact MonoidHom.mem_ker
  -- key: same class if determinants differ by an `n`-th power of a scalar
  have key : ∀ (g h : GL (Fin n) K) (c : Kˣ),
      Matrix.GeneralLinearGroup.det g = Matrix.GeneralLinearGroup.det h *
        Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.scalar (Fin n) c) →
      (Quotient.mk (MulAction.orbitRel R X) (g • x)) =
        Quotient.mk (MulAction.orbitRel R X) (h • x) := by
    intro g h c hgh
    have hs : g * (h * Matrix.GeneralLinearGroup.scalar (Fin n) c)⁻¹ ∈ R := by
      rw [hmemR]; simp [hgh]
    apply Quotient.sound
    refine ⟨⟨_, hs⟩, ?_⟩
    show (g * (h * Matrix.GeneralLinearGroup.scalar (Fin n) c)⁻¹) • (h • x) = g • x
    have e : g = (g * (h * Matrix.GeneralLinearGroup.scalar (Fin n) c)⁻¹) * h *
        Matrix.GeneralLinearGroup.scalar (Fin n) c := by simp [mul_assoc]
    calc _ = (g * (h * Matrix.GeneralLinearGroup.scalar (Fin n) c)⁻¹) •
          (h • (Matrix.GeneralLinearGroup.scalar (Fin n) c • x)) := by rw [hscalar]
      _ = ((g * (h * Matrix.GeneralLinearGroup.scalar (Fin n) c)⁻¹) * h *
          Matrix.GeneralLinearGroup.scalar (Fin n) c) • x := by simp only [mul_smul]
      _ = g • x := by rw [← e]
  obtain ⟨G, hG⟩ : ∃ G : Kˣ → GL (Fin n) K, ∀ a, Matrix.GeneralLinearGroup.det (G a) = a :=
    ⟨fun a => (Matrix.GeneralLinearGroup.det_surjective a).choose,
      fun a => (Matrix.GeneralLinearGroup.det_surjective a).choose_spec⟩
  let F : Kˣ → Quotient (MulAction.orbitRel R X) := fun a => Quotient.mk _ (G a • x)
  let P := (powMonoidHom n : Kˣ →* Kˣ).range
  have hFP : ∀ a : Kˣ, F (Quotient.out (QuotientGroup.mk a : Kˣ ⧸ P)) = F a := by
    intro a
    obtain ⟨⟨p, c, rfl⟩, hc⟩ := QuotientGroup.mk_out_eq_mul P a
    rw [hc]
    refine key _ _ c ?_
    rw [hG, hG, Matrix.GeneralLinearGroup.det_scalar]
    simp
  have hsub : (Quotient.mk (MulAction.orbitRel R X)) '' MulAction.orbit (GL (Fin n) K) x ⊆
      (fun q : Kˣ ⧸ P => F q.out) '' Set.univ := by
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    refine ⟨QuotientGroup.mk (Matrix.GeneralLinearGroup.det g), trivial, ?_⟩
    simp only
    rw [hFP]
    exact (key g (G _) 1 (by simp [hG])).symm
  haveI : IsCyclic Kˣ := inferInstance
  have hidx : P.index ≤ n := by
    have := IsCyclic.index_powMonoidHom_range (G := Kˣ) n
    have h2 : P.index = (Nat.card Kˣ).gcd n := this
    rw [h2]
    exact Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)
  calc _ ≤ Set.ncard ((fun q : Kˣ ⧸ P => F q.out) '' Set.univ) :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ Set.ncard (Set.univ : Set (Kˣ ⧸ P)) := Set.ncard_image_le (Set.toFinite _)
    _ = P.index := by rw [Set.ncard_univ]; rfl
    _ ≤ n := hidx

end RandomGeneration
