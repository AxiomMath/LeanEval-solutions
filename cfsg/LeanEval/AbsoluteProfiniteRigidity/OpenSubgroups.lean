module

public import LeanEval.AbsoluteProfiniteRigidity.Basic
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Algebra.Group.Basic

/-!
# Open subgroups of the profinite completion (node C1)

Generic lemmas about a dense homomorphism `η : G →* P` into a topological group, then the
correspondence between finite-index subgroups of `G` and open subgroups of `Ĝ`.
-/

@[expose] public section

set_option autoImplicit false

namespace AbsoluteProfiniteRigidity.Submission

section Generic

variable {G P : Type} [Group G] [Group P] [TopologicalSpace P] [IsTopologicalGroup P]

/-- Membership in a conjugate subgroup `U.map (conj a)`. -/
theorem mem_map_conj_iff {Q : Type} [Group Q] (U : Subgroup Q) (a y : Q) :
    y ∈ U.map (MulAut.conj a).toMonoidHom ↔ a⁻¹ * y * a ∈ U := by
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa [mul_assoc] using hx
  · intro h
    refine ⟨a⁻¹ * y * a, h, ?_⟩
    simp [mul_assoc]

/-- A dense homomorphism has `comap` of an open subgroup of the same index. -/
theorem index_comap_of_denseRange (η : G →* P) (hη : DenseRange η) (U : Subgroup P)
    (hU : IsOpen (U : Set P)) : (U.comap η).index = U.index := by
  unfold Subgroup.index
  apply Nat.card_congr
  refine Equiv.ofBijective
    (Quotient.map' η (fun a b h => ?_) : G ⧸ U.comap η → P ⧸ U) ⟨?_, ?_⟩
  · rw [QuotientGroup.leftRel_apply] at h ⊢
    simpa using h
  · intro a b
    induction a using Quotient.inductionOn'
    induction b using Quotient.inductionOn'
    intro h
    have h' := Quotient.exact' h
    rw [QuotientGroup.leftRel_apply] at h'
    apply Quotient.sound'
    rw [QuotientGroup.leftRel_apply]
    simpa using h'
  · intro q
    induction q using Quotient.inductionOn' with | _ p => ?_
    have hopen : IsOpen {x : P | p⁻¹ * x ∈ U} :=
      hU.preimage (continuous_const.mul continuous_id)
    obtain ⟨g, hg⟩ := hη.exists_mem_open hopen ⟨p, by simpa using U.one_mem⟩
    refine ⟨Quotient.mk'' g, ?_⟩
    show (Quotient.mk'' (η g) : P ⧸ U) = Quotient.mk'' p
    apply Quotient.sound'
    rw [QuotientGroup.leftRel_apply]
    simpa using U.inv_mem hg

/-- If `η` has dense range and `U` is open, the closure of `η(η⁻¹ U)` is `U`. -/
theorem closure_map_comap_of_denseRange (η : G →* P) (hη : DenseRange η) (U : Subgroup P)
    (hU : IsOpen (U : Set P)) : ((U.comap η).map η).topologicalClosure = U := by
  apply le_antisymm
  · apply Subgroup.topologicalClosure_minimal
    · rintro _ ⟨g, hg, rfl⟩
      exact hg
    · exact Subgroup.isClosed_of_isOpen U hU
  · intro u hu
    rw [← SetLike.mem_coe, Subgroup.topologicalClosure_coe, mem_closure_iff]
    intro o ho hou
    obtain ⟨g, hg⟩ := hη.exists_mem_open (ho.inter hU) ⟨u, hou, hu⟩
    exact ⟨η g, hg.1, g, hg.2, rfl⟩

/-- Every conjugate of an open subgroup by a point of `P` is conjugate by an element of the dense image `η(G)`. -/
theorem exists_conj_eq_of_denseRange (η : G →* P) (hη : DenseRange η) (U : Subgroup P)
    (hU : IsOpen (U : Set P)) (p : P) :
    ∃ g : G, U.map (MulAut.conj (η g)).toMonoidHom = U.map (MulAut.conj p).toMonoidHom := by
  have hopen : IsOpen {x : P | p⁻¹ * x ∈ U} :=
    hU.preimage (continuous_const.mul continuous_id)
  obtain ⟨g, hg⟩ := hη.exists_mem_open hopen ⟨p, by simpa using U.one_mem⟩
  refine ⟨g, ?_⟩
  ext y
  rw [mem_map_conj_iff, mem_map_conj_iff]
  have hg' : p⁻¹ * η g ∈ U := hg
  obtain ⟨u, hu, hc⟩ : ∃ u ∈ U, η g = p * u := ⟨p⁻¹ * η g, hg', by simp⟩
  rw [hc]
  have key : (p * u)⁻¹ * y * (p * u) = u⁻¹ * (p⁻¹ * y * p) * u := by group
  rw [key]
  constructor
  · intro h
    have := U.mul_mem (U.mul_mem hu h) (U.inv_mem hu)
    simpa [mul_assoc] using this
  · intro h
    exact U.mul_mem (U.mul_mem (U.inv_mem hu) h) hu

end Generic

section Completion

variable (G : Type) [Group G]

/-- The canonical map `G → Ĝ`. -/
noncomputable def eta : G →* profiniteCompletion G where
  toFun := ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The coordinate projection `Ĝ → G ⧸ N`. -/
noncomputable def proj (N : FiniteIndexNormalSubgroup G) :
    profiniteCompletion G →* G ⧸ N.toSubgroup where
  toFun x := x.1 N
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The projection of `eta g` to the finite quotient `G/N` is the class of `g`. -/
theorem proj_eta (N : FiniteIndexNormalSubgroup G) (g : G) :
    proj G N (eta G g) = (g : G ⧸ N.toSubgroup) := rfl

/-- Fibres of the projection `proj G N` are open. -/
theorem isOpen_proj_fiber (N : FiniteIndexNormalSubgroup G) (a : G ⧸ N.toSubgroup) :
    IsOpen (proj G N ⁻¹' {a}) := by
  have h : Continuous (fun x : profiniteCompletion G => x.1 N) :=
    (continuous_apply N).comp continuous_subtype_val
  exact h.isOpen_preimage _ (by
    first | exact isOpen_discrete _ | (haveI : DiscreteTopology ((ProfiniteGrp.ProfiniteCompletion.diagram (GrpCat.of G)).obj N) := ⟨rfl⟩; exact isOpen_discrete _) | trivial | (show IsOpen (_ : Set (G ⧸ N.toSubgroup)); exact (isOpen_discrete (s := (⊥ : TopologicalSpace (G ⧸ N.toSubgroup))) _)))

/-- The image of `G` in its profinite completion is dense. -/
theorem denseRange_eta : DenseRange (eta G) :=
  ProfiniteGrp.ProfiniteCompletion.denseRange (GrpCat.of G)

/-- Points of the profinite completion are determined by their finite-quotient projections. -/
theorem proj_ext {x y : profiniteCompletion G} (h : ∀ N, proj G N x = proj G N y) : x = y :=
  Subtype.ext (funext h)

/-- Compatibility of the projections `proj` with the transition maps between finite quotients. -/
theorem proj_compat {N M : FiniteIndexNormalSubgroup G} (hNM : N ≤ M) (x : profiniteCompletion G) :
    proj G M x = QuotientGroup.map N.toSubgroup M.toSubgroup (MonoidHom.id G) hNM (proj G N x) :=
  (x.2 (CategoryTheory.homOfLE hNM)).symm

/-- Every homomorphism from `G` to a profinite group extends to a continuous homomorphism on `Ĝ`. -/
theorem exists_lift {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (f : G →* Q) :
    ∃ F : profiniteCompletion G →* Q, Continuous F ∧ ∀ g, F (eta G g) = f g := by
  let L := ProfiniteGrp.ProfiniteCompletion.lift (G := GrpCat.of G) (P := ProfiniteGrp.of Q)
    (GrpCat.ofHom f)
  refine ⟨L.hom.toMonoidHom, L.hom.continuous_toFun, fun g => ?_⟩
  have := ProfiniteGrp.ProfiniteCompletion.lift_eta (G := GrpCat.of G) (P := ProfiniteGrp.of Q)
    (GrpCat.ofHom f)
  exact congrArg (fun φ => φ.hom g) this

/-- The normal core of a finite-index subgroup, as a finite-index normal subgroup. -/
noncomputable def coreFI (A : Subgroup G) [A.FiniteIndex] : FiniteIndexNormalSubgroup G :=
  { toSubgroup := A.normalCore }

/-- The normal core of a finite-index subgroup lies in the subgroup. -/
theorem coreFI_le (A : Subgroup G) [A.FiniteIndex] : (coreFI G A).toSubgroup ≤ A :=
  Subgroup.normalCore_le A

/-- For `A` of finite index there is an open subgroup `U` of `Ĝ` with `η⁻¹ U = A`, normal if
`A` is. -/
theorem exists_open_comap (A : Subgroup G) [A.FiniteIndex] :
    ∃ U : Subgroup (profiniteCompletion G), IsOpen (U : Set (profiniteCompletion G)) ∧
      U.comap (eta G) = A ∧ (A.Normal → U.Normal) := by
  set N := coreFI G A with hN
  have hNA : N.toSubgroup ≤ A := coreFI_le G A
  refine ⟨(A.map (QuotientGroup.mk' N.toSubgroup)).comap (proj G N), ?_, ?_, ?_⟩
  · have : ((A.map (QuotientGroup.mk' N.toSubgroup)).comap (proj G N) : Set _) =
        ⋃ a ∈ (A.map (QuotientGroup.mk' N.toSubgroup) : Set (G ⧸ N.toSubgroup)),
          proj G N ⁻¹' {a} := by
      ext x; simp [eq_comm]
    rw [this]
    exact isOpen_biUnion fun a _ => isOpen_proj_fiber G N a
  · ext g
    simp only [Subgroup.mem_comap]
    change (g : G ⧸ N.toSubgroup) ∈ A.map (QuotientGroup.mk' N.toSubgroup) ↔ g ∈ A
    have h : g ∈ (A.map (QuotientGroup.mk' N.toSubgroup)).comap (QuotientGroup.mk' N.toSubgroup) ↔
        g ∈ A := by
      rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr hNA]
    exact h
  · intro hA
    haveI : (A.map (QuotientGroup.mk' N.toSubgroup)).Normal :=
      Subgroup.Normal.map hA _ (QuotientGroup.mk'_surjective _)
    exact Subgroup.Normal.comap inferInstance _

/-- The closure of `η(A)` in `Ĝ`. -/
noncomputable def cl (A : Subgroup G) : Subgroup (profiniteCompletion G) :=
  (A.map (eta G)).topologicalClosure

/-- Specification of `cl G A`: it is open, pulls back to `A`, and is normal iff `A` is. -/
theorem cl_spec (A : Subgroup G) [A.FiniteIndex] :
    IsOpen (cl G A : Set (profiniteCompletion G)) ∧ (cl G A).comap (eta G) = A ∧
      (A.Normal ↔ (cl G A).Normal) := by
  obtain ⟨U, hU, hc, hn⟩ := exists_open_comap G A
  have h : cl G A = U := by
    rw [cl, ← hc]; exact closure_map_comap_of_denseRange _ (denseRange_eta G) U hU
  rw [h]
  exact ⟨hU, hc, hn, fun h => hc ▸ Subgroup.Normal.comap h _⟩

/-- The closure construction recovers an open subgroup `V` from its pullback to `G`. -/
theorem cl_comap (V : Subgroup (profiniteCompletion G)) (hV : IsOpen (V : Set (profiniteCompletion G))) :
    cl G (V.comap (eta G)) = V :=
  closure_map_comap_of_denseRange _ (denseRange_eta G) V hV

/-- The pullback of an open subgroup of `Ĝ` to `G` has finite index. -/
theorem finiteIndex_comap (V : Subgroup (profiniteCompletion G)) (hV : IsOpen (V : Set (profiniteCompletion G))) :
    (V.comap (eta G)).FiniteIndex := by
  refine ⟨?_⟩
  rw [index_comap_of_denseRange _ (denseRange_eta G) V hV]
  haveI := Subgroup.quotient_finite_of_isOpen V hV
  exact Subgroup.index_ne_zero_of_finite

/-- The open subgroup `cl G A` has the same index as `A`. -/
theorem index_cl (A : Subgroup G) [A.FiniteIndex] : (cl G A).index = A.index := by
  obtain ⟨h1, h2, -⟩ := cl_spec G A
  conv_rhs => rw [← h2]
  exact (index_comap_of_denseRange _ (denseRange_eta G) _ h1).symm

/-- Inclusion of finite-index subgroups is detected after passing to `cl`. -/
theorem le_iff_cl_le (A A' : Subgroup G) [A.FiniteIndex] [A'.FiniteIndex] :
    A ≤ A' ↔ cl G A ≤ cl G A' := by
  obtain ⟨-, h2, -⟩ := cl_spec G A
  obtain ⟨-, h2', -⟩ := cl_spec G A'
  constructor
  · intro h
    exact Subgroup.topologicalClosure_mono (Subgroup.map_mono h)
  · intro h
    rw [← h2, ← h2']
    exact Subgroup.comap_mono h

/-- Pulling back a conjugate of `V` by `eta g` is the conjugate by `g` of the pullback. -/
theorem mem_comap_map_conj (V : Subgroup (profiniteCompletion G)) (g : G) :
    (V.map (MulAut.conj (eta G g)).toMonoidHom).comap (eta G) =
      (V.comap (eta G)).map (MulAut.conj g).toMonoidHom := by
  ext x
  rw [Subgroup.mem_comap, mem_map_conj_iff, mem_map_conj_iff]
  simp [map_mul, map_inv]

/-- Conjugates of an open subgroup are open. -/
theorem isOpen_map_conj (V : Subgroup (profiniteCompletion G)) (hV : IsOpen (V : Set (profiniteCompletion G)))
    (p : profiniteCompletion G) : IsOpen ((V.map (MulAut.conj p).toMonoidHom : Subgroup (profiniteCompletion G)) : Set (profiniteCompletion G)) := by
  have : (V.map (MulAut.conj p).toMonoidHom : Set (profiniteCompletion G)) =
      (fun y => p⁻¹ * y * p) ⁻¹' V := by
    ext y; exact mem_map_conj_iff V p y
  rw [this]
  exact hV.preimage ((continuous_const.mul continuous_id).mul continuous_const)

/-- Finite-index subgroups are conjugate in `G` iff their closures are conjugate in `Ĝ`. -/
theorem conj_iff_cl (A A' : Subgroup G) [A.FiniteIndex] [A'.FiniteIndex] :
    (∃ g : G, A' = A.map (MulAut.conj g).toMonoidHom) ↔
      ∃ p : profiniteCompletion G, cl G A' = (cl G A).map (MulAut.conj p).toMonoidHom := by
  obtain ⟨hO, hc, -⟩ := cl_spec G A
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨eta G g, ?_⟩
    have := cl_comap G _ (isOpen_map_conj G _ hO (eta G g))
    rw [mem_comap_map_conj, hc] at this
    exact this
  · rintro ⟨p, hp⟩
    obtain ⟨g, hg⟩ := exists_conj_eq_of_denseRange (eta G) (denseRange_eta G) _ hO p
    refine ⟨g, ?_⟩
    obtain ⟨-, hc', -⟩ := cl_spec G A'
    rw [← hc', hp, ← hg, mem_comap_map_conj, hc]

/-- Two maps from `Ĝ` with open fibres that agree on the dense image of `X` are equal. -/
theorem eq_of_fibers_open {X S : Type} [Group X] (f g : profiniteCompletion X → S)
    (hf : ∀ c, IsOpen (f ⁻¹' {c})) (hg : ∀ c, IsOpen (g ⁻¹' {c}))
    (h : ∀ a, f (eta X a) = g (eta X a)) : f = g := by
  funext x
  obtain ⟨a, ha⟩ := (denseRange_eta X).exists_mem_open ((hf (f x)).inter (hg (g x))) ⟨x, rfl, rfl⟩
  have h1 : f (eta X a) = f x := ha.1
  have h2 : g (eta X a) = g x := ha.2
  rw [← h1, ← h2, h]

/-- A finite-index normal subgroup of `A ≤ G` contains the pullback of a finite-index normal
subgroup of `G`. -/
theorem exists_core_le (A : Subgroup G) [A.FiniteIndex] (M : FiniteIndexNormalSubgroup A) :
    ∃ N : FiniteIndexNormalSubgroup G, N.toSubgroup.comap A.subtype ≤ M.toSubgroup := by
  haveI : (M.toSubgroup.map A.subtype).FiniteIndex := by
    refine ⟨?_⟩
    rw [Subgroup.index_map_subtype]
    exact Nat.mul_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := M.toSubgroup))
      Subgroup.FiniteIndex.index_ne_zero
  haveI : (M.toSubgroup.map A.subtype).normalCore.FiniteIndex := Subgroup.finiteIndex_normalCore _
  refine ⟨{ toSubgroup := (M.toSubgroup.map A.subtype).normalCore }, ?_⟩
  intro x hx
  have : A.subtype x ∈ M.toSubgroup.map A.subtype := Subgroup.normalCore_le _ hx
  obtain ⟨y, hy, hyx⟩ := this
  have : y = x := Subtype.ext hyx
  exact this ▸ hy

/-- Post-composing a map with open fibres with any map of finite sets keeps the fibres open. -/
theorem isOpen_fiber_comp {X S₁ S₂ : Type} (p : X → S₁) [TopologicalSpace X]
    (hp : ∀ d, IsOpen (p ⁻¹' {d})) (φ : S₁ → S₂) (c : S₂) : IsOpen ((φ ∘ p) ⁻¹' {c}) := by
  have : (φ ∘ p) ⁻¹' {c} = ⋃ d ∈ φ ⁻¹' {c}, p ⁻¹' {d} := by
    ext x; simp
  rw [this]
  exact isOpen_biUnion fun d _ => hp d

section Sub

variable (A : Subgroup G) [A.FiniteIndex]

/-- Existence of the canonical continuous map `Â → Ĝ` for a subgroup `A ≤ G`. -/
theorem exists_theta : ∃ F : profiniteCompletion A →* profiniteCompletion G,
    Continuous F ∧ ∀ a, F (eta A a) = eta G a :=
  exists_lift A ((eta G).comp A.subtype)

/-- The canonical map `Â → Ĝ`. -/
noncomputable def theta : profiniteCompletion A →* profiniteCompletion G :=
  (exists_theta G A).choose

/-- The canonical map `theta : Â → Ĝ` is continuous. -/
theorem continuous_theta : Continuous (theta G A) := (exists_theta G A).choose_spec.1

/-- `theta` extends the inclusion `A → G`. -/
theorem theta_eta (a : A) : theta G A (eta A a) = eta G a := (exists_theta G A).choose_spec.2 a

/-- Compatibility of `theta` with the finite-quotient projections. -/
theorem proj_theta (N : FiniteIndexNormalSubgroup G) (x : profiniteCompletion A) :
    proj G N (theta G A x) =
      QuotientGroup.map (N.comap A.subtype).toSubgroup N.toSubgroup A.subtype (fun _ h => h)
        (proj A (N.comap A.subtype) x) := by
  have key := eq_of_fibers_open (X := A)
    (fun x => proj G N (theta G A x))
    ((QuotientGroup.map (N.comap A.subtype).toSubgroup N.toSubgroup A.subtype (fun _ h => h)) ∘
      proj A (N.comap A.subtype))
    (fun c => (continuous_theta G A).isOpen_preimage _
      (isOpen_proj_fiber G N c))
    (isOpen_fiber_comp _ (isOpen_proj_fiber A (N.comap A.subtype)) _)
    (fun a => by
      simp only [Function.comp, theta_eta]
      rfl)
  exact congrFun key x

/-- For a finite-index subgroup `A`, the map `theta : Â → Ĝ` is injective. -/
theorem theta_injective : Function.Injective (theta G A) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  -- for every `N`, the `A ∩ N`-coordinate of `x` is trivial
  have h1 : ∀ N : FiniteIndexNormalSubgroup G, proj A (N.comap A.subtype) x = 1 := by
    intro N
    have h := proj_theta G A N x
    rw [hx, map_one] at h
    have hinj : Function.Injective
        (QuotientGroup.map (N.comap A.subtype).toSubgroup N.toSubgroup A.subtype
          (fun _ h => h)) := by
      rw [injective_iff_map_eq_one]
      intro q hq
      induction q using QuotientGroup.induction_on with | _ a => ?_
      have hq' : ((a : G) : G ⧸ N.toSubgroup) = 1 := hq
      rw [QuotientGroup.eq_one_iff] at hq'
      rw [QuotientGroup.eq_one_iff]
      exact hq'
    exact hinj (by rw [← h, map_one])
  apply proj_ext
  intro M
  obtain ⟨N, hN⟩ := exists_core_le G A M
  rw [proj_compat A (show N.comap A.subtype ≤ M from hN) x, h1 N, map_one, map_one]

/-- The image of `theta` lies in the closure `cl G A`. -/
theorem theta_mem_cl (x : profiniteCompletion A) : theta G A x ∈ cl G A := by
  have hcl : IsClosed (theta G A ⁻¹' (cl G A : Set (profiniteCompletion G))) :=
    (Subgroup.isClosed_topologicalClosure _).preimage (continuous_theta G A)
  have hsub : Set.range (eta A) ⊆ theta G A ⁻¹' (cl G A : Set (profiniteCompletion G)) := by
    rintro _ ⟨a, rfl⟩
    show theta G A (eta A a) ∈ cl G A
    rw [theta_eta]
    exact subset_closure ⟨a, a.2, rfl⟩
  have := closure_minimal hsub hcl
  rw [(denseRange_eta A).closure_eq] at this
  exact this (Set.mem_univ x)

/-- The range of `theta` is `cl G A`. -/
theorem range_theta : (theta G A).range = cl G A := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact theta_mem_cl G A x
  · apply Subgroup.topologicalClosure_minimal
    · rintro _ ⟨a, ha, rfl⟩
      exact ⟨eta A ⟨a, ha⟩, theta_eta G A ⟨a, ha⟩⟩
    · exact (isCompact_range (continuous_theta G A)).isClosed

/-- For finite-index `A ≤ G`, `Â` is topologically isomorphic to the open subgroup `cl G A` of `Ĝ`. -/
theorem exists_completionEquiv : Nonempty (profiniteCompletion A ≃ₜ* cl G A) := by
  let F : profiniteCompletion A →* cl G A := (theta G A).codRestrict _ (theta_mem_cl G A)
  have hF : Continuous F := (continuous_theta G A).subtype_mk _
  have hinj : Function.Injective F := fun x y h =>
    theta_injective G A (congrArg Subtype.val h)
  have hsurj : Function.Surjective F := by
    rintro ⟨y, hy⟩
    rw [← range_theta G A] at hy
    obtain ⟨x, rfl⟩ := hy
    exact ⟨x, rfl⟩
  let e0 := MulEquiv.ofBijective F ⟨hinj, hsurj⟩
  have hh : Continuous e0.toEquiv := hF
  let h := hh.homeoOfEquivCompactToT2
  exact ⟨{ e0 with
    continuous_toFun := hF
    continuous_invFun := h.symm.continuous }⟩

end Sub

end Completion

section Equiv

variable {G H : Type} [Group G] [Group H]
  (e : profiniteCompletion G ≃ₜ* profiniteCompletion H)

/-- The image of a subgroup of `Ĝ` under `e`. -/
noncomputable def mapE (V : Subgroup (profiniteCompletion G)) : Subgroup (profiniteCompletion H) :=
  V.map e.toMulEquiv.toMonoidHom

/-- Membership in the image of a subgroup under the isomorphism `e`. -/
theorem mem_mapE (V : Subgroup (profiniteCompletion G)) (y : profiniteCompletion H) :
    y ∈ mapE e V ↔ e.symm y ∈ V := by
  unfold mapE
  exact Subgroup.mem_map_equiv

/-- `mapE e` preserves the index. -/
theorem index_mapE (V : Subgroup (profiniteCompletion G)) : (mapE e V).index = V.index :=
  Subgroup.index_map_equiv V e.toMulEquiv

/-- `mapE e` preserves openness. -/
theorem isOpen_mapE (V : Subgroup (profiniteCompletion G))
    (hV : IsOpen (V : Set (profiniteCompletion G))) :
    IsOpen ((mapE e V : Subgroup (profiniteCompletion H)) : Set (profiniteCompletion H)) := by
  have : ((mapE e V : Subgroup (profiniteCompletion H)) : Set (profiniteCompletion H)) =
      e.symm ⁻¹' (V : Set (profiniteCompletion G)) := by
    ext y; exact mem_mapE e V y
  rw [this]
  exact hV.preimage e.symm.continuous

/-- `mapE e.symm` is a left inverse of `mapE e`. -/
theorem mapE_symm (V : Subgroup (profiniteCompletion G)) : mapE e.symm (mapE e V) = V := by
  ext x
  rw [mem_mapE, mem_mapE]
  simp

/-- `mapE e` preserves and reflects inclusion. -/
theorem mapE_le_iff (V V' : Subgroup (profiniteCompletion G)) : mapE e V ≤ mapE e V' ↔ V ≤ V' := by
  constructor
  · intro h x hx
    have := h ((mem_mapE e V (e x)).2 (by simpa using hx))
    simpa [mem_mapE] using this
  · intro h y hy
    rw [mem_mapE] at hy ⊢
    exact h hy

/-- `mapE e` preserves and reflects normality. -/
theorem normal_mapE_iff (V : Subgroup (profiniteCompletion G)) :
    (mapE e V).Normal ↔ V.Normal := by
  constructor
  · intro h
    have : (mapE e.symm (mapE e V)).Normal :=
      Subgroup.Normal.map h e.symm.toMulEquiv.toMonoidHom e.symm.toMulEquiv.surjective
    rwa [mapE_symm] at this
  · intro h
    exact Subgroup.Normal.map h e.toMulEquiv.toMonoidHom e.toMulEquiv.surjective

/-- `mapE e` carries conjugates to conjugates. -/
theorem mapE_conj (V : Subgroup (profiniteCompletion G)) (p : profiniteCompletion G) :
    mapE e (V.map (MulAut.conj p).toMonoidHom) =
      (mapE e V).map (MulAut.conj (e p)).toMonoidHom := by
  ext y
  rw [mem_mapE, mem_map_conj_iff, mem_map_conj_iff, mem_mapE]
  simp

/-- `e` restricts to a topological isomorphism between a subgroup and its image. -/
noncomputable def restrictE (V : Subgroup (profiniteCompletion G)) :
    V ≃ₜ* mapE e V where
  toMulEquiv := e.toMulEquiv.subgroupMap V
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    have h : Continuous (fun y : mapE e V =>
        (⟨e.symm y.1, (mem_mapE e V y.1).1 y.2⟩ : V)) :=
      (e.symm.continuous.comp continuous_subtype_val).subtype_mk _
    refine h.congr fun y => Subtype.ext ?_
    have h1 := congrArg Subtype.val ((e.toMulEquiv.subgroupMap V).apply_symm_apply y)
    have h2 : e.toMulEquiv (((e.toMulEquiv.subgroupMap V).symm y : V) : profiniteCompletion G) =
        y.1 := h1
    show e.symm y.1 = (((e.toMulEquiv.subgroupMap V).symm y : V) : profiniteCompletion G)
    rw [← h2]
    exact e.toMulEquiv.symm_apply_apply _

/-- Subgroups matched under `mapE e` have topologically isomorphic underlying groups. -/
theorem exists_restrictE (V : Subgroup (profiniteCompletion G)) (W : Subgroup (profiniteCompletion H))
    (h : mapE e V = W) : Nonempty (V ≃ₜ* W) := by
  subst h
  exact ⟨restrictE e V⟩

/-- The finite-index subgroup of `H` corresponding to `A` under `e`. -/
noncomputable def PhiFun (A : {A : Subgroup G // A.FiniteIndex}) :
    {B : Subgroup H // B.FiniteIndex} :=
  ⟨(mapE e (cl G A.1)).comap (eta H), by
    haveI := A.2
    exact finiteIndex_comap H _ (isOpen_mapE e _ (cl_spec G A.1).1)⟩

/-- `cl` of the corresponding subgroup `PhiFun e A` is `mapE e (cl G A)`. -/
theorem cl_PhiFun (A : {A : Subgroup G // A.FiniteIndex}) :
    cl H (PhiFun e A).1 = mapE e (cl G A.1) := by
  haveI := A.2
  exact cl_comap H _ (isOpen_mapE e _ (cl_spec G A.1).1)

/-- `PhiFun e.symm` is a left inverse of `PhiFun e`. -/
theorem PhiFun_symm (A : {A : Subgroup G // A.FiniteIndex}) :
    PhiFun e.symm (PhiFun e A) = A := by
  apply Subtype.ext
  haveI := A.2
  show (mapE e.symm (cl H (PhiFun e A).1)).comap (eta G) = A.1
  rw [cl_PhiFun, mapE_symm]
  exact (cl_spec G A.1).2.1

end Equiv

end AbsoluteProfiniteRigidity.Submission
