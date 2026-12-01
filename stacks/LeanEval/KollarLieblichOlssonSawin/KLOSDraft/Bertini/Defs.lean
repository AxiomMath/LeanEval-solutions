module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.Divisor
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.Setup
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Setup
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassOfSection
public import StacksFrontier.AlgebraicGeometry.Variety.Bertini.VanishingLinearSystem
public import StacksFrontier.AlgebraicGeometry.AmpleSectionConnected.Connected

set_option maxSynthPendingDepth 3

/-!
# Linear systems and "general members" (Bertini cluster, book 10.1)

A (possibly incomplete, finite-dimensional) linear system on a `k`-scheme `X` is a `k`-subspace
`V ⊆ Γ(X, L)` of the global sections of an invertible `𝒪_X`-module `L`
(`Stacks.Bertini.globalSections k f L`, the representation used by `StacksDraft`'s Bertini files,
e.g. `Stacks.SectionsVanishingOnSubscheme.vanishingSections`). The member attached to `s ∈ V` is
its zero scheme `Z(s)` (`Stacks.Chow.zeroSchemeOfSection`), whose underlying set is
`KLOS.Bertini.zeroLocus L s`.

* `IsGeneral V P`: *general* members of `V` satisfy `P`: there is a nonzero polynomial function `F`
  on `V` (in coordinates w.r.t. `Module.finBasis`) such that `P s` holds whenever `F(s) ≠ 0`. Over an
  infinite field the nonvanishing locus of `F ≠ 0` has points, and finitely many such conditions
  hold simultaneously (`IsGeneral.and`); this is "`P` holds on a dense open subset of `|V|`".
* `IsBaseFree V`: `V` generates `L` at every point (no base points).
* `IsMobile V`: `V` has no fixed component: no prime divisor lies in all members.
* `ImageDimGE r V`: the rational map `φ_V : X ⇢ ℙ(V^∨)` has image of dimension `≥ r`: some
  `r` of the ratios `s_i/s_0 ∈ K(X)` are algebraically independent over `k`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow

universe u

namespace KLOS.Bertini

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- The zero locus (underlying closed set of the zero scheme) of a global section. -/
def zeroLocus (L : X.Modules) (s : Γ(L, ⊤)) : Set X := (zeroSchemeOfSection X L s).support

/-- The zero locus of a global section as a closed subscheme (the member `Z(s)` of the linear
system). -/
abbrev zeroSubscheme (L : X.Modules) (s : Γ(L, ⊤)) : Scheme.{u} := (zeroSchemeOfSection X L s).subscheme

/-- Coordinates of an element of a finite-dimensional space (w.r.t. a fixed basis). -/
def coords {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V] (s : V) :
    Fin (Module.finrank k V) → k := fun i => (Module.finBasis k V).repr s i

/-- "General members of the linear system `V` satisfy `P`": there is a nonzero polynomial `F` on
`V` with `P s` for all `s` with `F(s) ≠ 0` (i.e. `P` holds on a nonempty Zariski open of `|V|`). -/
def IsGeneral {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V] (P : V → Prop) :
    Prop :=
  ∃ F : MvPolynomial (Fin (Module.finrank k V)) k, F ≠ 0 ∧
    ∀ s : V, MvPolynomial.eval (coords s) F ≠ 0 → P s

section Basis
open MvPolynomial in

theorem exists_poly_of_basis {k V ι ι' : Type*} [Field k] [AddCommGroup V] [Module k V]
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']
    (b : Module.Basis ι k V) (b' : Module.Basis ι' k V)
    (F : MvPolynomial ι' k) (hF : F ≠ 0) :
    ∃ G : MvPolynomial ι k, G ≠ 0 ∧ ∀ s, eval (b.repr s) G = eval (b'.repr s) F := by
  let A : ι' → MvPolynomial ι k := fun i' => ∑ j, C (b'.repr (b j) i') * X j
  let B : ι → MvPolynomial ι' k := fun j => ∑ i', C (b.repr (b' i') j) * X i'
  have key : ∀ i' l, ∑ j, b'.repr (b j) i' * b.repr (b' l) j = if i' = l then 1 else 0 := by
    intro i' l
    have h1 : b' l = ∑ j, b.repr (b' l) j • b j := by
      conv_lhs => rw [← b.sum_repr (b' l)]
    have h2 := congrArg (fun v => b'.repr v i') h1
    simp only [map_sum, map_smul, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul, Module.Basis.repr_self] at h2
    rw [Finsupp.single_apply] at h2
    calc ∑ j, b'.repr (b j) i' * b.repr (b' l) j
        = ∑ c, b.repr (b' l) c * b'.repr (b c) i' := Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
      _ = if l = i' then 1 else 0 := h2.symm
      _ = if i' = l then 1 else 0 := if_congr eq_comm rfl rfl
  refine ⟨bind₁ A F, ?_, ?_⟩
  · intro hG
    have : bind₁ B (bind₁ A F) = F := by
      rw [bind₁_bind₁]
      have : ∀ i', bind₁ B (A i') = X i' := by
        intro i'
        simp only [A, map_sum, map_mul, bind₁_C_right, bind₁_X_right, B]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        have : ∀ l, ∑ x, C ((b'.repr (b x)) i') * (C ((b.repr (b' l)) x) * (X l : MvPolynomial ι' k))
            = if i' = l then X l else 0 := by
          intro l
          have := key i' l
          calc _ = C (∑ x, (b'.repr (b x)) i' * (b.repr (b' l)) x) * (X l : MvPolynomial ι' k) := by
                simp [map_sum, Finset.sum_mul, mul_assoc]
            _ = _ := by rw [this]; split_ifs <;> simp
        simp_rw [this]
        simp
      simp only [this, bind₁_X_left, AlgHom.id_apply]
    rw [hG] at this
    simp at this
    exact hF this.symm
  · intro s
    have h : ∀ i', eval (b.repr s) (A i') = b'.repr s i' := by
      intro i'
      have h1 : s = ∑ j, b.repr s j • b j := by
        conv_lhs => rw [← b.sum_repr s]
      have h2 := congrArg (fun v => b'.repr v i') h1
      simp only [map_sum, map_smul, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.smul_apply,
        smul_eq_mul] at h2
      simp only [A, map_sum, map_mul, eval_C, eval_X]
      rw [h2]
      exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    have := eval₂Hom_bind₁ (RingHom.id k) (b.repr s) A F
    change eval (b.repr s) (bind₁ A F) = eval (b'.repr s) F
    rw [show eval (b.repr s) = eval₂Hom (RingHom.id k) (b.repr s) from rfl, this]
    have h' : (fun i' => (eval₂Hom (RingHom.id k) (b.repr s)) (A i')) = b'.repr s :=
      funext h
    rw [h']
    rfl

open MvPolynomial in
/-- `IsGeneral` is invariant under linear equivalences (change of coordinates). -/
theorem IsGeneral.of_linearEquiv {V W : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W] (e : V ≃ₗ[k] W) {P : W → Prop}
    (h : IsGeneral (k := k) P) : IsGeneral (k := k) (fun v => P (e v)) := by
  classical
  obtain ⟨F, hF, hP⟩ := h
  obtain ⟨G, hG, hGe⟩ := exists_poly_of_basis (Module.finBasis k V)
    ((Module.finBasis k W).map e.symm) F hF
  refine ⟨G, hG, fun v hv => hP (e v) ?_⟩
  have : eval (coords v) G = eval (coords (e v)) F := by
    have h2 := hGe v
    rw [Module.Basis.map_repr] at h2
    exact h2
  rwa [← this]
end Basis

theorem IsGeneral.mono {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {P Q : V → Prop} (h : IsGeneral (k := k) P) (hPQ : ∀ s, P s → Q s) : IsGeneral (k := k) Q := by
  obtain ⟨F, hF, hP⟩ := h
  exact ⟨F, hF, fun s hs => hPQ s (hP s hs)⟩

theorem IsGeneral.and {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {P Q : V → Prop} (hP : IsGeneral (k := k) P) (hQ : IsGeneral (k := k) Q) :
    IsGeneral (k := k) (fun s => P s ∧ Q s) := by
  obtain ⟨F, hF, hFP⟩ := hP
  obtain ⟨G, hG, hGQ⟩ := hQ
  refine ⟨F * G, mul_ne_zero hF hG, fun s hs => ?_⟩
  rw [map_mul] at hs
  exact ⟨hFP s (left_ne_zero_of_mul hs), hGQ s (right_ne_zero_of_mul hs)⟩

theorem IsGeneral.forall_finite {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {ι : Type*} [Finite ι] {P : ι → V → Prop} (h : ∀ i, IsGeneral (k := k) (P i)) :
    IsGeneral (k := k) (fun s => ∀ i, P i s) := by
  classical
  choose F hF hP using h
  haveI := Fintype.ofFinite ι
  refine ⟨∏ i, F i, Finset.prod_ne_zero_iff.mpr fun i _ => hF i, fun s hs i => hP i s ?_⟩
  rw [map_prod] at hs
  exact (Finset.prod_ne_zero_iff.mp hs) i (Finset.mem_univ i)

theorem isGeneral_true {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (P : V → Prop) (h : ∀ s, P s) : IsGeneral (k := k) P :=
  ⟨1, one_ne_zero, fun s _ => h s⟩

/-- Over an infinite field a general condition has a solution. -/
theorem IsGeneral.exists [Infinite k] {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {P : V → Prop} (h : IsGeneral (k := k) P) : ∃ s, P s := by
  obtain ⟨F, hF, hP⟩ := h
  have : ∃ c : Fin (Module.finrank k V) → k, MvPolynomial.eval c F ≠ 0 := by
    by_contra hcon
    exact hF (MvPolynomial.funext fun c => by simpa using not_not.mp (not_exists.mp hcon c))
  obtain ⟨c, hc⟩ := this
  refine ⟨(Module.finBasis k V).equivFun.symm c, hP _ ?_⟩
  have : coords ((Module.finBasis k V).equivFun.symm c) = c := by
    funext i
    simp [coords, Finsupp.single_apply]
  rwa [this]

/-- Linear system: a `k`-subspace of the global sections of `L`. -/
abbrev LinSys (L : X.Modules) : Type _ := Submodule k (Stacks.Bertini.globalSections k f L)

variable {f}

/-- The underlying global section of a member of the linear system. -/
def sec {L : X.Modules} {V : LinSys f L} (s : V) : Γ(L, ⊤) :=
  show Γ(L, ⊤) from (s : Stacks.Bertini.globalSections k f L)

/-- The underlying closed set of the member `Z(s)`, `s ∈ V`. -/
def locus {L : X.Modules} {V : LinSys f L} (s : V) : Set X := zeroLocus L (sec s)

/-- No base points: the sections of `V` generate `L` at every point of `X`. -/
def IsBaseFree {L : X.Modules} (V : LinSys f L) : Prop :=
  ∀ x : X, ∃ s ∈ V, x ∉ zeroLocus L s

/-- No fixed component (`X` integral): every codimension-one point is off some member. -/
def IsMobile {L : X.Modules} (V : LinSys f L) : Prop :=
  ∀ y : KLOS.CodimOne X, ∃ s ∈ V, y.1 ∉ zeroLocus L s

/-- The rational map `φ_V : X ⇢ ℙ(V^∨)` has image of dimension `≥ r` (`X` integral): there are
`t, s₁, …, s_r ∈ V`, with `t` not vanishing at the generic point, and an open `U ∋ η` on which
`s_i|_U = g_i · t|_U` with `g_i ∈ Γ(X, U)` whose germs `s_i/t ∈ K(X)` are algebraically independent
over `k`. (The transcendence degree of the field generated by all ratios is `dim φ_V(X)`.) -/
def ImageDimGE [IrreducibleSpace X] {L : X.Modules} (r : ℕ) (V : LinSys f L) : Prop :=
  letI := KLOS.functionFieldAlgebra f
  ∃ t ∈ V, genericPoint X ∉ zeroLocus L t ∧ ∃ (U : X.Opens) (hU : genericPoint X ∈ U)
    (s : Fin r → Γ(L, ⊤)) (_ : ∀ i, s i ∈ V) (g : Fin r → Γ(X, U)),
    (∀ i, g i • L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op t = L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (s i)) ∧
    AlgebraicIndependent k (fun i => X.presheaf.germ U (genericPoint X) hU (g i) : Fin r → X.functionField)

section Schemes

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- The intersection `Z ∩ Z(s₁) ∩ ⋯ ∩ Z(s_r)` of a closed subscheme `Z` with the members
`Z(s_i)` (ideal sheaf `I_Z + (s_1, …, s_r)`). -/
def cut (Z : X.IdealSheafData) {r : ℕ} (L : Fin r → X.Modules) (s : ∀ i, Γ(L i, ⊤)) :
    X.IdealSheafData :=
  Z ⊔ Finset.univ.sup fun i => zeroSchemeOfSection X (L i) (s i)

/-- The open subscheme `Y ∖ W` of a closed subscheme `Y = V(D)` of `X`
(`W` is a closed subscheme of `X`; only `|W|` matters). -/
abbrev offBase (D W : X.IdealSheafData) : Scheme.{u} :=
  ↑(D.subschemeι ⁻¹ᵁ (W.support.compl : X.Opens))

/-- Structure morphism `Y ∖ W ⟶ Spec k` of `offBase D W`. -/
abbrev offBaseHom (f : X ⟶ Spec (.of k)) (D W : X.IdealSheafData) :
    offBase D W ⟶ Spec (.of k) :=
  (D.subschemeι ⁻¹ᵁ (W.support.compl : X.Opens)).ι ≫ D.subschemeι ≫ f

/-- A `k`-scheme `Y` is smooth at `y`: smooth over `k` on an open neighbourhood of `y`. -/
def SmoothAt {Y : Scheme.{u}} (g : Y ⟶ Spec (.of k)) (y : Y) : Prop :=
  ∃ U : Y.Opens, y ∈ U ∧ Smooth (U.ι ≫ g)

/-- Serre's condition `(S₂)`: `depth 𝒪_{Y,y} ≥ min(2, dim 𝒪_{Y,y})` at every point. -/
def IsS2 (Y : Scheme.{u}) : Prop :=
  ∀ y : Y, ((1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (Y.presheaf.stalk y) →
      1 ≤ Module.depth (Y.presheaf.stalk y) (IsLocalRing.maximalIdeal (Y.presheaf.stalk y))
        (Y.presheaf.stalk y) ∧
    (((2 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (Y.presheaf.stalk y) →
      2 ≤ Module.depth (Y.presheaf.stalk y) (IsLocalRing.maximalIdeal (Y.presheaf.stalk y))
        (Y.presheaf.stalk y))

end Schemes

end KLOS.Bertini

end
