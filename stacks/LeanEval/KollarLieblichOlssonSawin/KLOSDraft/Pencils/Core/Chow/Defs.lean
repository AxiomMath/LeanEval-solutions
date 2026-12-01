module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.TPencil
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.External
public import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Basic

set_option maxSynthPendingDepth 3

/-!
# Data structures for `exists_pTPencil_of_bounded` (replacement of the Chow variety)

See `blueprint/B-chow.md`.

* `KLOS.Chow.Family f d J` : a *bounded family of geometric components* of the prime divisors
  `D_j = closure {j}`, `j ∈ J`: an integral affine `k`-scheme `Z` of finite type (an affine space
  of reduced-row-echelon `r × M` matrices), a closed set `W ⊆ X ×_k Z`, and for each `j ∈ J` a
  *closed* point `z j ∈ Z` and a point `v j ∈ W` (the generic point of a geometric component `Γ_j`
  of `D_j ⊗ k̄`, viewed in the fibre over the closed point `z j` whose residue field is the field
  of definition of `Γ_j`).
* `KLOS.Chow.PencilData f J` : the output of the minimal-family argument: a proper integral
  `k`-scheme `V` over an integral `k`-curve `C`, birational to `X`, with
  `V_{c_j} ⊆ χ⁻¹(D_j)` and `w_j ∈ V` over `c_j` above the generic point of `D_j`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits

universe u

namespace KLOS.Chow

variable {X : Scheme.{u}} {k : Type u} [Field k]

/-- The fibre product `X ×_k Z` as a scheme. -/
abbrev fprod (f : X ⟶ Spec (.of k)) {Z : Scheme.{u}} (g : Z ⟶ Spec (.of k)) : Scheme.{u} :=
  pullback f g

/-- Points of `X ×_k Z` lying over `s ∈ Z`. -/
def fibreOver (f : X ⟶ Spec (.of k)) {Z : Scheme.{u}} (g : Z ⟶ Spec (.of k)) (s : Z) :
    Set (fprod f g) :=
  {w | (pullback.snd f g) w = s}

/-- Points of `X ×_k Z` lying over the prime divisor `closure {y}` of `X`. -/
def overDivisor (f : X ⟶ Spec (.of k)) {Z : Scheme.{u}} (g : Z ⟶ Spec (.of k)) (y : X) :
    Set (fprod f g) :=
  {w | (pullback.fst f g) w ∈ closure {y}}

/-- **A bounded family of geometric components of the divisors `D_j`, `j ∈ J`**
(output of the uniform cut-out / parametrisation step, `blueprint/B-chow.md` §N1).
`d = dim X - 1`.  Write `P = X ×_k Z`, `χ = pullback.fst`, `p = pullback.snd`.

* `W ⊆ P` is closed; `z j` is a closed point of `Z` and `v j ∈ W` lies over it and over the generic
  point `j` of `D_j`; the fibre of `W` over `z j` is the closure of `v j` (the geometric component
  `Γ_j`, defined over `κ(z j)`);
* every fibre `W_s` (`s ∈ Z` any scheme point) has dimension `≤ d` (it is a proper closed subset of
  the integral scheme `X_{κ(s)}`);
* *rigidity*: if the part of `W_s` lying over `D_j` has dimension `≥ d` (i.e. contains a geometric
  component of `D_j ⊗ κ(s)`) then `s = z j`;
* `v j` has residue field `κ(j)` (so `Γ_j → D_j` is birational). -/
structure Family (f : X ⟶ Spec (.of k)) (d : ℕ) (J : Set (CodimOne X)) where
  Z : Scheme.{u}
  g : Z ⟶ Spec (.of k)
  isIntegral : IsIntegral Z
  isAffine : IsAffine Z
  locallyOfFiniteType : LocallyOfFiniteType g
  W : Set (fprod f g)
  isClosed_W : IsClosed W
  z : CodimOne X → Z
  v : CodimOne X → fprod f g
  isClosed_z : ∀ j ∈ J, IsClosed ({z j} : Set Z)
  v_mem : ∀ j ∈ J, v j ∈ W
  fst_v : ∀ j ∈ J, (pullback.fst f g) (v j) = j.1
  snd_v : ∀ j ∈ J, (pullback.snd f g) (v j) = z j
  fibre_eq : ∀ j ∈ J, W ∩ fibreOver f g (z j) = closure {v j}
  dim_fibre_le : ∀ s : Z, topologicalKrullDim (W ∩ fibreOver f g s : Set (fprod f g)) ≤ d
  rigid : ∀ j ∈ J, ∀ s : Z,
    (d : WithBot ℕ∞) ≤ topologicalKrullDim
      (W ∩ fibreOver f g s ∩ overDivisor f g j.1 : Set (fprod f g)) → s = z j
  residueField_iso : ∀ j ∈ J, IsIso (Scheme.Hom.residueFieldMap (pullback.fst f g) (v j))

/-- **Output of the minimal-family argument** (`blueprint/B-chow.md` §N2): an integral `k`-curve `C`,
a `k`-integral scheme `V` proper over `C` and birational to `X`, and for `j ∈ J` points `c j ∈ C`
(regular), `w j ∈ V` over `c j` and over the generic point `j` of `D_j`, such that the whole fibre
`π⁻¹(c j)` lies over `D_j`. -/
structure PencilData (f : X ⟶ Spec (.of k)) (J : Set (CodimOne X)) where
  C : Scheme.{u}
  V : Scheme.{u}
  gC : C ⟶ Spec (.of k)
  π : V ⟶ C
  χ : V ⟶ X
  isIntegralC : IsIntegral C
  isIntegralV : IsIntegral V
  locallyOfFiniteTypeC : LocallyOfFiniteType gC
  dim_C : topologicalKrullDim C = 1
  comm : π ≫ gC = χ ≫ f
  isProper : IsProper π
  dominant : IsDominant π
  birational : IsBirational χ
  c : CodimOne X → C
  w : CodimOne X → V
  dvr : ∀ j ∈ J, IsDiscreteValuationRing (C.presheaf.stalk (c j))
  chi_w : ∀ j ∈ J, χ (w j) = j.1
  pi_w : ∀ j ∈ J, π (w j) = c j
  fibre_sub : ∀ j ∈ J, χ '' (π ⁻¹' {c j}) ⊆ closure {j.1}

end KLOS.Chow

end
