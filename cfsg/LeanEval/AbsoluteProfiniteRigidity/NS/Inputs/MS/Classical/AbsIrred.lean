module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.Classical.PSL
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.Classical.RepIndep
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.Classical.AbsIrredComm
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.Classical.PresCount
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.Classical.AbsIrredIso
public import CFSG.LinearAlgebra.LinearGroups.ProjectiveSimple
public import CFSG.LocalAnalysis.ComponentInitial.LinearCoverModel

/-!
# The absolutely irreducible case of `PSL_n(K)`: orbit count skeleton

`BLUEPRINT-MSClassical.md`, cases 3 and 4e.  Let `D n K` be the family of
`L ≤ PSL_n(K)` with `IsCharSimpleSub L`, `L ≠ ⊤`, lift `Ĺ` absolutely irreducible
(semisimple, scalar commutant).  We count `GL_n(K)`-conjugacy classes of members of `D`
(conjugation = `conjAut`), via
* `modules_le_classNumber` (**A**, no CFSG): members whose lifts are isomorphic to a fixed `H₀`
  fall in `≤ k(H₀)` classes (absolutely irreducible `n`-dimensional representations of `H₀` are
  pairwise non-isomorphic simple modules of the Wedderburn algebra: `≤ dim K[H₀]/(J+[,]) ≤ k(H₀)`);
* `isoTypes_le` (**B**, CFSG): the lifts of members of `D` have `≤ |K|^{cn}` isomorphism types;
* `classNumber_le` (**C**, CFSG): their class numbers are `≤ |K|^{cn}`.

`scheme_absIrred` (moved here from `PSL.lean`) is derived from these in `scheme_absIrred_of_counts`
using `X L = N(L)`.
-/

@[expose] public section

namespace NikolovSegal.MS.PSL

open CFSG.LocalAnalysis.ComponentInitial.LinearFlag Matrix
open scoped commutatorElement

/-- The family of characteristically simple proper subgroups with absolutely irreducible lift. -/
def absIrredFamily (n : ℕ) (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    Set (Subgroup (projectiveSL n K)) :=
  {L | IsCharSimpleSub L ∧ L ≠ ⊤ ∧ IsSemisimpleRep (lift L) ∧ IsScalarCommutant (lift L)}

section Bridge

open RepIndep CFSG.ComponentClassification

variable {n : ℕ} {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- The matrix representation of `H₀` obtained from an isomorphism `lift L ≃* H₀`. -/
def repOf {H₀ : Type} [Group H₀] {L : Subgroup (projectiveSL n K)} (e : lift L ≃* H₀) :
    H₀ →* Matrix (Fin n) (Fin n) K where
  toFun h := ((e.symm h : lift L) : SpecialLinearGroup (Fin n) K).1
  map_one' := by simp
  map_mul' a b := by simp

theorem repOf_apply_self {H₀ : Type} [Group H₀] {L : Subgroup (projectiveSL n K)}
    (e : lift L ≃* H₀) (x : lift L) : repOf e (e x) = (x : SpecialLinearGroup (Fin n) K).1 := by
  simp [repOf]

theorem repOf_mem {H₀ : Type} [Group H₀] {L : Subgroup (projectiveSL n K)}
    (e : lift L ≃* H₀) (h : H₀) : (e.symm h : SpecialLinearGroup (Fin n) K) ∈ lift L :=
  (e.symm h).2

/-- Irreducibility etc. for the representation of an absolutely irreducible `L`. -/
theorem repOf_irr {H₀ : Type} [Group H₀] {L : Subgroup (projectiveSL n K)}
    (e : lift L ≃* H₀) (hL : L ∈ absIrredFamily n K)
    (W : Submodule K (Fin n → K)) (hW : ∀ g, ∀ v ∈ W, (repOf e g) *ᵥ v ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  obtain ⟨-, -, hss, hsc⟩ := hL
  refine irr_of_semisimple_scalar {M | ∃ x ∈ lift L, (x : Matrix (Fin n) (Fin n) K) = M} ?_ ?_ W ?_
  · intro W1 hW1
    obtain ⟨W', hW', hc⟩ := hss W1 (fun h hh v hv => hW1 _ ⟨h, hh, rfl⟩ v hv)
    exact ⟨W', fun M ⟨x, hx, hxM⟩ v hv => hxM ▸ hW' x hx v hv, hc⟩
  · intro X hX
    exact hsc X (fun h hh => hX _ ⟨h, hh, rfl⟩)
  · rintro M ⟨x, hx, rfl⟩ v hv
    have := hW (e ⟨x, hx⟩) v hv
    rwa [repOf_apply_self] at this

theorem repOf_scalar {H₀ : Type} [Group H₀] {L : Subgroup (projectiveSL n K)}
    (e : lift L ≃* H₀) (hL : L ∈ absIrredFamily n K)
    (X : Matrix (Fin n) (Fin n) K) (hX : ∀ g, X * repOf e g = repOf e g * X) :
    ∃ c : K, X = c • 1 := by
  obtain ⟨-, -, -, hsc⟩ := hL
  refine hsc X fun h hh => ?_
  have := hX (e ⟨h, hh⟩)
  rwa [repOf_apply_self] at this

/-- Intertwined representations give conjugate subgroups. -/
theorem map_eq_of_intertwiner {H₀ : Type} [Group H₀] {L₁ L₂ : Subgroup (projectiveSL n K)}
    (e₁ : lift L₁ ≃* H₀) (e₂ : lift L₂ ≃* H₀) (A : Matrix.GeneralLinearGroup (Fin n) K)
    (hA : ∀ h, (A : Matrix (Fin n) (Fin n) K) * repOf e₁ h = repOf e₂ h * A) :
    L₁.map (conjAut n K A).toMonoidHom = L₂ := by
  have key : ∀ y : SpecialLinearGroup (Fin n) K, y ∈ lift L₁ →
      CFSG.ComponentClassification.CatalogueBHigherLinearAction.slConjugation n K A y ∈ lift L₂ := by
    intro y hy
    have h1 := hA (e₁ ⟨y, hy⟩)
    rw [repOf_apply_self] at h1
    have : CFSG.ComponentClassification.CatalogueBHigherLinearAction.slConjugation n K A y =
        (e₂.symm (e₁ ⟨y, hy⟩) : SpecialLinearGroup (Fin n) K) := by
      apply Subtype.ext
      rw [coe_slConjugation]
      have h2 : ((A⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *
          (A : Matrix (Fin n) (Fin n) K) = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      calc (A : Matrix (Fin n) (Fin n) K) * y.1 * ((A⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) :
              Matrix (Fin n) (Fin n) K) = repOf e₂ (e₁ ⟨y, hy⟩) * A * A⁻¹ := by rw [h1]
        _ = _ := by
          rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
          rfl
    rw [this]; exact repOf_mem _ _
  ext t
  obtain ⟨x, rfl⟩ := proj_surjective n K t
  constructor
  · rintro ⟨s, hs, hst⟩
    obtain ⟨y, rfl⟩ := proj_surjective n K s
    have hy : y ∈ lift L₁ := hs
    show proj n K x ∈ L₂
    have : proj n K (CFSG.ComponentClassification.CatalogueBHigherLinearAction.slConjugation n K A y) = proj n K x := by
      rw [← conjAut_proj]; exact hst
    rw [← this]; exact key y hy
  · intro hx
    have hx' : x ∈ lift L₂ := hx
    have h1 := hA (e₂ ⟨x, hx'⟩)
    set y : SpecialLinearGroup (Fin n) K := (e₁.symm (e₂ ⟨x, hx'⟩) : SpecialLinearGroup (Fin n) K)
      with hy
    have hyL : y ∈ lift L₁ := repOf_mem _ _
    have hyx : CFSG.ComponentClassification.CatalogueBHigherLinearAction.slConjugation n K A y = x := by
      apply Subtype.ext
      rw [coe_slConjugation]
      have : repOf e₁ (e₂ ⟨x, hx'⟩) = y.1 := rfl
      rw [this, repOf_apply_self] at h1
      rw [h1, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
    refine ⟨proj n K y, hyL, ?_⟩
    show conjAut n K A (proj n K y) = _
    rw [conjAut_proj, hyx]

end Bridge

/-- **A** (module count).  If `S ⊆ D` consists of members whose lifts are all isomorphic to
`H₀`, then `S` meets `≤ k(H₀) = |ConjClasses H₀|` orbits of `conjAut`.

Sketch: an absolutely irreducible `H ≤ SL_n(K)` with `H ≅ H₀` gives a faithful abs. irreducible
`K[H₀]`-module of dimension `n` (up to `Aut(H₀)`, which only identifies more).  `GL_n`-classes of
such `H` inject into iso classes of simple `K[H₀]`-modules `V` with `End = K`.  Distinct such
iso classes are distinguished by the trace forms on `A = K[H₀]/J`; absolutely simple modules give
distinct surjections `A → M_n(K)`, and by Wedderburn/density (the `M_n(K)`-factors with
`End = K` of `A/[A,A]`-dual) their number is `≤ dim A/(rad+[A,A]) ≤ dim Z(K[H₀])`-type bound
`≤ k(H₀)` (e.g. via Brauer characters on `p'`-classes, `≤ k(H₀)`).
References: Curtis–Reiner §27; Isaacs, *Character theory*, Thm 15.? / Brauer. -/
theorem modules_le_classNumber {n : ℕ} {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (H₀ : Type) [Group H₀] (S : Set (Subgroup (projectiveSL n K)))
    (hS : S ⊆ absIrredFamily n K) (hiso : ∀ L ∈ S, Nonempty (lift L ≃* H₀)) :
    ∃ R : Set (Subgroup (projectiveSL n K)), R ⊆ S ∧ Nat.card R ≤ Nat.card (ConjClasses H₀) ∧
      ∀ L ∈ S, ∃ r ∈ R, ∃ A : Matrix.GeneralLinearGroup (Fin n) K,
        r.map (conjAut n K A).toMonoidHom = L := by
  classical
  rcases S.eq_empty_or_nonempty with hSe | ⟨L0, hL0⟩
  · exact ⟨∅, by simp, by simp, by simp [hSe]⟩
  haveI : Finite H₀ := by
    obtain ⟨e0⟩ := hiso L0 hL0
    exact Finite.of_equiv _ e0.toEquiv
  have e : ∀ L : S, lift L.1 ≃* H₀ := fun L => (hiso L.1 L.2).some
  let Cov : Finset (Subgroup (projectiveSL n K)) → Prop := fun T =>
    (↑T ⊆ S) ∧ ∀ L ∈ S, ∃ r ∈ T, ∃ A : Matrix.GeneralLinearGroup (Fin n) K,
      r.map (conjAut n K A).toMonoidHom = L
  have hex : ∃ m, ∃ T, Cov T ∧ T.card = m := by
    refine ⟨_, (Set.toFinite S).toFinset, ⟨by simp, fun L hL => ⟨L, by simpa using hL, 1, ?_⟩⟩, rfl⟩
    rw [map_one]
    ext t
    simp
  obtain ⟨T, hT, hTm⟩ := Nat.find_spec hex
  have hmin : ∀ T', Cov T' → Nat.find hex ≤ T'.card := fun T' h =>
    Nat.find_min' hex ⟨T', h, rfl⟩
  let ρ : T → H₀ →* Matrix (Fin n) (Fin n) K := fun i => repOf (e ⟨i.1, hT.1 i.2⟩)
  have hfam : RepIndep.AbsIrrFamily ρ := by
    refine ⟨fun i W hW => repOf_irr (e ⟨i.1, hT.1 i.2⟩) (hS (hT.1 i.2)) W hW,
      fun i X hX => repOf_scalar (e ⟨i.1, hT.1 i.2⟩) (hS (hT.1 i.2)) X hX, ?_⟩
    intro i j hij X hX
    by_contra hX0
    have hu := RepIndep.isUnit_of_intertwiner (ρ i) (ρ j)
      (fun W hW => repOf_irr (e ⟨i.1, hT.1 i.2⟩) (hS (hT.1 i.2)) W hW) X hX hX0
    have hAij := map_eq_of_intertwiner (e ⟨i.1, hT.1 i.2⟩) (e ⟨j.1, hT.1 j.2⟩) hu.unit
      (fun h => by rw [hu.unit_spec]; exact hX h)
    have hcov : Cov (T.erase j.1) := by
      refine ⟨fun r hr => hT.1 (Finset.mem_of_mem_erase hr), fun L hL => ?_⟩
      obtain ⟨r, hr, B, hB⟩ := hT.2 L hL
      by_cases hrj : r = j.1
      · rw [hrj] at hB
        refine ⟨i.1, Finset.mem_erase.2 ⟨fun h => hij (Subtype.ext h), i.2⟩, B * hu.unit, ?_⟩
        rw [← hB, ← hAij, Subgroup.map_map]
        congr 1
        ext x
        simp
      · exact ⟨r, Finset.mem_erase.2 ⟨hrj, hr⟩, B, hB⟩
    have h1 := hmin _ hcov
    rw [Finset.card_erase_of_mem j.2] at h1
    have h2 : 0 < T.card := Finset.card_pos.2 ⟨_, j.2⟩
    omega
  refine ⟨(T : Set (Subgroup (projectiveSL n K))), hT.1, ?_, fun L hL => ?_⟩
  · have hc : Nat.card (T : Set (Subgroup (projectiveSL n K))) = T.card := by
      simp [Nat.card_eq_fintype_card]
    rw [hc]
    haveI : Finite (ConjClasses H₀) := Finite.of_surjective _ ConjClasses.mk_surjective
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · haveI : Subsingleton (projectiveSL 0 K) := inferInstance
      have : T.card ≤ 1 := Finset.card_le_one.2 fun a _ b _ =>
        Subgroup.ext fun x => by simp [Subsingleton.elim x 1]
      exact this.trans (Nat.one_le_iff_ne_zero.2 (Nat.card_pos (α := ConjClasses H₀)).ne')
    · have := RepIndep.card_le_conjClasses hn hfam
      rwa [Fintype.card_coe] at this
  · obtain ⟨r, hr, A, hA⟩ := hT.2 L hL
    exact ⟨r, hr, A, hA⟩

section Comm

variable {n : ℕ} {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem isUnit_coe_sl (g : SpecialLinearGroup (Fin n) K) :
    IsUnit (g : Matrix (Fin n) (Fin n) K) :=
  (Matrix.isUnit_iff_isUnit_det _).2 (by simp [g.2])

/-- If `L` is abelian then elements of `lift L` commute up to scalars. -/
theorem lift_commute_scalar {L : Subgroup (projectiveSL n K)}
    (hab : ∀ x ∈ L, ∀ y ∈ L, x * y = y * x) (h t : lift L) :
    ∃ ζ : K, ((h : SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) * t =
      ζ • ((t : SpecialLinearGroup (Fin n) K).1 * (h : SpecialLinearGroup (Fin n) K).1) := by
  have h1 : proj n K ((t : SpecialLinearGroup (Fin n) K) * h) =
      proj n K ((h : SpecialLinearGroup (Fin n) K) * t) := by
    rw [map_mul, map_mul]; exact hab _ t.2 _ h.2
  obtain ⟨c, -, hc⟩ := mem_scalars.1 (proj_eq_proj_iff.1 h1)
  refine ⟨c, ?_⟩
  have key : (((h : SpecialLinearGroup (Fin n) K) * t : SpecialLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K) = (((t : SpecialLinearGroup (Fin n) K) * h : SpecialLinearGroup
        (Fin n) K) : Matrix (Fin n) (Fin n) K) *
      ((((t : SpecialLinearGroup (Fin n) K) * h)⁻¹ * (h * t) : SpecialLinearGroup (Fin n) K) :
        Matrix (Fin n) (Fin n) K) := by
    have e : (h : SpecialLinearGroup (Fin n) K) * t =
        ((t : SpecialLinearGroup (Fin n) K) * h) * (((t : SpecialLinearGroup (Fin n) K) * h)⁻¹ *
          (h * t)) := by group
    conv_lhs => rw [e]
    rfl
  rw [hc] at key
  have e2 : (scalar (Fin n)) (c : K) = (c : K) • (1 : Matrix (Fin n) (Fin n) K) := by
    rw [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  rw [e2, Matrix.mul_smul, Matrix.mul_one] at key
  exact key

/-- A scalar matrix of determinant one lies in `scalars`. -/
theorem mem_scalars_of_smul_one (hn : 0 < n) {u : SpecialLinearGroup (Fin n) K} {c : K}
    (hu : (u : Matrix (Fin n) (Fin n) K) = c • 1) : u ∈ scalars n K := by
  have hdet : c ^ n = 1 := by
    have := u.2
    rw [hu, Matrix.det_smul, Matrix.det_one, Fintype.card_fin] at this
    simpa using this
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hdet
    exact zero_ne_one hdet
  refine ⟨Units.mk0 c hc0, ?_, ?_⟩
  · ext; simpa using hdet
  · rw [hu, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]; rfl

/-- **Dimension bound.**  If `H ≤ SL_n(K)` has scalar commutant and commutes up to scalars, then
`|H / scalars| ≤ n²`: coset representatives are linearly independent matrices. -/
theorem card_quot_le_sq_of (hn : 0 < n) {H : Subgroup (SpecialLinearGroup (Fin n) K)}
    (hcomm : ∀ h t : H, ∃ ζ : K, ((h : SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) * t =
      ζ • ((t : SpecialLinearGroup (Fin n) K).1 * (h : SpecialLinearGroup (Fin n) K).1))
    (hsc : IsScalarCommutant H) :
    Nat.card (H ⧸ (scalars n K).subgroupOf H) ≤ n ^ 2 := by
  classical
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  letI : Fintype (H ⧸ (scalars n K).subgroupOf (H)) := Fintype.ofFinite _
  let M : (H ⧸ (scalars n K).subgroupOf (H)) → Matrix (Fin n) (Fin n) K :=
    fun q => ((q.out : H) : SpecialLinearGroup (Fin n) K).1
  have hli : LinearIndependent K M := by
    refine linearIndependent_of_conj_scalar M {X | ∃ h : H, (h : SpecialLinearGroup (Fin n) K).1 = X}
      (fun q => isUnit_coe_sl _) ?_ ?_ ?_
    · rintro _ ⟨h, rfl⟩; exact isUnit_coe_sl _
    · rintro _ ⟨h, rfl⟩ q
      exact hcomm h _
    · intro qi qj hyp
      set ti : H := qi.out with hti
      set tj : H := qj.out with htj
      set A : Matrix (Fin n) (Fin n) K := (((ti : H) : SpecialLinearGroup (Fin n) K)⁻¹ :
        SpecialLinearGroup (Fin n) K).1 with hA
      have hA1 : A * (ti : SpecialLinearGroup (Fin n) K).1 = 1 := by
        exact congrArg Subtype.val (inv_mul_cancel (ti : SpecialLinearGroup (Fin n) K))
      have hA2 : (ti : SpecialLinearGroup (Fin n) K).1 * A = 1 := by
        exact congrArg Subtype.val (mul_inv_cancel (ti : SpecialLinearGroup (Fin n) K))
      have hX : ∀ h : H, (A * (tj : SpecialLinearGroup (Fin n) K).1) *
          (h : SpecialLinearGroup (Fin n) K).1 =
          (h : SpecialLinearGroup (Fin n) K).1 * (A * (tj : SpecialLinearGroup (Fin n) K).1) := by
        intro h
        obtain ⟨ζ, hζ⟩ := hcomm h ti
        have hj : (h : SpecialLinearGroup (Fin n) K).1 * (tj : SpecialLinearGroup (Fin n) K).1 =
            ζ • ((tj : SpecialLinearGroup (Fin n) K).1 * (h : SpecialLinearGroup (Fin n) K).1) :=
          hyp _ ⟨h, rfl⟩ ζ hζ
        have hζ0 : ζ ≠ 0 := by
          rintro rfl
          rw [zero_smul] at hζ
          exact ((isUnit_coe_sl (h : SpecialLinearGroup (Fin n) K)).mul
            (isUnit_coe_sl (ti : SpecialLinearGroup (Fin n) K))).ne_zero hζ
        have E1 : A * (h : SpecialLinearGroup (Fin n) K).1 =
            ζ • ((h : SpecialLinearGroup (Fin n) K).1 * A) := by
          calc A * (h : SpecialLinearGroup (Fin n) K).1
              = A * (h : SpecialLinearGroup (Fin n) K).1 * ((ti : SpecialLinearGroup (Fin n) K).1 * A) := by
                rw [hA2, Matrix.mul_one]
            _ = A * ((h : SpecialLinearGroup (Fin n) K).1 * (ti : SpecialLinearGroup (Fin n) K).1) * A := by
                simp only [Matrix.mul_assoc]
            _ = ζ • (A * (ti : SpecialLinearGroup (Fin n) K).1 * (h : SpecialLinearGroup (Fin n) K).1 * A) := by
                rw [hζ]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
            _ = _ := by rw [hA1, Matrix.one_mul]
        have hj' : (tj : SpecialLinearGroup (Fin n) K).1 * (h : SpecialLinearGroup (Fin n) K).1 =
            ζ⁻¹ • ((h : SpecialLinearGroup (Fin n) K).1 * (tj : SpecialLinearGroup (Fin n) K).1) := by
          rw [hj, smul_smul, inv_mul_cancel₀ hζ0, one_smul]
        calc (A * (tj : SpecialLinearGroup (Fin n) K).1) * (h : SpecialLinearGroup (Fin n) K).1
            = A * ((tj : SpecialLinearGroup (Fin n) K).1 * (h : SpecialLinearGroup (Fin n) K).1) := by
              rw [Matrix.mul_assoc]
          _ = ζ⁻¹ • (A * (h : SpecialLinearGroup (Fin n) K).1 * (tj : SpecialLinearGroup (Fin n) K).1) := by
              rw [hj']; simp only [Matrix.mul_smul, Matrix.mul_assoc]
          _ = _ := by
              rw [E1]; simp only [Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hζ0, one_smul,
                Matrix.mul_assoc]
      obtain ⟨c, hc⟩ := hsc (A * (tj : SpecialLinearGroup (Fin n) K).1) fun h hh => hX ⟨h, hh⟩
      have hu : ((ti : SpecialLinearGroup (Fin n) K)⁻¹ * (tj : SpecialLinearGroup (Fin n) K)) ∈
          scalars n K :=
        mem_scalars_of_smul_one hn hc
      have hmem : ti⁻¹ * tj ∈ (scalars n K).subgroupOf (H) := hu
      calc qi = ((ti : H) : H ⧸ (scalars n K).subgroupOf (H)) :=
            (QuotientGroup.out_eq' qi).symm
        _ = ((tj : H) : H ⧸ (scalars n K).subgroupOf (H)) :=
            QuotientGroup.eq.2 hmem
        _ = qj := QuotientGroup.out_eq' qj
  have := hli.fintype_card_le_finrank
  rw [Module.finrank_matrix] at this
  rw [Nat.card_eq_fintype_card]
  simpa [sq] using this

theorem card_quot_le_sq (hn : 0 < n) {L : Subgroup (projectiveSL n K)}
    (hab : ∀ x ∈ L, ∀ y ∈ L, x * y = y * x) (hsc : IsScalarCommutant (lift L)) :
    Nat.card (lift L ⧸ (scalars n K).subgroupOf (lift L)) ≤ n ^ 2 :=
  card_quot_le_sq_of hn (lift_commute_scalar hab) hsc

theorem subgroupOf_scalar {H : Subgroup (SpecialLinearGroup (Fin n) K)}
    (z : (scalars n K).subgroupOf H) :
    ∃ c : K, (((z : H) : SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      scalar (Fin n) c := by
  obtain ⟨c, -, hc⟩ := mem_scalars.1 (show ((z : H) : SpecialLinearGroup (Fin n) K) ∈ scalars n K
    from z.2)
  exact ⟨c, hc⟩

/-- The scalar-entry homomorphism on the scalars of a subgroup of `SL_n(K)`. -/
def scalarEntry (hn : 0 < n) (H : Subgroup (SpecialLinearGroup (Fin n) K)) :
    (scalars n K).subgroupOf H →* K where
  toFun z := (((z : H) : SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K)
    ⟨0, hn⟩ ⟨0, hn⟩
  map_one' := by simp
  map_mul' z w := by
    obtain ⟨c, hc⟩ := subgroupOf_scalar z
    obtain ⟨d, hd⟩ := subgroupOf_scalar w
    have : ((((z * w : (scalars n K).subgroupOf H) : H) : SpecialLinearGroup (Fin n) K) :
        Matrix (Fin n) (Fin n) K) = scalar (Fin n) (c * d) := by
      show (((z : H) : SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *
        (((w : H) : SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) = _
      rw [hc, hd, map_mul]
    rw [this, hc, hd]
    simp [Matrix.scalar_apply]

theorem scalarEntry_injective (hn : 0 < n) (H : Subgroup (SpecialLinearGroup (Fin n) K)) :
    Function.Injective (scalarEntry hn H) := by
  intro z w h
  obtain ⟨c, hc⟩ := subgroupOf_scalar z
  obtain ⟨d, hd⟩ := subgroupOf_scalar w
  have h' : c = d := by
    have : (((z : H) : SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) ⟨0, hn⟩ ⟨0, hn⟩ =
        (((w : H) : SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) ⟨0, hn⟩ ⟨0, hn⟩ := h
    rw [hc, hd] at this
    simpa [Matrix.scalar_apply] using this
  apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
  show (((z : H) : SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) =
    (((w : H) : SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K)
  rw [hc, hd, h']

theorem isCyclic_scalars_subgroupOf (hn : 0 < n) (H : Subgroup (SpecialLinearGroup (Fin n) K)) :
    IsCyclic ((scalars n K).subgroupOf H) :=
  isCyclic_of_injective_ringHom (scalarEntry hn H) (scalarEntry_injective hn H)

theorem card_scalars_subgroupOf_le (hn : 0 < n) (H : Subgroup (SpecialLinearGroup (Fin n) K)) :
    Nat.card ((scalars n K).subgroupOf H) ≤ Fintype.card K := by
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective _ (scalarEntry_injective hn H)

theorem scalars_subgroupOf_le_center (H : Subgroup (SpecialLinearGroup (Fin n) K)) :
    (scalars n K).subgroupOf H ≤ Subgroup.center H := by
  intro z hz
  rw [Subgroup.mem_center_iff]
  intro g
  have := Subgroup.mem_center_iff.1 (scalars_le_center n K hz) (g : SpecialLinearGroup (Fin n) K)
  exact Subtype.ext this

theorem commutator_mem_scalars_subgroupOf {L : Subgroup (projectiveSL n K)}
    (hab : ∀ x ∈ L, ∀ y ∈ L, x * y = y * x) (x y : lift L) :
    ⁅x, y⁆ ∈ (scalars n K).subgroupOf (lift L) := by
  show ((⁅x, y⁆ : lift L) : SpecialLinearGroup (Fin n) K) ∈ scalars n K
  rw [← proj_eq_one_iff]
  have : ((⁅x, y⁆ : lift L) : SpecialLinearGroup (Fin n) K) =
      ⁅(x : SpecialLinearGroup (Fin n) K), (y : SpecialLinearGroup (Fin n) K)⁆ := rfl
  rw [this, map_commutatorElement]
  exact commutatorElement_eq_one_iff_mul_comm.2 (hab _ x.2 _ y.2)

theorem pow4_le_two_pow_aux (l : ℕ) (hl : 6 ≤ l) : l ^ 4 ≤ 25 * 2 ^ l := by
  induction l, hl using Nat.le_induction with
  | base => norm_num
  | succ l hl ih =>
    obtain ⟨k, rfl⟩ : ∃ k, l = k + 6 := ⟨l - 6, by omega⟩
    have h : (k + 6 + 1) ^ 4 ≤ 2 * (k + 6) ^ 4 := by
      ring_nf
      nlinarith [Nat.zero_le (k ^ 4), Nat.zero_le (k ^ 3), Nat.zero_le (k ^ 2), Nat.zero_le k]
    rw [pow_succ 2 (k + 6)]
    omega

theorem pow4_le_two_pow (l : ℕ) : l ^ 4 ≤ 25 * 2 ^ l := by
  by_cases hl : l ≤ 5
  · interval_cases l <;> norm_num
  · exact pow4_le_two_pow_aux l (by omega)

theorem log_sq_bound {n : ℕ} (hn : 3 ≤ n) :
    2 * (Nat.log 2 (n ^ 2) + 1) * (Nat.log 2 (n ^ 2) + 1) + (Nat.log 2 (n ^ 2) + 1) + 2 ≤ 40 * n := by
  set l := Nat.log 2 (n ^ 2) with hl
  have h2 : 2 ^ l ≤ n ^ 2 := Nat.pow_log_le_self 2 (by positivity)
  have h4 := pow4_le_two_pow l
  have h5 : l ^ 2 ≤ 5 * n := by
    by_contra h
    push Not at h
    have := Nat.pow_lt_pow_left h (two_ne_zero)
    nlinarith
  have : l ≤ l ^ 2 := Nat.le_self_pow (by norm_num) l
  nlinarith

end Comm

/-- **B, abelian case.**  Members `L ∈ D` with `L` abelian (hence elementary abelian of rank `a`,
`Ĺ` of symplectic type: `Ĺ' ≤ Z`, `Ĺ/Z ≅ r^a`): at most `|K|^{cn}` isomorphism types of lifts.
No CFSG needed.  Sketch: `Z` is cyclic of order dividing `|K|-1` and `n`; `Ĺ/Z` elementary
abelian with the commutator form non-degenerate (abs. irreducible), `|Ĺ/Z| = r^{2m}`, `r^m ∣ n`;
`Ĺ` is a central product of an extraspecial/`r`-group with `Z` (P. Hall), determined up to
isomorphism by `(r, m, |Z|, type)`: `≤ n·|K|·…` types.

Proof actually used (cruder, but elementary): coset representatives of `Z = scalars` in `Ĺ` are
linearly independent matrices (`card_quot_le_sq`, so `|L| ≤ n²`); `Ĺ` has a central cyclic
`Z` with abelian quotient, hence is a quotient of a presented group with `≤ log₂ n²+1` generators
and data `(|Z|, nᵢ, aᵢ, bᵢⱼ)` (`CentralPres.exists_pres_equiv`), of which there are `≤ |K|^{40n}`. -/
theorem isoTypes_le_comm : ∃ c : ℕ, ∀ n : ℕ, 3 ≤ n →
    ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
      ∃ I : Set (Subgroup (projectiveSL n K)), I ⊆ absIrredFamily n K ∧
        Nat.card I ≤ Fintype.card K ^ (c * n) ∧
        ∀ L ∈ absIrredFamily n K, (∀ x ∈ L, ∀ y ∈ L, x * y = y * x) →
          ∃ L' ∈ I, Nonempty (lift L ≃* lift L') := by
  classical
  refine ⟨40, fun n hn K _ _ _ => ?_⟩
  have hn0 : 0 < n := by omega
  set q := Fintype.card K with hq
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  set D := Nat.log 2 (n ^ 2) + 1 with hD
  have hDlt : n ^ 2 < 2 ^ D := Nat.lt_pow_succ_log_self (by norm_num) _
  let Δ := Fin (q + 1) × (Fin D → Fin (2 ^ D)) × (Fin D → Fin q) × (Fin D → Fin D → Fin q)
  let P : Δ → Type := fun δ => CentralPres.Pres D (δ.1 : ℕ) (fun i => (δ.2.1 i : ℕ))
    (fun i => (δ.2.2.1 i : ℕ)) (fun i j => (δ.2.2.2 i j : ℕ))
  let A : Set (Subgroup (projectiveSL n K)) :=
    {L | L ∈ absIrredFamily n K ∧ ∀ x ∈ L, ∀ y ∈ L, x * y = y * x}
  have key : ∀ L : A, ∃ δ : Δ, Nonempty (lift L.1 ≃* P δ) := by
    rintro ⟨L, hL, hab⟩
    obtain ⟨-, -, -, hsc⟩ := hL
    haveI := isCyclic_scalars_subgroupOf hn0 (lift L)
    have hmH : Nat.card (lift L) ≤ Nat.card ((scalars n K).subgroupOf (lift L)) * n ^ 2 := by
      rw [Subgroup.card_eq_card_quotient_mul_card_subgroup ((scalars n K).subgroupOf (lift L)),
        mul_comm]
      exact Nat.mul_le_mul_left _ (card_quot_le_sq hn0 hab hsc)
    obtain ⟨nn, a, b, hnn, ha, hb, ⟨e⟩⟩ := CentralPres.exists_pres_equiv
      ((scalars n K).subgroupOf (lift L)) (scalars_subgroupOf_le_center _)
      (commutator_mem_scalars_subgroupOf hab) hmH hDlt
    have hzq := card_scalars_subgroupOf_le hn0 (lift L)
    exact ⟨(⟨_, Nat.lt_succ_of_le hzq⟩, fun i => ⟨nn i, hnn i⟩,
      fun i => ⟨a i, lt_of_lt_of_le (ha i) hzq⟩,
      fun i j => ⟨b i j, lt_of_lt_of_le (hb i j) hzq⟩), ⟨e⟩⟩
  choose F hF using key
  have hPeq : ∀ δ δ' : Δ, δ = δ' → Nonempty (P δ ≃* P δ') := by
    rintro δ _ rfl; exact ⟨MulEquiv.refl _⟩
  let g : Set.range F → Subgroup (projectiveSL n K) := fun δ => (δ.2.choose : A).1
  refine ⟨Set.range g, ?_, ?_, ?_⟩
  · rintro _ ⟨δ, rfl⟩
    exact (δ.2.choose : A).2.1
  · have hs := Nat.card_le_card_of_surjective _ (Set.rangeFactorization_surjective (f := g))
    refine hs.trans ((Nat.card_le_card_of_injective (fun δ : Set.range F => (δ : Δ))
      Subtype.val_injective).trans ?_)
    have hcard : Nat.card Δ = (q + 1) * ((2 ^ D) ^ D * (q ^ D * (q ^ D) ^ D)) := by
      simp [Δ, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun]
    rw [hcard]
    have h1 : q + 1 ≤ q ^ 2 := by nlinarith
    have h2 : (2 ^ D) ^ D ≤ (q ^ D) ^ D :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_left hq2 D) D
    have hb := log_sq_bound hn
    calc (q + 1) * ((2 ^ D) ^ D * (q ^ D * (q ^ D) ^ D))
        ≤ q ^ 2 * ((q ^ D) ^ D * (q ^ D * (q ^ D) ^ D)) :=
          Nat.mul_le_mul h1 (Nat.mul_le_mul_right _ h2)
      _ = q ^ (2 + D * D + (D + D * D)) := by
          ring
      _ ≤ q ^ (40 * n) := Nat.pow_le_pow_right (by omega) (by nlinarith)
  · intro L hL hab
    have hLA : L ∈ A := ⟨hL, hab⟩
    have hmem : F ⟨L, hLA⟩ ∈ Set.range F := ⟨_, rfl⟩
    refine ⟨g ⟨_, hmem⟩, ⟨_, rfl⟩, ?_⟩
    set L'' : A := hmem.choose with hL''
    have hFL'' : F L'' = F ⟨L, hLA⟩ := hmem.choose_spec
    obtain ⟨e1⟩ := hF ⟨L, hLA⟩
    obtain ⟨e2⟩ := hF L''
    obtain ⟨e3⟩ := hPeq _ _ hFL''
    exact ⟨e1.trans (e3.symm.trans e2.symm)⟩

open NikolovSegal.MS.ONS in
/-- A `SimpleProdIn L L m T` decomposition gives `L ≃* ∏ i, T i`. -/
theorem nonempty_equiv_pi_of_simpleProdIn {G : Type} [Group G] [Finite G] {L : Subgroup G} {m : ℕ}
    {T : Fin m → Subgroup G} (h : SimpleProdIn L L m T) : Nonempty (L ≃* ∀ i, T i) := by
  classical
  haveI : Fintype G := Fintype.ofFinite G
  have hcomm : Pairwise fun i j : Fin m => ∀ x y : G, x ∈ T i → y ∈ T j → Commute x y :=
    fun i j hij x y hx hy => h.comm i j hij x hx y hy
  let φ : (∀ i, T i) →* G := Subgroup.noncommPiCoprod hcomm
  have hrange : φ.range = L := by
    rw [Subgroup.noncommPiCoprod_range]; exact h.sup
  have hφinj : Function.Injective φ := by
    have hsurj : Function.Surjective φ.rangeRestrict := φ.rangeRestrict_surjective
    have hcard : Nat.card (φ.range) = Nat.card (∀ i, T i) := by
      rw [hrange, h.card, Nat.card_pi]
    have hb := hsurj.bijective_of_nat_card_le (by rw [hcard])
    intro a b hab
    exact hb.1 (Subtype.ext hab)
  exact ⟨((MonoidHom.ofInjective hφinj).trans (MulEquiv.subgroupCongr hrange)).symm⟩

/-- `P ≅ T^k` for a non-abelian simple group `T` and `0 < k`. -/
def IsSimplePower (P : Type) [Group P] (k : ℕ) : Prop :=
  0 < k ∧ ∃ (T : Type) (_ : Group T), IsSimpleGroup T ∧ (¬ ∀ a b : T, a * b = b * a) ∧
    Nonempty (P ≃* (Fin k → T))

theorem IsSimplePower.of_mulEquiv {P Q : Type} [Group P] [Group Q] {k : ℕ}
    (h : IsSimplePower P k) (e : P ≃* Q) : IsSimplePower Q k := by
  obtain ⟨hk, T, _, hT, hn, ⟨f⟩⟩ := h
  exact ⟨hk, T, inferInstance, hT, hn, ⟨e.symm.trans f⟩⟩

instance normal_scalars_subgroupOf {n : ℕ} {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (H : Subgroup (SpecialLinearGroup (Fin n) K)) : ((scalars n K).subgroupOf H).Normal :=
  Subgroup.normal_of_le_center (scalars_subgroupOf_le_center H)

/-- `lift L / (scalars ∩ lift L) ≅ L`. -/
noncomputable def liftQuotEquiv {n : ℕ} {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (L : Subgroup (projectiveSL n K)) :
    (lift L ⧸ (scalars n K).subgroupOf (lift L)) ≃* L := by
  let φ : lift L →* L := ((proj n K).comp (lift L).subtype).codRestrict L (fun x => x.2)
  have hker : φ.ker = (scalars n K).subgroupOf (lift L) := by
    ext x
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, ← proj_eq_one_iff]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have hsurj : Function.Surjective φ := by
    rintro ⟨t, ht⟩
    obtain ⟨x, rfl⟩ := proj_surjective n K t
    exact ⟨⟨x, ht⟩, rfl⟩
  exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)

section CardBound

variable {K : Type} [Field K] [Fintype K]

/-- A finite group with a faithful matrix representation whose commutators are scalar and whose
commutant is scalar has order `≤ n² |K|` (the elements fall into `≤ n²` classes modulo scalars,
by linear independence of simultaneous eigenvectors with distinct characters). -/
theorem card_le_mul_sq_of_scalar_commutators {G : Type} [Group G] [Finite G] {n : ℕ}
    (hn : 0 < n)
    (ρ : G →* Matrix (Fin n) (Fin n) K)
    (hcomm : ∀ g h, ∃ c : K, ρ h * ρ g = c • (ρ g * ρ h))
    (hsc : ∀ X : Matrix (Fin n) (Fin n) K, (∀ g, X * ρ g = ρ g * X) → ∃ c : K, X = c • 1)
    (Z : Subgroup G) (hZ : ∀ g, (∃ c : K, ρ g = c • 1) → g ∈ Z) :
    Nat.card G ≤ n ^ 2 * Nat.card Z := by
  classical
  have hinv : ∀ g, ρ g * ρ g⁻¹ = 1 := fun g => by rw [← map_mul, mul_inv_cancel, map_one]
  have hinv' : ∀ g, ρ g⁻¹ * ρ g = 1 := fun g => by rw [← map_mul, inv_mul_cancel, map_one]
  have uniq : ∀ (g : G) (a b : K), a • ρ g = b • ρ g → a = b := by
    intro g a b h
    have := congrArg (· * ρ g⁻¹) h
    simp only [smul_mul_assoc, hinv] at this
    have := congrFun (congrFun this ⟨0, hn⟩) ⟨0, hn⟩
    simpa using this
  have uniq2 : ∀ (g k : G) (a b : K), a • (ρ g * ρ k) = b • (ρ g * ρ k) → a = b := by
    intro g k a b h
    rw [← map_mul] at h
    exact uniq _ _ _ h
  choose c hc using hcomm
  let χ : G → G →* K := fun g =>
    { toFun := fun h => c g h
      map_one' := by
        apply uniq2 g 1
        have := hc g 1
        simp only [map_one, one_mul, mul_one, one_smul] at this ⊢
        exact this.symm
      map_mul' := by
        intro h h'
        apply uniq2 g (h * h')
        have e1 := hc g (h * h')
        have e2 := hc g h
        have e3 := hc g h'
        rw [e1.symm]
        rw [map_mul]
        calc ρ h * ρ h' * ρ g = ρ h * (ρ h' * ρ g) := by rw [mul_assoc]
          _ = ρ h * (c g h' • (ρ g * ρ h')) := by rw [e3]
          _ = c g h' • (ρ h * ρ g * ρ h') := by rw [mul_smul_comm, ← mul_assoc]
          _ = c g h' • ((c g h • (ρ g * ρ h)) * ρ h') := by rw [e2]
          _ = (c g h * c g h') • (ρ g * (ρ h * ρ h')) := by
            rw [smul_mul_assoc, smul_smul, mul_comm (c g h'), mul_assoc] }
  have hχ : ∀ g h, χ g h = c g h := fun _ _ => rfl
  -- equal characters differ by a scalar
  have hscal : ∀ g g' : G, χ g = χ g' → ∃ s : K, ρ g = s • ρ g' := by
    intro g g' hgg
    obtain ⟨s, hs⟩ := hsc (ρ g * ρ g'⁻¹) (by
      intro h
      have e1 := hc g h
      have e2 := hc g' h
      have e3 : c g h = c g' h := by rw [← hχ, ← hχ, hgg]
      have e4 : ρ g'⁻¹ * ρ h = c g' h • (ρ h * ρ g'⁻¹) := by
        calc ρ g'⁻¹ * ρ h = ρ g'⁻¹ * (ρ h * ρ g') * ρ g'⁻¹ := by
              rw [mul_assoc (ρ g'⁻¹), mul_assoc, hinv, mul_one]
          _ = _ := by
            rw [e2, mul_smul_comm, smul_mul_assoc, ← mul_assoc, hinv', one_mul]
      calc ρ g * ρ g'⁻¹ * ρ h = ρ g * (ρ g'⁻¹ * ρ h) := by rw [mul_assoc]
        _ = c g h • (ρ g * (ρ h * ρ g'⁻¹)) := by rw [e4, mul_smul_comm, e3]
        _ = c g h • (ρ g * ρ h) * ρ g'⁻¹ := by rw [← mul_assoc, smul_mul_assoc]
        _ = _ := by rw [← e1, mul_assoc])
    refine ⟨s, ?_⟩
    have := congrArg (· * ρ g') hs
    simpa [mul_assoc, hinv', smul_mul_assoc] using this
  let R : Set (G →* K) := Set.range χ
  haveI : Finite R := (Set.finite_range χ).to_subtype
  haveI : Fintype R := Fintype.ofFinite R
  choose r hr using fun x : R => x.2
  have hcr : ∀ (x : R) h, c (r x) h = x.1 h := fun x h => by rw [← hχ, hr x]
  have hli : LinearIndependent K (fun x : R => ρ (r x)) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have hM : ∀ h, (∑ x : R, (a x * x.1 h) • ρ (r x)) = 0 := by
      intro h
      have h1 : ρ h * (∑ x : R, a x • ρ (r x)) * ρ h⁻¹ = ∑ x : R, (a x * x.1 h) • ρ (r x) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [mul_smul_comm, hc (r x) h, hcr]
        simp only [smul_mul_assoc, smul_smul, mul_assoc, hinv, mul_one, mul_comm]
      rw [← h1, ha, mul_zero, zero_mul]
    have hD := (linearIndependent_monoidHom G K).comp (Subtype.val : R → G →* K)
      Subtype.val_injective
    rw [Fintype.linearIndependent_iff] at hD
    have hb : ∀ p q, a i * ρ (r i) p q = 0 := by
      intro p q
      refine hD (fun x => a x * ρ (r x) p q) ?_ i
      funext h
      have := congrFun (congrFun (hM h) p) q
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at this
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Function.comp]
      rw [← Matrix.zero_apply p q (α := K), ← this]
      exact Finset.sum_congr rfl fun x _ => by ring
    by_contra hai
    have h0 : ρ (r i) = 0 := by
      ext p q
      simpa [hai] using hb p q
    have := hinv (r i)
    rw [h0, zero_mul] at this
    have := congrFun (congrFun this ⟨0, hn⟩) ⟨0, hn⟩
    simp at this
  have hRle : Fintype.card R ≤ n ^ 2 := by
    have := hli.fintype_card_le_finrank
    simpa [Module.finrank_matrix, sq] using this
  -- injection into R × Z
  have hs : ∀ g : G, ∃ s : K, ρ g = s • ρ (r ⟨χ g, g, rfl⟩) :=
    fun g => hscal g _ (hr ⟨χ g, g, rfl⟩).symm
  choose s hs using hs
  have hmem : ∀ g : G, g * (r ⟨χ g, g, rfl⟩)⁻¹ ∈ Z := fun g =>
    hZ _ ⟨s g, by rw [map_mul, hs g, smul_mul_assoc, hinv]⟩
  let F : G → R × Z := fun g => (⟨χ g, g, rfl⟩, ⟨g * (r ⟨χ g, g, rfl⟩)⁻¹, hmem g⟩)
  have hF : Function.Injective F := by
    intro g g' h
    simp only [F, Prod.mk.injEq, Subtype.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have h1' : (⟨χ g, g, rfl⟩ : R) = ⟨χ g', g', rfl⟩ := h1
    rw [h1'] at h2
    exact mul_right_cancel h2
  calc Nat.card G ≤ Nat.card (R × Z) := Nat.card_le_card_of_injective F hF
    _ = Fintype.card R * Nat.card Z := by
      rw [Nat.card_prod, Nat.card_eq_fintype_card (α := R)]
    _ ≤ _ := Nat.mul_le_mul_right _ hRle

/-- The elements of `G` acting by scalar matrices under `ρ`. -/
def scalarElts {G : Type} [Group G] {n : ℕ} (hn : 0 < n) (ρ : G →* Matrix (Fin n) (Fin n) K) :
    Subgroup G where
  carrier := {g | ∃ c : K, ρ g = c • 1}
  mul_mem' := by
    rintro a b ⟨c, hc⟩ ⟨d, hd⟩
    exact ⟨c * d, by rw [map_mul, hc, hd, smul_mul_assoc, mul_smul_comm, mul_one, smul_smul]⟩
  one_mem' := ⟨1, by simp⟩
  inv_mem' := by
    rintro a ⟨c, hc⟩
    refine ⟨c⁻¹, ?_⟩
    have h1 : ρ a * ρ a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [hc, zero_smul, zero_mul] at h1
      have := congrFun (congrFun h1 ⟨0, hn⟩) ⟨0, hn⟩
      simp at this
    rw [hc, smul_mul_assoc, one_mul] at h1
    calc ρ a⁻¹ = c⁻¹ • (c • ρ a⁻¹) := by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
      _ = _ := by rw [h1]

theorem mem_scalarElts_iff {G : Type} [Group G] {n : ℕ} (hn : 0 < n)
    (ρ : G →* Matrix (Fin n) (Fin n) K) (g : G) :
    g ∈ scalarElts hn ρ ↔ ∃ c : K, ρ g = c • 1 := Iff.rfl

/-- The scalar entry of an element of `scalarElts`. -/
noncomputable def scalarEltsEntry {G : Type} [Group G] {n : ℕ} (hn : 0 < n)
    (ρ : G →* Matrix (Fin n) (Fin n) K) : scalarElts hn ρ →* K where
  toFun z := ρ z.1 ⟨0, hn⟩ ⟨0, hn⟩
  map_one' := by simp
  map_mul' z w := by
    obtain ⟨c, hc⟩ := z.2
    obtain ⟨d, hd⟩ := w.2
    show ρ (z.1 * w.1) ⟨0, hn⟩ ⟨0, hn⟩ = ρ z.1 ⟨0, hn⟩ ⟨0, hn⟩ * ρ w.1 ⟨0, hn⟩ ⟨0, hn⟩
    rw [map_mul, hc, hd, smul_mul_assoc, mul_smul_comm, mul_one, smul_smul]
    simp

theorem scalarEltsEntry_injective {G : Type} [Group G] {n : ℕ} (hn : 0 < n)
    (ρ : G →* Matrix (Fin n) (Fin n) K) (hρ : Function.Injective ρ) :
    Function.Injective (scalarEltsEntry hn ρ) := by
  intro z w h
  obtain ⟨c, hc⟩ := z.2
  obtain ⟨d, hd⟩ := w.2
  have h' : c = d := by
    have : ρ z.1 ⟨0, hn⟩ ⟨0, hn⟩ = ρ w.1 ⟨0, hn⟩ ⟨0, hn⟩ := h
    rw [hc, hd] at this
    simpa using this
  exact Subtype.ext (hρ (by rw [hc, hd, h']))

theorem isCyclic_scalarElts {G : Type} [Group G] {n : ℕ} (hn : 0 < n)
    (ρ : G →* Matrix (Fin n) (Fin n) K) (hρ : Function.Injective ρ) :
    IsCyclic (scalarElts hn ρ) :=
  haveI : Finite (scalarElts hn ρ) := Finite.of_injective _ (scalarEltsEntry_injective hn ρ hρ)
  isCyclic_of_injective_ringHom (scalarEltsEntry hn ρ) (scalarEltsEntry_injective hn ρ hρ)

theorem card_scalarElts_le {G : Type} [Group G] {n : ℕ} (hn : 0 < n)
    (ρ : G →* Matrix (Fin n) (Fin n) K) (hρ : Function.Injective ρ) :
    Nat.card (scalarElts hn ρ) ≤ Fintype.card K := by
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective _ (scalarEltsEntry_injective hn ρ hρ)

/-- A finite group with a faithful matrix representation whose commutators are scalar and whose
commutant is scalar has order `≤ n² |K|`. -/
theorem card_le_of_scalar_commutators {G : Type} [Group G] [Finite G] {n : ℕ} (hn : 0 < n)
    (ρ : G →* Matrix (Fin n) (Fin n) K) (hρ : Function.Injective ρ)
    (hcomm : ∀ g h, ∃ c : K, ρ h * ρ g = c • (ρ g * ρ h))
    (hsc : ∀ X : Matrix (Fin n) (Fin n) K, (∀ g, X * ρ g = ρ g * X) → ∃ c : K, X = c • 1) :
    Nat.card G ≤ n ^ 2 * Fintype.card K :=
  (card_le_mul_sq_of_scalar_commutators hn ρ hcomm hsc (scalarElts hn ρ) fun _ hg => hg).trans
    (Nat.mul_le_mul_left _ (card_scalarElts_le hn ρ hρ))

end CardBound

/-- **C, abelian case** (no CFSG).  For `L ∈ D` abelian, `k(Ĺ) ≤ |Ĺ| ≤ |K|^{cn}`.
Sketch: `Ĺ` has `Ĺ' ≤ Z` (scalars, `|Z| ≤ |K|`), `Ĺ/Z` elementary abelian of order `r^{2m}`
with `r^m ∣ n` (abs. irreducibility, non-degenerate commutator form), so `|Ĺ| ≤ |K| n²`. -/
theorem classNumber_le_comm : ∃ c : ℕ, ∀ n : ℕ, 3 ≤ n →
    ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K], ∀ L ∈ absIrredFamily n K,
      (∀ x ∈ L, ∀ y ∈ L, x * y = y * x) →
      Nat.card (ConjClasses (lift L)) ≤ Fintype.card K ^ (c * n) := by
  classical
  refine ⟨3, fun n hn K _ _ _ L hL hab => ?_⟩
  let ρ : lift L →* Matrix (Fin n) (Fin n) K :=
    { toFun := fun g => (g : SpecialLinearGroup (Fin n) K).1
      map_one' := rfl
      map_mul' := fun a b => by simp }
  have hρ : Function.Injective ρ := fun a b h =>
    Subtype.ext (Subtype.ext h)
  have hcomm : ∀ g h : lift L, ∃ c : K, ρ h * ρ g = c • (ρ g * ρ h) := by
    intro g h
    have h1 : proj n K ((h : SpecialLinearGroup (Fin n) K) * g *
        ((g : SpecialLinearGroup (Fin n) K) * h)⁻¹) = 1 := by
      rw [map_mul, map_inv, map_mul, map_mul, hab _ h.2 _ g.2, mul_inv_cancel]
    obtain ⟨c, -, hc⟩ := (proj_eq_one_iff.1 h1)
    refine ⟨c, ?_⟩
    have h2 : (h : SpecialLinearGroup (Fin n) K) * g =
        ((h : SpecialLinearGroup (Fin n) K) * g * ((g : SpecialLinearGroup (Fin n) K) * h)⁻¹) *
          ((g : SpecialLinearGroup (Fin n) K) * h) := by group
    have h4 : ((h : SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *
        ((g : SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) =
        (((h : SpecialLinearGroup (Fin n) K) * g * ((g : SpecialLinearGroup (Fin n) K) * h)⁻¹ :
          SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *
        (((g : SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) *
        ((h : SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K)) := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, ← Matrix.SpecialLinearGroup.coe_mul,
        ← Matrix.SpecialLinearGroup.coe_mul, ← h2]
    rw [hc, Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul] at h4
    exact h4
  have hsc : ∀ X : Matrix (Fin n) (Fin n) K, (∀ g, X * ρ g = ρ g * X) → ∃ c : K, X = c • 1 :=
    fun X hX => hL.2.2.2 X fun g hg => hX ⟨g, hg⟩
  have hcard := card_le_of_scalar_commutators (by omega) ρ hρ hcomm hsc
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hk : Nat.card (ConjClasses (lift L)) ≤ Nat.card (lift L) :=
    Nat.card_le_card_of_surjective _ ConjClasses.mk_surjective
  refine hk.trans (hcard.trans ?_)
  have h1 : n ≤ Fintype.card K ^ n :=
    (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left hq n)
  calc n ^ 2 * Fintype.card K ≤ (Fintype.card K ^ n) ^ 2 * Fintype.card K ^ 1 := by
        gcongr; simpa using hq
    _ = Fintype.card K ^ (2 * n + 1) := by rw [← pow_mul, ← pow_add]; ring_nf
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

/-- `k(H) ≤ |ker f| · k(G)` for a surjective homomorphism `f : H → G` of finite groups. -/
theorem card_conjClasses_le_ker_mul {H G : Type*} [Group H] [Group G] [Finite H] [Finite G] (f : H →* G)
    (hf : Function.Surjective f) :
    Nat.card (ConjClasses H) ≤ Nat.card f.ker * Nat.card (ConjClasses G) := by
  classical
  haveI := Fintype.ofFinite H
  haveI := Fintype.ofFinite G
  haveI := Fintype.ofFinite f.ker
  haveI : Fintype (ConjClasses H) := Fintype.ofFinite _
  haveI : Fintype (ConjClasses G) := Fintype.ofFinite _
  simp only [Nat.card_eq_fintype_card]
  have key := Finset.card_le_mul_card_image (Finset.univ : Finset (ConjClasses H))
    (f := ConjClasses.map f) (Fintype.card f.ker) (by
      intro a ha
      obtain ⟨c0, -, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨h0, rfl⟩ := ConjClasses.mk_surjective c0
      refine (Finset.card_le_card (t := Finset.univ.image
        fun z : f.ker => ConjClasses.mk (h0 * (z : H))) ?_).trans
        (Finset.card_image_le.trans (by simp))
      intro x hx
      obtain ⟨h, rfl⟩ := ConjClasses.mk_surjective x
      have hx' := (Finset.mem_filter.1 hx).2
      change ConjClasses.mk (f h) = ConjClasses.mk (f h0) at hx'
      obtain ⟨c, hc⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 hx')
      obtain ⟨y, rfl⟩ := hf c
      refine Finset.mem_image.2 ⟨⟨h0⁻¹ * y * h * y⁻¹, ?_⟩, Finset.mem_univ _, ?_⟩
      · rw [MonoidHom.mem_ker]; simp only [map_mul, map_inv]
        have : f h = (f y)⁻¹ * f h0 * f y := by rw [← hc]; group
        rw [this]; group
      · refine (ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨y, ?_⟩)).symm
        group)
  have hsurj : (Finset.univ : Finset (ConjClasses H)).image (ConjClasses.map f) ≤
      Finset.univ := Finset.subset_univ _
  calc Fintype.card (ConjClasses H) = (Finset.univ : Finset (ConjClasses H)).card := by simp
    _ ≤ _ := key
    _ ≤ _ := Nat.mul_le_mul_left _ (by simpa using Finset.card_le_univ _)

/-- Conjugacy classes of a finite power: `ConjClasses (Fin k → T) ≃ (Fin k → ConjClasses T)`. -/
noncomputable def conjClassesPiEquiv (k : ℕ) (T : Type) [Group T] :
    ConjClasses (Fin k → T) ≃ (Fin k → ConjClasses T) :=
  Equiv.ofBijective
    (fun c i => ConjClasses.map (Pi.evalMonoidHom (fun _ : Fin k => T) i) c) (by
    constructor
    · intro a b hab
      obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective a
      obtain ⟨y, rfl⟩ := ConjClasses.mk_surjective b
      have h : ∀ i, IsConj (x i) (y i) := fun i =>
        ConjClasses.mk_eq_mk_iff_isConj.1 (congrFun hab i)
      choose c hc using fun i => isConj_iff.1 (h i)
      refine ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨c, ?_⟩)
      funext i
      exact hc i
    · intro f
      choose g hg using fun i => ConjClasses.mk_surjective (f i)
      refine ⟨ConjClasses.mk g, funext fun i => ?_⟩
      exact (hg i))

/-- `k(T^m) = k(T)^m`. -/
theorem card_conjClasses_pi (k : ℕ) (T : Type) [Group T] :
    Nat.card (ConjClasses (Fin k → T)) = Nat.card (ConjClasses T) ^ k := by
  rw [Nat.card_congr (conjClassesPiEquiv k T), Nat.card_pi]
  simp

/-- Class numbers are invariant under isomorphism. -/
theorem card_conjClasses_congr {G H : Type} [Group G] [Group H] (e : G ≃* H) :
    Nat.card (ConjClasses G) = Nat.card (ConjClasses H) :=
  Nat.card_congr
    { toFun := ConjClasses.map e.toMonoidHom
      invFun := ConjClasses.map e.symm.toMonoidHom
      left_inv := fun c => by
        obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective c
        exact congrArg ConjClasses.mk (e.symm_apply_apply x)
      right_inv := fun c => by
        obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective c
        exact congrArg ConjClasses.mk (e.apply_symm_apply x) }

theorem isSimpleGroup_projectiveSL' {k : Type} [Field k] {n : ℕ} (hn : 3 ≤ n) :
    IsSimpleGroup (projectiveSL n k) := by
  have := (CFSG.LinearGroups.linear_projective_simple (K := k) (n := n) (by omega)
    (Or.inl hn)).2.1
  exact (CFSG.LocalAnalysis.ComponentInitial.LinearCover.projectiveSpecialLinearEquivProjectiveSL
    n k).symm.isSimpleGroup

end NikolovSegal.MS.PSL
