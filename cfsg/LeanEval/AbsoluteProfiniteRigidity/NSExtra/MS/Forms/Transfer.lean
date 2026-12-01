module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.Scheme
public import CFSG.Open.StatedDefs

/-!
# Natural schemes from linear structures (forms families of Mann–Shalev)

`BLUEPRINT-MSForms.md` §2.  This file is part of the APR overlay proving the Mann–Shalev /
Nikolov–Segal class bound (Nikolov–Segal, Ann. Math. 165 (2007), arXiv 1102.3037; Mann–Shalev,
"Simple groups, permutation groups, and probability") for the classical groups.  It transfers
linear-algebra data on `GL ι K` to natural schemes (`MS.HasScheme`).

Let `Ŝ ≤ GL ι K` and `S = StatedProj Ŝ = Ŝ ⧸ (scalars ∩ Ŝ)`.  Suppose every
automorphism of `S` is induced by a *semilinear conjugation* `M ↦ A · φ(M) · A⁻¹` of `GL ι K`
normalising `Ŝ` (`AutSemilinear`; true for the classical groups by the corpus' automorphism
normal forms, excluding graph automorphisms in small rank).  Then a natural scheme on `S`
(`MS.HasScheme`) can be produced from a map `Y : Subgroup (GL ι K) → Subgroup (GL ι K)`
on the preimages `lift L` (`hasScheme_of_linear`):
* `lift L ≤ Y (lift L)`, the scalars lie in `Y (lift L)`, and `Ŝ ⊄ Y (lift L)`;
* a semilinear conjugation normalising `Ŝ` and fixing `lift L` fixes `Y (lift L)`;
* the subgroups `Y (lift L)` lie in `≤ B` orbits of the semilinear conjugations normalising `Ŝ`.
Typically `Y` is the stabiliser of a linear structure attached to `lift L` (a subspace, a
decomposition, a subalgebra) or the normaliser of `lift L`.  The five concrete choices of `Y`
(following Aschbacher's 1984 classification, cf. Kleidman–Liebeck, ch. 4) are in `Schemes.lean`.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix CFSG.Open

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]

/-- Entrywise application of a field automorphism, as an automorphism of `GL ι K`. -/
noncomputable def fieldAutGL (φ : K ≃+* K) : GL ι K ≃* GL ι K where
  toFun := Matrix.GeneralLinearGroup.map φ.toRingHom
  invFun := Matrix.GeneralLinearGroup.map φ.symm.toRingHom
  left_inv A := by ext; simp
  right_inv A := by ext; simp
  map_mul' := map_mul _

/-- The semilinear conjugation `M ↦ A · φ(M) · A⁻¹`. -/
noncomputable def semiConj (A : GL ι K) (φ : K ≃+* K) : GL ι K ≃* GL ι K :=
  (fieldAutGL φ).trans (MulAut.conj A)

/-- `(A, φ)` normalises `Ŝ`. -/
def SemiNormalizes (Ŝ : Subgroup (GL ι K)) (A : GL ι K) (φ : K ≃+* K) : Prop :=
  Ŝ.map (semiConj A φ).toMonoidHom = Ŝ

/-- The quotient map `Ŝ → StatedProj Ŝ`. -/
abbrev projS (Ŝ : Subgroup (GL ι K)) : Ŝ →* StatedProj Ŝ :=
  QuotientGroup.mk' ((StatedScalars ι K).subgroupOf Ŝ)

/-- The preimage in `GL ι K` of a subgroup of `StatedProj Ŝ`. -/
def liftS (Ŝ : Subgroup (GL ι K)) (L : Subgroup (StatedProj Ŝ)) : Subgroup (GL ι K) :=
  (L.comap (projS Ŝ)).map Ŝ.subtype

/-- Every automorphism of `StatedProj Ŝ` is induced by a semilinear conjugation normalising `Ŝ`. -/
def AutSemilinear (Ŝ : Subgroup (GL ι K)) : Prop :=
  ∀ α : MulAut (StatedProj Ŝ), ∃ (A : GL ι K) (φ : K ≃+* K), SemiNormalizes Ŝ A φ ∧
    ∀ x y : Ŝ, (y : GL ι K) = semiConj A φ x → α (projS Ŝ x) = projS Ŝ y

/-- The scheme in `StatedProj Ŝ` attached to `Y`: the image of `Y (lift L) ∩ Ŝ`. -/
def schemeOf (Ŝ : Subgroup (GL ι K)) (Y : Subgroup (GL ι K) → Subgroup (GL ι K))
    (L : Subgroup (StatedProj Ŝ)) : Subgroup (StatedProj Ŝ) :=
  ((Y (liftS Ŝ L)).subgroupOf Ŝ).map (projS Ŝ)

section Aux

variable {Ŝ : Subgroup (GL ι K)}

/-- If `A, φ` semilinearly normalise `Ŝ`, then `semiConj A φ` maps `Ŝ` into `Ŝ`. -/
lemma semiConj_mem {A : GL ι K} {φ : K ≃+* K} (h : SemiNormalizes Ŝ A φ) {x : GL ι K}
    (hx : x ∈ Ŝ) : semiConj A φ x ∈ Ŝ := by
  rw [← h]; exact ⟨x, hx, rfl⟩

/-- The inverse semilinear conjugation also maps `Ŝ` into `Ŝ`. -/
lemma semiConj_symm_mem {A : GL ι K} {φ : K ≃+* K} (h : SemiNormalizes Ŝ A φ) {y : GL ι K}
    (hy : y ∈ Ŝ) : (semiConj A φ).symm y ∈ Ŝ := by
  rw [← h] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  simpa using hx

/-- A semilinear conjugation sends the scalar `a` to the scalar `φ a`. -/
lemma semiConj_scalar (A : GL ι K) (φ : K ≃+* K) (a : Kˣ) :
    semiConj A φ (Matrix.GeneralLinearGroup.scalar ι a) =
      Matrix.GeneralLinearGroup.scalar ι (Units.map φ.toMonoidHom a) := by
  have h1 : fieldAutGL (ι := ι) φ (Matrix.GeneralLinearGroup.scalar ι a) =
      Matrix.GeneralLinearGroup.scalar ι (Units.map φ.toMonoidHom a) := by
    ext i j
    simp [fieldAutGL, Matrix.GeneralLinearGroup.map, Matrix.scalar_apply, Matrix.diagonal_apply]
    split_ifs <;> simp
  have h2 : ∀ b : Kˣ, A * Matrix.GeneralLinearGroup.scalar ι b * A⁻¹ =
      Matrix.GeneralLinearGroup.scalar ι b := by
    intro b
    have : Matrix.GeneralLinearGroup.scalar ι b ∈ Subgroup.center (GL ι K) := by
      rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]; exact ⟨b, rfl⟩
    rw [Subgroup.mem_center_iff.mp this A]
    simp
  show A * (fieldAutGL (ι := ι) φ _) * A⁻¹ = _
  rw [h1, h2]

/-- A semilinear conjugation preserves the subgroup of scalar matrices. -/
lemma semiConj_scalar_mem (A : GL ι K) (φ : K ≃+* K) {g : GL ι K}
    (hg : g ∈ StatedScalars ι K) : semiConj A φ g ∈ StatedScalars ι K := by
  obtain ⟨a, rfl⟩ := hg
  rw [semiConj_scalar]; exact ⟨_, rfl⟩

/-- The inverse of a semilinear conjugation preserves the subgroup of scalar matrices. -/
lemma semiConj_scalar_mem' (A : GL ι K) (φ : K ≃+* K) {g : GL ι K}
    (hg : g ∈ StatedScalars ι K) : (semiConj A φ).symm g ∈ StatedScalars ι K := by
  obtain ⟨a, rfl⟩ := hg
  refine ⟨Units.map φ.symm.toMonoidHom a, ?_⟩
  apply (semiConj A φ).injective
  rw [MulEquiv.apply_symm_apply, semiConj_scalar]
  congr 1
  ext; simp

/-- Restriction of a normalising semilinear conjugation to `Ŝ`. -/
noncomputable def restrS {A : GL ι K} {φ : K ≃+* K} (h : SemiNormalizes Ŝ A φ) : Ŝ ≃* Ŝ where
  toFun x := ⟨semiConj A φ x, semiConj_mem h x.2⟩
  invFun y := ⟨(semiConj A φ).symm y, semiConj_symm_mem h y.2⟩
  left_inv x := by ext; simp
  right_inv y := by ext; simp
  map_mul' x y := by ext; simp

/-- The automorphism of `StatedProj Ŝ` induced by a normalising semilinear conjugation. -/
noncomputable def inducedAut {A : GL ι K} {φ : K ≃+* K} (h : SemiNormalizes Ŝ A φ) :
    MulAut (StatedProj Ŝ) :=
  QuotientGroup.congr ((StatedScalars ι K).subgroupOf Ŝ) ((StatedScalars ι K).subgroupOf Ŝ)
    (restrS h) (by
      ext y
      simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact semiConj_scalar_mem A φ hx
      · intro hy
        exact ⟨(restrS h).symm y, semiConj_scalar_mem' A φ hy, by simp⟩)

/-- The induced automorphism of `StatedProj Ŝ` acts on the class of `x` by `restrS`. -/
lemma inducedAut_mk {A : GL ι K} {φ : K ≃+* K} (h : SemiNormalizes Ŝ A φ) (x : Ŝ) :
    inducedAut h (projS Ŝ x) = projS Ŝ (restrS h x) := rfl

/-- The projection `Ŝ → StatedProj Ŝ` is surjective. -/
lemma projS_surj : Function.Surjective (projS (ι := ι) (K := K) Ŝ) := QuotientGroup.mk_surjective

/-- Two elements of `Ŝ` have the same image in `StatedProj Ŝ` iff their quotient is a scalar. -/
lemma projS_eq_iff (x y : Ŝ) : projS Ŝ x = projS Ŝ y ↔ ((x⁻¹ * y : Ŝ) : GL ι K) ∈ StatedScalars ι K :=
  QuotientGroup.eq

/-- Membership in the preimage `liftS Ŝ L` of a subgroup `L` of `StatedProj Ŝ`. -/
lemma mem_liftS {L : Subgroup (StatedProj Ŝ)} {g : GL ι K} :
    g ∈ liftS Ŝ L ↔ ∃ h : g ∈ Ŝ, projS Ŝ ⟨g, h⟩ ∈ L := by
  simp [liftS, Subgroup.mem_map]

/-- Membership in `schemeOf Ŝ Y L`: the image in `StatedProj Ŝ` of the elements of `Ŝ` lying in `Y (liftS Ŝ L)`. -/
lemma mem_schemeOf {Y : Subgroup (GL ι K) → Subgroup (GL ι K)} {L : Subgroup (StatedProj Ŝ)}
    {z : StatedProj Ŝ} : z ∈ schemeOf Ŝ Y L ↔ ∃ s : Ŝ, (s : GL ι K) ∈ Y (liftS Ŝ L) ∧ projS Ŝ s = z := by
  simp [schemeOf, Subgroup.mem_map, Subgroup.mem_subgroupOf]

/-- If the scalars lie in `Y (liftS Ŝ L)`, then `projS s ∈ schemeOf Ŝ Y L` iff `s ∈ Y (liftS Ŝ L)`. -/
lemma mem_schemeOf_proj {Y : Subgroup (GL ι K) → Subgroup (GL ι K)} {L : Subgroup (StatedProj Ŝ)}
    (hscal : StatedScalars ι K ≤ Y (liftS Ŝ L)) (s : Ŝ) :
    projS Ŝ s ∈ schemeOf Ŝ Y L ↔ (s : GL ι K) ∈ Y (liftS Ŝ L) := by
  rw [mem_schemeOf]
  constructor
  · rintro ⟨y, hy, hys⟩
    have := (projS_eq_iff y s).1 hys
    have h2 := (Y (liftS Ŝ L)).mul_mem hy (hscal this)
    simpa using h2
  · intro h; exact ⟨s, h, rfl⟩

end Aux

/-- **Linear schemes give natural schemes.** (`[Finite K]` is needed so that `Nat.card` of the
finite orbit sets is meaningful.) -/
theorem hasScheme_of_linear [Finite K] {Ŝ : Subgroup (GL ι K)} (hAut : AutSemilinear Ŝ)
    {D : Set (Subgroup (StatedProj Ŝ))} {B : ℕ} (Y : Subgroup (GL ι K) → Subgroup (GL ι K))
    (hle : ∀ L ∈ D, liftS Ŝ L ≤ Y (liftS Ŝ L))
    (hscal : ∀ L ∈ D, StatedScalars ι K ≤ Y (liftS Ŝ L))
    (hne : ∀ L ∈ D, ¬ Ŝ ≤ Y (liftS Ŝ L))
    (hnat : ∀ (A : GL ι K) (φ : K ≃+* K), SemiNormalizes Ŝ A φ → ∀ L ∈ D,
      (liftS Ŝ L).map (semiConj A φ).toMonoidHom = liftS Ŝ L →
      (Y (liftS Ŝ L)).map (semiConj A φ).toMonoidHom = Y (liftS Ŝ L))
    (horb : ∃ R : Set (Subgroup (GL ι K)), Nat.card R ≤ B ∧ ∀ L ∈ D, ∃ r ∈ R,
      ∃ (A : GL ι K) (φ : K ≃+* K), SemiNormalizes Ŝ A φ ∧
        r.map (semiConj A φ).toMonoidHom = Y (liftS Ŝ L)) :
    HasScheme D B := by
  obtain ⟨R, hRB, hR⟩ := horb
  refine ⟨schemeOf Ŝ Y, ?_, ?_, ?_⟩
  · intro L hL
    refine ⟨?_, ?_⟩
    · intro z hz
      obtain ⟨s, rfl⟩ := projS_surj z
      rw [mem_schemeOf_proj (hscal L hL)]
      exact hle L hL (mem_liftS.2 ⟨s.2, hz⟩)
    · intro htop
      apply hne L hL
      intro g hg
      have : projS Ŝ ⟨g, hg⟩ ∈ schemeOf Ŝ Y L := htop ▸ Subgroup.mem_top _
      exact (mem_schemeOf_proj (hscal L hL) _).1 this
  · intro α L hL hα
    obtain ⟨A, φ, hN, hind⟩ := hAut α
    set c := semiConj A φ with hc
    have hlift : (liftS Ŝ L).map c.toMonoidHom = liftS Ŝ L := by
      ext g
      simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨hxS, hxL⟩ := mem_liftS.1 hx
        refine mem_liftS.2 ⟨semiConj_mem hN hxS, ?_⟩
        have := hind ⟨x, hxS⟩ ⟨c x, semiConj_mem hN hxS⟩ rfl
        rw [← this, ← hα]
        exact ⟨_, hxL, rfl⟩
      · intro hg
        obtain ⟨hgS, hgL⟩ := mem_liftS.1 hg
        obtain ⟨x, hxS, hx⟩ : g ∈ Ŝ.map c.toMonoidHom := by rw [hN]; exact hgS
        refine ⟨x, mem_liftS.2 ⟨hxS, ?_⟩, hx⟩
        have h1 := hind ⟨x, hxS⟩ ⟨g, hgS⟩ hx.symm
        have h2 : projS Ŝ ⟨g, hgS⟩ ∈ L.map α.toMonoidHom := by rw [hα]; exact hgL
        obtain ⟨l, hl, hl2⟩ := h2
        have : projS Ŝ ⟨x, hxS⟩ = l := α.injective (by rw [h1]; exact hl2.symm)
        rw [this]; exact hl
    have hY := hnat A φ hN L hL hlift
    ext z
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨s, rfl⟩ := projS_surj w
      rw [mem_schemeOf_proj (hscal L hL)] at hw
      have := hind s ⟨c s, semiConj_mem hN s.2⟩ rfl
      rw [this, mem_schemeOf_proj (hscal L hL)]
      rw [← hY]; exact ⟨_, hw, rfl⟩
    · intro hz
      obtain ⟨t, rfl⟩ := projS_surj z
      rw [mem_schemeOf_proj (hscal L hL)] at hz
      have hz' : (t : GL ι K) ∈ (Y (liftS Ŝ L)).map c.toMonoidHom := by rw [hY]; exact hz
      obtain ⟨u, hu, hut⟩ := hz'
      have huS : u ∈ Ŝ := by
        have := semiConj_symm_mem hN t.2
        have e : c.symm t = u := by rw [← hut]; simp
        rwa [e] at this
      refine ⟨projS Ŝ ⟨u, huS⟩, ?_, ?_⟩
      · rw [mem_schemeOf_proj (hscal L hL)]; exact hu
      · have := hind ⟨u, huS⟩ t hut.symm
        simpa using this
  · refine ⟨(fun r => (r.subgroupOf Ŝ).map (projS Ŝ)) '' R, ?_, ?_⟩
    · have hfin : R.Finite := Set.toFinite R
      rw [Nat.card_coe_set_eq]
      exact (Set.ncard_image_le hfin).trans (by rwa [Nat.card_coe_set_eq] at hRB)
    · intro L hL
      obtain ⟨r, hr, A, φ, hN, hrY⟩ := hR L hL
      refine ⟨_, ⟨r, hr, rfl⟩, inducedAut hN, ?_⟩
      ext z
      simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
      constructor
      · rintro ⟨w, ⟨s, hs, rfl⟩, rfl⟩
        rw [inducedAut_mk, mem_schemeOf]
        refine ⟨restrS hN s, ?_, rfl⟩
        rw [← hrY]
        exact ⟨s, hs, rfl⟩
      · intro hz
        obtain ⟨s, hs, rfl⟩ := mem_schemeOf.1 hz
        rw [← hrY] at hs
        obtain ⟨u, hu, hus⟩ := hs
        refine ⟨projS Ŝ ((restrS hN).symm s), ⟨(restrS hN).symm s, ?_, rfl⟩, ?_⟩
        · show (((restrS hN).symm s : Ŝ) : GL ι K) ∈ r
          have : ((restrS hN).symm s : GL ι K) = u := by
            show (semiConj A φ).symm s = u
            rw [← hus]; simp
          rw [this]; exact hu
        · rw [inducedAut_mk]; simp

end NikolovSegal.MS.Forms
