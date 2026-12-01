module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Scheme2cAlg

/-! # Forms families: Scheme2c (`BLUEPRINT-MSForms.md` §2)

Case 2c (tensor decomposition): `Z(C) = K`, `C = commutant (Ĺ)` not scalar.  The scheme is
`Y Ĺ = N(C)`, except when `C = M_ι(K)` (i.e. `Ĺ` is scalar, `L = 1`), where `Y Ĺ` is the group of
scalars (the normaliser would be everything).  Properness: `S` acts faithfully on `C` and on its
centraliser `C'` (both non-scalar), and one of them has `≤ |K|^(2|ι|)` automorphisms
(`aut_small`), contradicting `|S| > |K|^(2|ι|)`.

**References.** Aschbacher, *On the maximal subgroups of the finite classical groups*, Invent. Math. 76 (1984); Kleidman–Liebeck, *The subgroup structure of the finite classical groups*, Ch. 4; the scheme count is the Mann–Shalev step of Nikolov–Segal, *On finitely generated profinite groups, I*, Ann. Math. 165 (2007) (arXiv 1102.3037), §§ on the class bound.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix CFSG.Open NikolovSegal.KeyThm.T1.ClassNum

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]
variable [Fintype K] {Ŝ G : Subgroup (GL ι K)} {σ : K →+* K} {ε : K}
  {B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K}

open Classical in
/-- The scheme map attached to a subalgebra: its normaliser, or the scalars if it is everything. -/
noncomputable def Y2cAlg (C : Subalgebra K (Matrix ι ι K)) : Subgroup (GL ι K) :=
  if C = ⊤ then StatedScalars ι K else normSet (C : Set (Matrix ι ι K))

/-- The scheme map of case 2c. -/
noncomputable def Y2c (H : Subgroup (GL ι K)) : Subgroup (GL ι K) := Y2cAlg (commutant H)

/-- Semilinear conjugation with `φ = id` is ordinary conjugation by `g`. -/
lemma semiConj_refl_eq (g : GL ι K) :
    (semiConj g (RingEquiv.refl K) : GL ι K ≃* GL ι K) = MulAut.conj g := by
  ext1 x
  simp only [semiConj, MulEquiv.trans_apply]
  have : fieldAutGL (ι := ι) (RingEquiv.refl K) x = x := by
    ext; simp [fieldAutGL]
  rw [this]

/-- Scalar matrices normalise every set of matrices. -/
lemma scalars_le_normSet (C : Set (Matrix ι ι K)) : StatedScalars ι K ≤ normSet C := by
  intro x hx X
  have h := scalar_mul_comm hx X
  have : (x : Matrix ι ι K) * X * ((x⁻¹ : GL ι K) : Matrix ι ι K) = X := by
    rw [h, Matrix.mul_assoc, ← Units.val_mul]; simp
  rw [this]

/-- `H` normalises its own commutant. -/
lemma le_normSet_commutant (H : Subgroup (GL ι K)) : H ≤ normSet (commutant H : Set _) := by
  intro g hg X
  have hH : H.map (semiConj g (RingEquiv.refl K)).toMonoidHom = H := by
    apply map_eq_of_iff
    intro x
    rw [semiConj_refl_eq]
    change x ∈ H ↔ g * x * g⁻¹ ∈ H
    constructor
    · intro hx; exact H.mul_mem (H.mul_mem hg hx) (H.inv_mem hg)
    · intro hx
      have := H.mul_mem (H.mul_mem (H.inv_mem hg) hx) hg
      simpa [mul_assoc] using this
  have := semiRE_mem_commutant_iff g (RingEquiv.refl K) hH X
  rw [semiRE_refl] at this
  exact this

/-- `H ≤ Y2c H`. -/
lemma le_Y2c (H : Subgroup (GL ι K)) : H ≤ Y2c H := by
  unfold Y2c Y2cAlg
  split_ifs with h
  · exact mem_scalars_of_commutant_top h
  · exact le_normSet_commutant H

/-- The scalars lie in `Y2c H`. -/
lemma scalars_le_Y2c (H : Subgroup (GL ι K)) : StatedScalars ι K ≤ Y2c H := by
  unfold Y2c Y2cAlg
  split_ifs with h
  · exact le_rfl
  · exact scalars_le_normSet _

/-- If `H` is stable under `semiConj A φ`, so is `Y2c H` (naturality of the case 2c scheme). -/
lemma map_Y2c (A : GL ι K) (φ : K ≃+* K) {H : Subgroup (GL ι K)}
    (h : H.map (semiConj A φ).toMonoidHom = H) :
    (Y2c H).map (semiConj A φ).toMonoidHom = Y2c H := by
  unfold Y2c Y2cAlg
  split_ifs with ht
  · exact map_scalars_semiConj A φ
  · exact map_eq_of_iff _ fun g => semiConj_normSet_iff A φ
      (fun X => semiRE_mem_commutant_iff A φ h X) g

/-- Properness of the case 2c scheme: for `L ∈ D2c Ŝ` in a large simple `S`, `Ŝ` is not contained in `Y2c (liftS Ŝ L)`. -/
lemma not_le_Y2c (hF : FormFamilyData Ŝ G σ ε B) (hS : LargeSimple Ŝ)
    {L : Subgroup (StatedProj Ŝ)} (hL : L ∈ D2c Ŝ) : ¬ Ŝ ≤ Y2c (liftS Ŝ L) := by
  intro hle
  unfold Y2c Y2cAlg at hle
  by_cases htop : commutant (liftS Ŝ L) = ⊤
  · rw [if_pos htop, StatedScalars_eq_center] at hle
    apply hS.nonabelian
    refine ⟨⟨fun a b => ?_⟩⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
    congr 1
    apply Subtype.ext
    exact (Subgroup.mem_center_iff.1 (hle y.2) x)
  · rw [if_neg htop] at hle
    set C := commutant (liftS Ŝ L) with hC
    have hnorm' : Ŝ ≤ normSet ((Subalgebra.centralizer K (C : Set (Matrix ι ι K)) :
        Subalgebra K (Matrix ι ι K)) : Set (Matrix ι ι K)) := by
      intro g hg X
      rw [Subalgebra.coe_centralizer]
      have := mem_centralizer_iff_transport (conjRE g) (C := (C : Set (Matrix ι ι K)))
        (fun Y => hle hg Y) X
      exact this
    have h1 := card_le_aut hS.simple hF.scalarComm hle (D := C) hL.2.2
    have hnon' : ¬ IsScalarAlg (Subalgebra.centralizer K (C : Set (Matrix ι ι K))) := by
      intro hsca
      apply htop
      rw [Algebra.eq_top_iff]
      intro Y h hh
      have hh' : (h : Matrix ι ι K) ∈ Subalgebra.centralizer K (C : Set (Matrix ι ι K)) := by
        rw [Subalgebra.mem_centralizer_iff]
        intro g hg
        exact hg h hh
      obtain ⟨c, hc⟩ := hsca _ hh'
      rw [hc]; simp
    have h2 := card_le_aut hS.simple hF.scalarComm hnorm' hnon'
    rcases aut_small hL.1 hL.2.1 hL.2.2 htop with h3 | h3
    · exact absurd (lt_of_lt_of_le hS.card_gt (h1.trans h3)) (lt_irrefl _)
    · exact absurd (lt_of_lt_of_le hS.card_gt (h2.trans h3)) (lt_irrefl _)

/-- **Scheme 2c** (tensor decomposition; `Y = N(C)`, `C` the commutant). -/
theorem hasScheme_D2c (hF : FormFamilyData Ŝ G σ ε B) (hS : LargeSimple Ŝ) {b : ℕ}
    (hO : AlgOrbitBound G (comm2c Ŝ) b) : HasScheme (D2c Ŝ) b := by
  obtain ⟨R0, hR0, hR⟩ := hO
  refine hasScheme_of_linear (D := D2c Ŝ) hF.autSemilinear Y2c
    (fun L _ => le_Y2c _) (fun L _ => scalars_le_Y2c _) (fun L hL => not_le_Y2c hF hS hL)
    (fun A φ _ L _ h => map_Y2c A φ h) ?_
  have hfin : Finite (Subalgebra K (Matrix ι ι K)) :=
    Finite.of_injective (fun C : Subalgebra K (Matrix ι ι K) => (C : Set (Matrix ι ι K)))
      SetLike.coe_injective
  refine ⟨Y2cAlg '' R0, ?_, ?_⟩
  · have : Finite R0 := Set.toFinite _
    calc Nat.card (Y2cAlg '' R0) ≤ Nat.card R0 := Nat.card_image_le (Set.toFinite _)
      _ ≤ b := hR0
  · intro L hL
    have hC : commutant (liftS Ŝ L) ∈ comm2c Ŝ :=
      ⟨liftS Ŝ L, Subgroup.map_subtype_le _, hL.1, hL.2.1, hL.2.2, rfl⟩
    obtain ⟨r, hr, g, hg, hrg⟩ := hR _ hC
    set C := commutant (liftS Ŝ L) with hCdef
    have hmem : ∀ X, X ∈ r ↔ conjRE g X ∈ C := by
      intro X
      have : conjRE g X ∈ (C : Set (Matrix ι ι K)) ↔ X ∈ r := by
        rw [hrg]
        constructor
        · rintro ⟨Z, hZ, hZX⟩
          have : Z = X := (conjRE g).injective hZX
          exact this ▸ hZ
        · intro hX; exact ⟨X, hX, rfl⟩
      exact this.symm
    refine ⟨Y2cAlg r, ⟨r, hr, rfl⟩, g, RingEquiv.refl K, hF.normalizes g hg, ?_⟩
    have htop : r = ⊤ ↔ C = ⊤ := by
      rw [Algebra.eq_top_iff, Algebra.eq_top_iff]
      constructor
      · intro h X
        obtain ⟨Y, rfl⟩ := (conjRE g).surjective X
        exact (hmem Y).1 (h Y)
      · intro h X
        exact (hmem X).2 (h _)
    show (Y2cAlg r).map _ = Y2cAlg C
    unfold Y2cAlg
    by_cases hrt : r = ⊤
    · rw [if_pos hrt, if_pos (htop.1 hrt)]
      exact map_scalars_semiConj g _
    · rw [if_neg hrt, if_neg (fun h => hrt (htop.2 h))]
      refine map_eq_of_iff _ fun x => mem_normSet_iff_transport (semiRE g (RingEquiv.refl K))
        (semiConj g (RingEquiv.refl K)) (coe_semiConj_2c _ _) (coe_semiConj_inv _ _) ?_ x
      intro X
      rw [semiRE_refl]
      exact hmem X

end NikolovSegal.MS.Forms
