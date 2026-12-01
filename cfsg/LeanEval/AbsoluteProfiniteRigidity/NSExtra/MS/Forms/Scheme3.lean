module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Schemes

/-!
# Forms families: the case 3 scheme (absolutely irreducible `Ĺ`)

`BLUEPRINT-MSForms.md` §2.  Case 3: the commutant of `Ĺ` is scalar; `Y Ĺ = N(Ĺ)`.  Properness: if `Ŝ ≤ N(Ĺ)` then `L ⊴ S` with `S` simple, so `L ∈ {1, ⊤}`.

**References.** Aschbacher, *On the maximal subgroups of the finite classical groups*, Invent. Math. 76 (1984); Kleidman–Liebeck, *The subgroup structure of the finite classical groups*, Ch. 4; the scheme count is the Mann–Shalev step of Nikolov–Segal, *On finitely generated profinite groups, I*, Ann. Math. 165 (2007) (arXiv 1102.3037), §§ on the class bound.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix CFSG.Open NikolovSegal.KeyThm.T1.ClassNum

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]
variable [Fintype K] {Ŝ G : Subgroup (GL ι K)} {σ : K →+* K} {ε : K}
  {B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K}

/-- The normaliser of a subgroup of `GL ι K`. -/
def nrmS (H : Subgroup (GL ι K)) : Subgroup (GL ι K) := Subgroup.normalizer (H : Set (GL ι K))

private lemma semiConj_refl (g : GL ι K) :
    (semiConj g (RingEquiv.refl K) : GL ι K ≃* GL ι K) = MulAut.conj g := by
  ext1 x
  simp only [semiConj, MulEquiv.trans_apply]
  have : fieldAutGL (ι := ι) (RingEquiv.refl K) x = x := by
    ext; simp [fieldAutGL]
  rw [this]

private lemma not_le_normalizer_liftS (hS : LargeSimple Ŝ) {L : Subgroup (StatedProj Ŝ)}
    (hL : L ∈ D3 Ŝ) : ¬ Ŝ ≤ nrmS (liftS Ŝ L) := by
  intro hle
  have hN : L.Normal := by
    refine ⟨fun l hl s => ?_⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective s
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective l
    have hy : (y : GL ι K) ∈ liftS Ŝ L := ⟨y, hl, rfl⟩
    have h1 := ((Subgroup.mem_normalizer_iff.1 (hle x.2)) y).1 hy
    obtain ⟨z, hz, hz'⟩ := h1
    have : z = x * y * x⁻¹ := Subtype.ext (by simpa using hz')
    subst this
    simpa using hz
  haveI := hN
  rcases hS.simple.eq_bot_or_eq_top_of_normal L with h | h
  · exact hL.1.1 h
  · exact hL.2.1 h

/-- **Scheme 3** (absolutely irreducible; `Y = N(Ĺ)`). -/
theorem hasScheme_D3 (hF : FormFamilyData Ŝ G σ ε B) (hS : LargeSimple Ŝ) {b : ℕ}
    (hO : SubgroupOrbitBound G (abs3 Ŝ) b) : HasScheme (D3 Ŝ) b := by
  obtain ⟨R0, hR0, hR⟩ := hO
  refine hasScheme_of_linear (D := D3 Ŝ) hF.autSemilinear nrmS
    (fun L _ => Subgroup.le_normalizer) ?_ (fun L hL => not_le_normalizer_liftS hS hL) ?_ ?_
  · intro L _ x hx
    have hx' : x ∈ Subgroup.center (GL ι K) := by
      rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]; exact hx
    refine Subgroup.mem_normalizer_iff.2 fun h => ?_
    have := Subgroup.mem_center_iff.1 hx' h
    rw [← this, mul_assoc, mul_inv_cancel, mul_one]
  · intro A φ _ L _ h
    unfold nrmS
    rw [Subgroup.map_normalizer_eq_of_bijective _ (semiConj A φ).bijective, h]
  · refine ⟨nrmS '' R0, ?_, ?_⟩
    · have : Finite R0 := Set.toFinite _
      calc Nat.card (nrmS '' R0) ≤ Nat.card R0 :=
            Nat.card_image_le (Set.toFinite _)
        _ ≤ b := hR0
    · intro L hL
      obtain ⟨r, hr, g, hg, hrg⟩ := hR _ ⟨L, hL, rfl⟩
      refine ⟨nrmS r, ⟨r, hr, rfl⟩, g, RingEquiv.refl K, hF.normalizes g hg, ?_⟩
      rw [semiConj_refl, ← hrg]
      exact Subgroup.map_normalizer_eq_of_bijective (f := (MulAut.conj g).toMonoidHom) _ (MulAut.conj g).bijective

end NikolovSegal.MS.Forms
