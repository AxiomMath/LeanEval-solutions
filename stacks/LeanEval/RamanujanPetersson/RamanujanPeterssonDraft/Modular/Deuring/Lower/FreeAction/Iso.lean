module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Lower.FreeAction.Defs
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Lower.FreeAction.IsoRing
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Lower.FreeAction.IsoFactor
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Lower.FreeAction.Torsion
public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Isogenous
public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange

set_option maxSynthPendingDepth 3

/-!
# L-P5 – L-P7: traces, isomorphisms of short curves, and `E_𝔞 ≅ E_𝔟 ⇒ [𝔞] = [𝔟]`
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open TauCeti Waterhouse

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)]
  {p : ℕ} [Fact p.Prime] [ExpChar F p]

/-- **Node L-P5.** Isogenous curves have the same trace (`Isogeny.frobeniusTrace_eq` + B1). -/
theorem traceFrob_eq_of_isogeny (x y : F × F) [(shortW x.1 x.2).IsElliptic]
    [(shortW y.1 y.2).IsElliptic]
    (φ : Isogeny (shortW x.1 x.2).toAffine (shortW y.1 y.2).toAffine) :
    traceFrob (shortW y.1 y.2) = traceFrob (shortW x.1 x.2) := by
  rw [traceFrob_eq_frobeniusTrace, traceFrob_eq_frobeniusTrace]
  exact (φ.frobeniusTrace_eq).symm

/-- **Node L-P7a.** A scaling `scaleAB u z = y` is an isomorphism (degree-one isogeny). -/
theorem exists_degree_one_of_scaleAB (z y : F × F) [(shortW z.1 z.2).IsElliptic]
    [(shortW y.1 y.2).IsElliptic] (u : Fˣ) (h : scaleAB u z = y) :
    ∃ θ : Isogeny (shortW z.1 z.2).toAffine (shortW y.1 y.2).toAffine, θ.degree = 1 := by
  have e : (⟨u⁻¹, 0, 0, 0⟩ : WeierstrassCurve.VariableChange F) • shortW z.1 z.2 =
      shortW y.1 y.2 := by
    subst h
    ext <;> simp [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
      WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
      WeierstrassCurve.variableChange_a₆, shortW, scaleAB]
  exact ⟨Isogeny.variableChangeIsogeny (C := ⟨u⁻¹, 0, 0, 0⟩) e,
    Isogeny.degree_variableChangeIsogeny _ e⟩

/-- **Node L-P7b.** An isomorphism of short curves (char `≠ 2, 3`) is a scaling. -/
theorem exists_scaleAB_of_degree_one (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (z y : F × F)
    [(shortW z.1 z.2).IsElliptic] [(shortW y.1 y.2).IsElliptic]
    (θ : Isogeny (shortW z.1 z.2).toAffine (shortW y.1 y.2).toAffine) (hθ : θ.degree = 1) :
    ∃ u : Fˣ, scaleAB u z = y := by
  obtain ⟨C, hC, -⟩ := Isogeny.exists_variableChangeIsogeny_eq_of_degree_eq_one θ hθ
  have h1 := congrArg WeierstrassCurve.a₁ hC
  have h2' := congrArg WeierstrassCurve.a₂ hC
  have h3' := congrArg WeierstrassCurve.a₃ hC
  have h4 := congrArg WeierstrassCurve.a₄ hC
  have h6 := congrArg WeierstrassCurve.a₆ hC
  simp only [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
    WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
    WeierstrassCurve.variableChange_a₆, shortW] at h1 h2' h3' h4 h6
  have hu : ∀ n : ℕ, ((C.u⁻¹ : Fˣ) : F) ^ n ≠ 0 := fun n => pow_ne_zero _ (Units.ne_zero _)
  have hs : C.s = 0 := by
    have : ((C.u⁻¹ : Fˣ) : F) * (0 + 2 * C.s) = 0 := h1
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (Units.ne_zero _)
    · simpa [h2] using h
  have hr : C.r = 0 := by
    have : ((C.u⁻¹ : Fˣ) : F) ^ 2 * (0 - C.s * 0 + 3 * C.r - C.s ^ 2) = 0 := h2'
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (hu 2)
    · simpa [hs, h3] using h
  have ht : C.t = 0 := by
    have : ((C.u⁻¹ : Fˣ) : F) ^ 3 * (0 + C.r * 0 + 2 * C.t) = 0 := h3'
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (hu 3)
    · simpa [h2] using h
  refine ⟨C.u⁻¹, ?_⟩
  simp only [hr, hs, ht] at h4 h6
  simp only [scaleAB, Prod.mk.injEq, inv_inv]
  refine Prod.ext ?_ ?_
  · simpa using h4
  · simpa using h6

/-- **Node L-P7c.** Scaling preserves the index `[End : ℤ[π]]`. -/
theorem endIndex_eq_of_scaleAB (z y : F × F) (u : Fˣ) (h : scaleAB u z = y)
    (hz : 4 * z.1 ^ 3 + 27 * z.2 ^ 2 ≠ 0) : endIndex z = endIndex y := by
  classical
  subst h
  set y := scaleAB u z with hy
  have e : (⟨u⁻¹, 0, 0, 0⟩ : WeierstrassCurve.VariableChange F) • shortW z.1 z.2 =
      shortW y.1 y.2 := by
    ext <;> simp [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
      WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
      WeierstrassCurve.variableChange_a₆, shortW, hy, scaleAB]
  unfold endIndex
  by_cases hEz : (shortW z.1 z.2).IsElliptic
  · have hEy : (shortW y.1 y.2).IsElliptic := by
      haveI := hEz
      rw [← e]; infer_instance
    rw [dif_pos hEz, dif_pos hEy]
    haveI := hEz
    haveI := hEy
    have hθ := Isogeny.degree_variableChangeIsogeny (C := (⟨u⁻¹, 0, 0, 0⟩ :
      WeierstrassCurve.VariableChange F)) e
    obtain ⟨c, h1, h2⟩ := exists_inverse_hom
      (Isogeny.variableChangeIsogeny (C := (⟨u⁻¹, 0, 0, 0⟩ : WeierstrassCurve.VariableChange F)) e) hθ
    exact index_adjoin_frobenius_eq _ c h1 h2
  · have hEy : ¬ (shortW y.1 y.2).IsElliptic := by
      intro hEy
      apply hEz
      have : ((⟨u⁻¹, 0, 0, 0⟩ : WeierstrassCurve.VariableChange F)⁻¹ • shortW y.1 y.2).IsElliptic :=
        inferInstance
      rwa [← e, inv_smul_smul] at this
    rw [dif_neg hEz, dif_neg hEy]

/-- `α ∈ 𝔞` iff `α = g ∘ φ` for some morphism `g` (`φ` with geometric kernel `E[𝔞]` and degree
`#(O/𝔞)`). -/
theorem mem_iff_exists_comp (hp5 : 5 ≤ p) (x : F × F) [(shortW x.1 x.2).IsElliptic]
    (hW : (shortW x.1 x.2).IsOrdinary p) (𝔞 : Ideal (OrdinaryEnd hW))
    (h𝔞 : IsUnit (𝔞 : FractionalIdeal (nonZeroDivisors (OrdinaryEnd hW))
        (FractionRing (OrdinaryEnd hW))))
    (hc𝔞 : (Nat.card (OrdinaryEnd hW ⧸ 𝔞)).Coprime p)
    {V : WeierstrassCurve F} [V.IsElliptic]
    (φ : Isogeny (shortW x.1 x.2).toAffine V.toAffine)
    (hk : geomKer φ = torsionIdeal x hW 𝔞) (hd : φ.degree = Nat.card (OrdinaryEnd hW ⧸ 𝔞))
    (α : OrdinaryEnd hW) :
    α ∈ 𝔞 ↔ ∃ g : Isogeny.Hom V.toAffine (shortW x.1 x.2).toAffine,
      OrdinaryEnd.ringEquiv hW α = g.comp (Isogeny.Hom.ofIsogeny φ) := by
  classical
  haveI : CharP F p := charP_of_expChar
  have hN0 : Nat.card (OrdinaryEnd hW ⧸ 𝔞) ≠ 0 := by
    intro h0
    rw [h0] at hc𝔞
    exact (Fact.out : p.Prime).one_lt.ne' (Nat.coprime_zero_left p |>.1 hc𝔞)
  haveI : Finite (OrdinaryEnd hW ⧸ 𝔞) := Nat.finite_of_card_ne_zero hN0
  set N := Nat.card (OrdinaryEnd hW ⧸ 𝔞) with hNdef
  have hN𝔞 : (N : OrdinaryEnd hW) ∈ 𝔞 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact natCard_cast_quot_eq_zero 𝔞
  have hNF : (N : F) ≠ 0 := by
    intro h0
    rw [CharP.cast_eq_zero_iff F p] at h0
    exact (Fact.out : p.Prime).one_lt.ne' (hc𝔞.symm.eq_one_of_dvd h0)
  have hφp : Nat.Coprime φ.degree p := by rw [hd]; exact hc𝔞
  have hnat : ∀ (n : ℕ) (R : GeomPt (shortW x.1 x.2)), actO x hW (n : OrdinaryEnd hW) R = n • R :=
    fun n R => by
      simp only [actO, map_natCast]; rfl
  constructor
  · intro hα
    refine factor_end (p := p) φ hφp N hNF (fun P hP => ?_) _ (fun P hP => ?_)
    · rw [hk] at hP
      rw [← hnat]
      exact hP _ hN𝔞
    · rw [hk] at hP
      exact hP α hα
  · rintro ⟨g, hg⟩
    have h2 := annOf_torsionIdeal hp5 x hW 𝔞 h𝔞 hc𝔞
    rw [← h2]
    intro P hP
    rw [← hk] at hP
    have hP0 : act (Isogeny.Hom.ofIsogeny φ) P = 0 := hP
    show actO x hW α P = 0
    have : actO x hW α P = act (OrdinaryEnd.ringEquiv hW α) P := rfl
    rw [this, hg, act_comp, hP0]
    exact (act g).map_zero

/-- **Node L-P6 (`E_𝔞 ≅ E_𝔟 ⇒ [𝔞] = [𝔟]`).** If `φ_i : E_x → E_{y_i}` have geometric kernels
`E[𝔞_i]` (`𝔞_i` invertible, prime to `p`) and `E_{y₁} ≅ E_{y₂}` over `F`, the two ideals are in the
same class: `θ φ₁` and `φ₂` both lie in the rank-one `O`-module `Hom(E_x, E_{y₂})`, so
`θφ₁ = φ₂ λ` with `λ ∈ K^×`, and `𝔞₁ = Ann E[𝔞₁] = Ann ker(θφ₁) = λ·Ann ker φ₂ = λ 𝔞₂`
(L-P2b and `Ann ker φ = Hom(E',E)∘φ`; Waterhouse Thm 3.11). -/
theorem invClass_eq_of_iso (hp5 : 5 ≤ p) (h2 : (2 : F) ≠ 0) (x y₁ y₂ : F × F)
    [(shortW x.1 x.2).IsElliptic] [(shortW y₁.1 y₁.2).IsElliptic] [(shortW y₂.1 y₂.2).IsElliptic]
    (hW : (shortW x.1 x.2).IsOrdinary p) (𝔞 𝔟 : Ideal (OrdinaryEnd hW))
    (h𝔞 : IsUnit (𝔞 : FractionalIdeal (nonZeroDivisors (OrdinaryEnd hW))
        (FractionRing (OrdinaryEnd hW))))
    (h𝔟 : IsUnit (𝔟 : FractionalIdeal (nonZeroDivisors (OrdinaryEnd hW))
        (FractionRing (OrdinaryEnd hW))))
    (hc𝔞 : (Nat.card (OrdinaryEnd hW ⧸ 𝔞)).Coprime p)
    (hc𝔟 : (Nat.card (OrdinaryEnd hW ⧸ 𝔟)).Coprime p)
    (φ₁ : Isogeny (shortW x.1 x.2).toAffine (shortW y₁.1 y₁.2).toAffine)
    (φ₂ : Isogeny (shortW x.1 x.2).toAffine (shortW y₂.1 y₂.2).toAffine)
    (hk₁ : geomKer φ₁ = torsionIdeal x hW 𝔞) (hk₂ : geomKer φ₂ = torsionIdeal x hW 𝔟)
    (hd₁ : φ₁.degree = Nat.card (OrdinaryEnd hW ⧸ 𝔞))
    (hd₂ : φ₂.degree = Nat.card (OrdinaryEnd hW ⧸ 𝔟))
    (θ : Isogeny (shortW y₁.1 y₁.2).toAffine (shortW y₂.1 y₂.2).toAffine) (hθ : θ.degree = 1) :
    invClass 𝔞 h𝔞 = invClass 𝔟 h𝔟 := by
  classical
  set O := OrdinaryEnd hW
  set e := OrdinaryEnd.ringEquiv hW with he
  set N₂ := Nat.card (O ⧸ 𝔟) with hN₂
  have hA := mem_iff_exists_comp hp5 x hW 𝔞 h𝔞 hc𝔞 φ₁ hk₁ hd₁
  have hB := mem_iff_exists_comp hp5 x hW 𝔟 h𝔟 hc𝔟 φ₂ hk₂ hd₂
  obtain ⟨c, hct, htc⟩ := exists_inverse_hom θ hθ
  set t := Isogeny.Hom.ofIsogeny θ with ht
  set f₁ := Isogeny.Hom.ofIsogeny φ₁
  set f₂ := Isogeny.Hom.ofIsogeny φ₂
  set ψ' : Isogeny.Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine :=
    f₂.dual.comp (t.comp f₁) with hψ'
  -- the key identity
  have key : ∀ g' : Isogeny.Hom (shortW y₂.1 y₂.2).toAffine (shortW x.1 x.2).toAffine,
      (g'.comp f₂).comp ψ' = (N₂ : ℕ) • ((g'.comp t).comp f₁) := by
    intro g'
    rw [hψ', Isogeny.Hom.comp_assoc g' f₂, ← Isogeny.Hom.comp_assoc f₂ f₂.dual,
      Isogeny.Hom.comp_dual_self, Isogeny.Hom.degree_ofIsogeny, hd₂, ← natCast_zsmul,
      Isogeny.Hom.zsmul_comp, Isogeny.Hom.id_comp, Isogeny.Hom.comp_zsmul, natCast_zsmul,
      Isogeny.Hom.comp_assoc]
  have hE : ∀ (n : ℕ) (a : O), e ((n : O) * a) = n • e a := fun n a => by
    rw [map_mul, map_natCast, nsmul_eq_mul]
  set ψO : O := e.symm ψ' with hψO
  have heψ : e ψO = ψ' := e.apply_symm_apply _
  have hmain : Ideal.span {ψO} * 𝔟 = Ideal.span {(N₂ : O)} * 𝔞 := by
    apply le_antisymm
    · intro y hy
      obtain ⟨b, hb, rfl⟩ := Ideal.mem_span_singleton_mul.1 hy
      obtain ⟨g', hg'⟩ := (hB b).1 hb
      have ha : e.symm ((g'.comp t).comp f₁) ∈ 𝔞 :=
        (hA _).2 ⟨g'.comp t, by rw [e.apply_symm_apply]⟩
      refine Ideal.mem_span_singleton_mul.2 ⟨_, ha, e.injective ?_⟩
      rw [hE, e.apply_symm_apply, mul_comm, map_mul, heψ, hg', ← key g']
      rfl
    · intro y hy
      obtain ⟨a, ha, rfl⟩ := Ideal.mem_span_singleton_mul.1 hy
      obtain ⟨g, hg⟩ := (hA a).1 ha
      have hb : e.symm ((g.comp c).comp f₂) ∈ 𝔟 :=
        (hB _).2 ⟨g.comp c, by rw [e.apply_symm_apply]⟩
      refine Ideal.mem_span_singleton_mul.2 ⟨_, hb, e.injective ?_⟩
      rw [hE, hg, mul_comm, map_mul, heψ, e.apply_symm_apply]
      have := key (g.comp c)
      rw [Isogeny.Hom.comp_assoc g c t, hct, Isogeny.Hom.comp_id] at this
      exact this
  have hψ0 : ψO ≠ 0 := by
    intro h0
    have : ψ' = 0 := by rw [← heψ, h0, map_zero]
    rw [hψ'] at this
    rcases Isogeny.Hom.comp_eq_zero_iff.1 this with h | h
    · exact Isogeny.Hom.ofIsogeny_ne_zero _ ((Isogeny.Hom.dual_eq_zero_iff).1 h)
    · rcases Isogeny.Hom.comp_eq_zero_iff.1 h with h' | h'
      · exact Isogeny.Hom.ofIsogeny_ne_zero _ h'
      · exact Isogeny.Hom.ofIsogeny_ne_zero _ h'
  have hN0 : (N₂ : O) ≠ 0 := by
    have : N₂ ≠ 0 := by
      intro h0
      rw [h0] at hc𝔟
      exact (Fact.out : p.Prime).one_lt.ne' (Nat.coprime_zero_left p |>.1 hc𝔟)
    exact_mod_cast this
  unfold invClass
  rw [ClassGroup.mk_eq_mk_of_coe_ideal (I' := 𝔞) (J' := 𝔟) h𝔞.unit_spec h𝔟.unit_spec]
  exact ⟨N₂, ψO, hN0, hψ0, hmain.symm⟩

