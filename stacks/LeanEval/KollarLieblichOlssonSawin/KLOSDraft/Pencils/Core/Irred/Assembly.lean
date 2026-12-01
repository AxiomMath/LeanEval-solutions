module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Irred.Alg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Irred.Geom

set_option maxSynthPendingDepth 3

/-!
# Assembly of `finite_reducible` (book 6.1.10)

From the affine model (`Geom.lean`) and the algebraic core (`Alg.lean`): all but finitely many
vertical `y` have a single vertical point over their place. The finiteness of the fibre
components (`finite_pComponents`, N-V2) is a hypothesis here to avoid an import cycle with
`Fibres.lean`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Irred

section Local

variable {K : Type u} [Field K] {S : Type*} [CommRing S]

/-- Membership of `a` in a prime `Q` of `S ↪ K` is read off from the localisation `S_Q ⊆ K`. -/
theorem mem_iff_inv_notMem (φ : S →+* K) (hφ : Function.Injective φ) (Q : Ideal S)
    (hQ : Q.IsPrime) (O : Set K)
    (hO : ∀ x : K, x ∈ O ↔ ∃ b c : S, c ∉ Q ∧ x * φ c = φ b) (a : S) :
    a ∈ Q ↔ φ a = 0 ∨ (φ a)⁻¹ ∉ O := by
  by_cases h0 : φ a = 0
  · have : a = 0 := hφ (by simpa using h0)
    simp [h0, this]
  · simp only [h0, false_or]
    constructor
    · intro haQ hinv
      obtain ⟨b, c, hc, hbc⟩ := (hO _).mp hinv
      apply hc
      have : c = a * b := hφ (by
        have := congrArg (fun z => φ a * z) hbc
        rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul] at this
        simpa using this)
      rw [this]; exact Q.mul_mem_right _ haQ
    · intro hn
      by_contra haQ
      exact hn ((hO _).mpr ⟨1, a, haQ, by simp [h0]⟩)

end Local

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)}

theorem finite_reducible_aux (hX : NPVar X k f) [IsProper f] (F : PencilField f)
    (hF : F.IsPencil f) (hc : F.IsRelClosed f)
    (hfin : ∀ y : CodimOne X, pVertical f F y → (pComponents f F y).Finite) :
    {y : CodimOne X | pVertical f F y ∧ ¬ (pComponents f F y).Subsingleton}.Finite := by
  letI := functionFieldAlgebra f
  haveI := hX.charZero
  obtain ⟨A, B, hAB, hA, hB, hAF, hFr, hBK, Z, hZ, Q, hQinj, hQ⟩ :=
    exists_affine_model hX F hF
  obtain ⟨T, hT, hTq⟩ := exists_finite_bad A B hAB hA hB F hAF hFr hBK hF hc
  -- the ideal `comap (Q y)` only depends on the ring `F ∩ 𝒪_y`
  have hcomap : ∀ y ∉ Z, ∀ a : A, a ∈ (Q y).comap (Subalgebra.inclusion hAB) ↔
      ((a : X.functionField) = 0 ∨ (a : X.functionField)⁻¹ ∉ pRing f F y.1) := by
    intro y hy a
    obtain ⟨hp, -, hloc⟩ := hQ y hy
    rw [Ideal.mem_comap, mem_iff_inv_notMem B.val.toRingHom Subtype.val_injective (Q y) hp
      (↑(algebraMap (X.presheaf.stalk y.1) X.functionField).range) hloc]
    have haF : (a : X.functionField)⁻¹ ∈ F := F.inv_mem (hAF a.2)
    have : (a : X.functionField)⁻¹ ∈ pRing f F y.1 ↔
        (a : X.functionField)⁻¹ ∈ (algebraMap (X.presheaf.stalk y.1) X.functionField).range := by
      simp [pRing, pencilRing, Subring.mem_inf, haF]
    have e : B.val.toRingHom (Subalgebra.inclusion hAB a) = (a : X.functionField) := rfl
    rw [e, SetLike.mem_coe, ← this]
  -- same ring ⇒ same contracted prime
  have hsame : ∀ y ∉ Z, ∀ y' ∉ Z, pRing f F y.1 = pRing f F y'.1 →
      (Q y).comap (Subalgebra.inclusion hAB) = (Q y').comap (Subalgebra.inclusion hAB) := by
    intro y hy y' hy' h
    ext a
    rw [hcomap y hy, hcomap y' hy', h]
  -- vertical ⇒ the contracted prime is nonzero
  have hne : ∀ y ∉ Z, pVertical f F y → (Q y).comap (Subalgebra.inclusion hAB) ≠ ⊥ := by
    intro y hy hv hbot
    apply hv
    refine le_antisymm inf_le_left fun x hx => ?_
    obtain ⟨a, haA, c, hcA, hc0, rfl⟩ := hFr x hx
    obtain ⟨hp, -, hloc⟩ := hQ y hy
    have hcinv : (c : X.functionField)⁻¹ ∈ pRing f F y.1 := by
      have hn : (⟨c, hcA⟩ : A) ∉ (Q y).comap (Subalgebra.inclusion hAB) := by
        rw [hbot]
        intro h
        exact hc0 (congrArg Subtype.val (Ideal.mem_bot.mp h))
      rw [hcomap y hy] at hn
      push Not at hn
      exact hn.2
    have haO : a ∈ pRing f F y.1 := by
      refine Subring.mem_inf.mpr ⟨hAF haA, ?_⟩
      exact (hloc a).mpr ⟨⟨a, hAB haA⟩, 1, fun h => hp.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simp⟩
    rw [div_eq_mul_inv]
    exact Subring.mul_mem _ haO hcinv
  set W : Set (CodimOne X) :=
    ⋃ z ∈ {z ∈ Z | pVertical f F z}, pComponents f F z with hW
  have hWfin : W.Finite :=
    (hZ.subset fun z hz => hz.1).biUnion fun z hz => hfin z hz.2
  set S3 : Set (CodimOne X) := {y | y ∉ Z ∧ Q y ∈ T} with hS3
  have hS3fin : S3.Finite :=
    Set.Finite.of_finite_image (f := Q) (hT.subset (by rintro _ ⟨y, hy, rfl⟩; exact hy.2))
      (hQinj.mono fun y hy => hy.1)
  refine (hZ.union (hWfin.union hS3fin)).subset ?_
  rintro y ⟨hv, hns⟩
  by_cases hyZ : y ∈ Z
  · exact Or.inl hyZ
  obtain ⟨y', hy'c, hy'ne⟩ : ∃ y' ∈ pComponents f F y, y' ≠ y := by
    by_contra hcon
    push Not at hcon
    exact hns fun a ha b hb => (hcon a ha).trans (hcon b hb).symm
  have hring : pRing f F y'.1 = pRing f F y.1 := hy'c.2
  by_cases hy'Z : y' ∈ Z
  · refine Or.inr (Or.inl ?_)
    simp only [hW, Set.mem_iUnion]
    exact ⟨y', ⟨hy'Z, hy'c.1⟩, hv, hring.symm⟩
  · refine Or.inr (Or.inr ⟨hyZ, ?_⟩)
    obtain ⟨hp, h1, -⟩ := hQ y hyZ
    obtain ⟨hp', h1', -⟩ := hQ y' hy'Z
    exact hTq _ _ hp hp' h1 h1'
      (fun h => hy'ne (hQinj hy'Z hyZ h.symm))
      (hsame y hyZ y' hy'Z hring.symm) (hne y hyZ hv)
