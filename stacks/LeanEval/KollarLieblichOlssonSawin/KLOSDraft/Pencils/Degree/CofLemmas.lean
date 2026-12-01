module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.External
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Unique
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaves
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Fibres
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.LeafProofs.IntercompsHeight
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.TDeg.Facts
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.NonCartier

set_option maxSynthPendingDepth 3

/-!
# Producing `IsQCartierPencilCof` (cluster P-deg)

* `isQCartier_of_isAmpleDiv`: an ample divisor is `ℚ`-Cartier (quasi-compact `X`).
* `exists_good_vertical`: a `ℚ`-Cartier-cofinite pencil has a vertical prime divisor with
  `ℚ`-Cartier fibre divisor.
* `isQCartierPencilCof_of_members`: an algebraic t-pencil all but finitely many of whose members are
  `{y}` with `[y]` `ℚ`-Cartier is `ℚ`-Cartier-cofinite.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

theorem isCartierAt_nsmul_of_isAmpleDiv {D : Div X} (h : IsAmpleDiv D) (x : X) :
    ∃ n : ℕ, 0 < n ∧ IsCartierAt (n • D) x := by
  obtain ⟨n, hn, g, hg0, hge, U, -, hxU, hU⟩ := h x
  refine ⟨n, hn, g⁻¹, inv_ne_zero hg0, fun y hy => ?_⟩
  have hE : (divisorOf g + n • D) y = 0 := by
    by_contra hne
    have : x ∈ Div.supp (divisorOf g + n • D) :=
      Set.mem_iUnion₂.2 ⟨y, hne, hy⟩
    have hxU' : x ∈ (U : Set X) := hxU
    rw [hU] at hxU'
    exact hxU' this
  have h1 : X.ord g y.1 + n • D y = 0 := by simpa [divisorOf] using hE
  rw [ord_inv hg0]
  simp only [Pi.smul_apply]
  omega

theorem isQCartier_of_isAmpleDiv [CompactSpace X] {D : Div X} (hD : D.IsFin) (h : IsAmpleDiv D) :
    IsQCartier D :=
  isQCartier_of_forall hD fun x => isCartierAt_nsmul_of_isAmpleDiv h x

theorem isFin_primeDiv (y : CodimOne X) : (primeDiv y).IsFin :=
  (Set.finite_singleton y).subset fun y' hy' => by
    by_contra h
    exact hy' (by simp [primeDiv, Pi.single_apply, Ne.symm (by simpa using h)])

theorem isQCartier_primeDiv_of_isAmpleDiv [CompactSpace X] {y : CodimOne X}
    (h : IsAmpleDiv (primeDiv y)) : IsQCartier (primeDiv y) :=
  isQCartier_of_isAmpleDiv (isFin_primeDiv y) h

section Cof

variable {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

theorem exists_good_vertical (F : PencilField f) {𝒟 : Set (Set (CodimOne X))}
    (h𝒟 : 𝒟 = pTPencil f F) (hinf : 𝒟.Infinite)
    (hbad : {y | pVertical f F y ∧ ¬ IsQCartier (P648.TDeg.fDiv f F y)}.Finite) :
    ∃ y, pVertical f F y ∧ IsQCartier (P648.TDeg.fDiv f F y) := by
  letI := functionFieldAlgebra f
  by_contra hall
  push Not at hall
  apply hinf
  have hV : {y | pVertical f F y}.Finite := hbad.subset fun y hy => ⟨hy, hall y hy⟩
  refine (hV.image fun y => {y' | IsVertical F y' ∧ pencilRing F y'.1 = pencilRing F y.1 ∧
      connectedComponentIn (pencilFibre F y \ pencilBase F) y'.1 =
        connectedComponentIn (pencilFibre F y \ pencilBase F) y.1}).subset ?_
  rw [h𝒟]
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨y, hy, rfl⟩

theorem fibreDiv_eq_smul_primeDiv (F : PencilField f) {y : CodimOne X}
    (hy : pVertical f F y) (hsub : (pComponents f F y).Subsingleton) :
    P648.TDeg.fDiv f F y = (@fibreMult X _ _ k _ (functionFieldAlgebra f) F y) • primeDiv y := by
  letI := functionFieldAlgebra f
  funext y'
  by_cases h : y' = y
  · subst h; simp [fibreDiv, hy, primeDiv]
  · have : ¬ (IsVertical F y' ∧ pencilRing F y'.1 = pencilRing F y.1) := by
      rintro ⟨h1, h2⟩
      exact h (hsub ⟨h1, h2⟩ ⟨hy, rfl⟩)
    simp [fibreDiv, this, primeDiv, Pi.single_apply, h]

theorem isQCartierPencilCof_of_members (hX : NPVar X k f) [IsProper f]
    (𝒟 : Set (Set (CodimOne X))) (h𝒟 : IsAlgTPencil f 𝒟) (Ex : Set (Set (CodimOne X)))
    (hEx : Ex.Finite)
    (h : ∀ D ∈ 𝒟, D ∉ Ex → ∃ y, D = {y} ∧ IsQCartier (primeDiv y)) :
    IsQCartierPencilCof f 𝒟 := by
  letI := functionFieldAlgebra f
  haveI := isNormal_of_isNormalScheme hX.normal
  obtain ⟨F, hF, rfl⟩ := (isAlgTPencil_iff 𝒟).1 h𝒟
  obtain ⟨F', -, hF'p, hF'rc, -, hT⟩ := exists_isRelClosed hX F hF
  refine ⟨F', hF'p, hF'rc, hT.symm, ?_⟩
  have hA := finite_reducible hX F' hF'p hF'rc
  have hC : {y : CodimOne X | ({y} : Set (CodimOne X)) ∈ Ex}.Finite :=
    hEx.preimage fun a _ b _ hab => Set.singleton_injective hab
  refine (hA.union hC).subset ?_
  rintro y ⟨hyv, hyb⟩
  by_cases hsub : (pComponents f F' y).Subsingleton
  · right
    set Dy : Set (CodimOne X) := {y' | IsVertical F' y' ∧ pencilRing F' y'.1 = pencilRing F' y.1 ∧
      connectedComponentIn (pencilFibre F' y \ pencilBase F') y'.1 =
        connectedComponentIn (pencilFibre F' y \ pencilBase F') y.1} with hDy
    have hmem : Dy ∈ pTPencil f F' := ⟨y, hyv, rfl⟩
    have hDy1 : Dy = {y} := by
      ext y'
      constructor
      · intro hy'
        exact hsub ⟨hy'.1, hy'.2.1⟩ ⟨hyv, rfl⟩
      · intro hy'
        rw [Set.mem_singleton_iff] at hy'
        subst hy'; exact ⟨hyv, rfl, rfl⟩
    show ({y} : Set (CodimOne X)) ∈ Ex
    by_contra hnot
    rw [← hDy1] at hnot
    obtain ⟨z, hz, hzQ⟩ := h Dy (hT ▸ hmem) hnot
    have hzy : z = y := by
      have : y ∈ Dy := by rw [hDy1]; rfl
      rw [hz] at this; exact (Set.mem_singleton_iff.1 this).symm
    have hzQ' : IsQCartier (primeDiv y) := hzy ▸ hzQ
    have := fibreDiv_eq_smul_primeDiv F' hyv hsub
    change ¬ IsQCartier (P648.TDeg.fDiv f F' y) at hyb
    rw [this] at hyb
    refine hyb ?_
    exact HP647.isQCartier_nsmul hzQ' (Pdeg.fibreMult_pos F' hyv)
  · exact Or.inl ⟨hyv, hsub⟩

theorem HP.cof {H : Div X} {𝒟 : Set (Set (CodimOne X))} (h : 𝒟 ∈ HP f H) :
    IsQCartierPencilCof f 𝒟 := by
  obtain ⟨F, h1, h2, h3, h4⟩ := h
  exact IsQCartierPencil.cof ⟨F, h1, h2, h3, fun y hy => (h4 y hy).1⟩

end Cof

end KLOS

end
