module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.Defect
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.Cat
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.QSRest.Generic
public import CFSG.LieType.Steinberg.CentralExt.POmegaOddMultiplier
public import CFSG.LieType.Steinberg.CentralExt.POmegaPlusMultiplier
public import CFSG.LieType.Steinberg.CentralExt.POmegaMinusMultiplier
public import CFSG.LieType.Universal.SpinOmega.Center

/-!
# Standard form of the automorphisms of `Spin` on `PΩ` (node `om_lf_spinaut`)
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.O

open NikolovSegal.Quasisimple.LargeField.QSRest CFSG.Open CFSG.LieType.Universal.Spin
open CFSG.LieType.Steinberg CFSG.LieType.Steinberg.CentralExt.SpinOddClosed
open CFSG.LieType.Steinberg.CentralExt.SpinPlusClosed CFSG.LieType.Steinberg.CentralExt.SpinMinusClosed

universe u

theorem center_char {G : Type*} [Group G] (β : MulAut G) {g : G} (hg : g ∈ Subgroup.center G) :
    β g ∈ Subgroup.center G := by
  rw [Subgroup.mem_center_iff] at hg ⊢
  intro y
  have := congrArg β (hg (β.symm y))
  simpa [map_mul] using this

/-! ### Lift of the standard form to `Spin`

Every automorphism `β` of `E = spinGroup Q` induces an automorphism of `PΩ = E/Z(E)`, which is
`conj g * (standard)`, the standard ones being the transports along the uniform model of
`omDesc (stdLev 1 1 δ ν H) σ` (see `o_std_odd/plus/minus`).  Since `E` is perfect and `Z(E)` central, `β` is
determined by this induced automorphism (`qsr_central_dev_eq`). -/

theorem obr_tr_mul {A B : Type} [Group A] [Group B] (e : A ≃* B) (α β : MulAut A) :
    obr_tr e (α * β) = obr_tr e α * obr_tr e β := by
  ext x; simp [obr_tr]

theorem obr_tr_conj {A B : Type} [Group A] [Group B] (e : A ≃* B) (g : A) :
    obr_tr e (MulAut.conj g) = MulAut.conj (e g) := by
  ext x; simp [obr_tr, MulAut.conj_apply]

/-- Generic form: the induced automorphism of `Q = E/ker π` is inner times transported standard. -/
theorem spin_aut_std_gen {E Q P : Type} [Group E] [Group Q] [Group P] (π : E →* Q)
    (hπ : Function.Surjective π) (hker : π.ker = Subgroup.center E) (u : Q ≃* P)
    (A : Set (MulAut P)) (hstd : ∀ α : MulAut P, ∃ g : P, ∃ α₀ ∈ A, α = MulAut.conj g * α₀)
    (β : MulAut E) :
    ∃ (g : Q), ∃ α₀ ∈ A, ∀ x : E, π (β x) = (MulAut.conj g * obr_tr u.symm α₀) (π x) := by
  obtain ⟨β', hβ'⟩ := exists_descend π hπ (fun β g hg => by
    rw [hker] at hg ⊢; exact center_char β hg) β
  obtain ⟨g, α₀, hα₀, h⟩ := hstd (obr_tr u β')
  refine ⟨u.symm g, α₀, hα₀, fun x => ?_⟩
  have : β' = obr_tr u.symm (obr_tr u β') := by ext y; simp [obr_tr]
  rw [← hβ', this, h, obr_tr_mul, obr_tr_conj]

open TauCeti in
/-- Odd: every automorphism of `Spin_{2n+1}(K)` acts on `PΩ` as `conj g` times a transported
`omDesc (stdLev 1 1 δ ν H) σ` (uniform model, `M₀ = obr_M₀odd K`). -/
theorem spin_aut_std_odd (n : ℕ) (hn : 3 ≤ n) (K : Type) [Field K] [Finite K] (h2 : (2 : K) ≠ 0)
    (β : MulAut (spinGroup (quadOdd n K))) :
    ∃ (g : StatedProj (StatedOmega (StatedQuadOdd n K)))
      (σ : K ≃+* K) (δ ν : Kˣ) (H : GL Unit K) (h : OHs (obr_M₀odd K) (stdLev (m := n) 1 1 δ ν H) σ),
      ∀ x, spinToStatedProj (quadOdd n K) (range_spinMatrix_quadOdd h2 hn) (β x) =
        (MulAut.conj g * obr_tr (obr_oddUnif n K).symm (omDesc (obr_M₀odd K) h))
          (spinToStatedProj (quadOdd n K) (range_spinMatrix_quadOdd h2 hn) x) := by
  obtain ⟨hqs, -, hqk⟩ := spinToStatedProj_quadOdd h2 hn
  obtain ⟨g, α₀, ⟨σ, δ, ν, H, h, rfl⟩, hx⟩ := spin_aut_std_gen _ hqs hqk (obr_oddUnif n K)
    {α₀ | ∃ (σ : K ≃+* K) (δ ν : Kˣ) (H : GL Unit K)
      (h : OHs (obr_M₀odd K) (stdLev (m := n) 1 1 δ ν H) σ), α₀ = omDesc (obr_M₀odd K) h}
    (fun α => by
      obtain ⟨g, σ, δ, ν, H, h, e⟩ := o_std_odd n hn h2 α
      exact ⟨g, _, ⟨σ, δ, ν, H, h, rfl⟩, e⟩) β
  exact ⟨g, σ, δ, ν, H, h, hx⟩

/-- Plus (`n = m + 1`, `m ≥ 4`). -/
theorem spin_aut_std_plus (m : ℕ) (hm : 4 ≤ m) (K : Type) [Field K] [Finite K]
    (β : MulAut (spinGroup (quadPlus (m + 1) K))) :
    ∃ (g : StatedProj (StatedOmega (StatedQuadPlus (m + 1) K)))
      (σ : K ≃+* K) (δ ν : Kˣ) (H : GL (Fin 2) K)
      (h : OHs (obr_M₀plus K) (stdLev (m := m) 1 1 δ ν H) σ),
      ∀ x, spinToStatedProj (quadPlus (m + 1) K) (range_spinMatrix_quadPlus (by omega)) (β x) =
        (MulAut.conj g * obr_tr (obr_plusUnif m K).symm (omDesc (obr_M₀plus K) h))
          (spinToStatedProj (quadPlus (m + 1) K) (range_spinMatrix_quadPlus (by omega)) x) := by
  obtain ⟨hqs, -, hqk⟩ := spinToStatedProj_quadPlus (K := K) (n := m + 1) (by omega)
  obtain ⟨g, α₀, ⟨σ, δ, ν, H, h, rfl⟩, hx⟩ := spin_aut_std_gen _ hqs hqk (obr_plusUnif m K)
    {α₀ | ∃ (σ : K ≃+* K) (δ ν : Kˣ) (H : GL (Fin 2) K)
      (h : OHs (obr_M₀plus K) (stdLev (m := m) 1 1 δ ν H) σ), α₀ = omDesc (obr_M₀plus K) h}
    (fun α => by
      obtain ⟨g, σ, δ, ν, H, h, e⟩ := o_std_plus m hm α
      exact ⟨g, _, ⟨σ, δ, ν, H, h, rfl⟩, e⟩) β
  exact ⟨g, σ, δ, ν, H, h, hx⟩

/-- Minus (`n ≥ 4`; uniform model has `m = n - 1`). -/
theorem spin_aut_std_minus (n : ℕ) (hn : 4 ≤ n) (K : Type) [Field K] [Finite K] (b c : K)
    (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0) (β : MulAut (spinGroup (quadMinus n K b c))) :
    ∃ (g : StatedProj (StatedOmega (StatedQuadMinus n K b c)))
      (σ : K ≃+* K) (δ ν : Kˣ) (H : GL (Fin 2) K)
      (h : OHs (obr_M₀minus b c) (stdLev (m := n - 1) 1 1 δ ν H) σ),
      ∀ x, spinToStatedProj (quadMinus n K b c) (range_spinMatrix_quadMinus hn hirr) (β x) =
        (MulAut.conj g * obr_tr (obr_minusUnif n K b c).symm (omDesc (obr_M₀minus b c) h))
          (spinToStatedProj (quadMinus n K b c) (range_spinMatrix_quadMinus hn hirr) x) := by
  obtain ⟨hqs, -, hqk⟩ := spinToStatedProj_quadMinus (n := n) (K := K) hn hirr
  obtain ⟨g, α₀, ⟨σ, δ, ν, H, h, rfl⟩, hx⟩ := spin_aut_std_gen _ hqs hqk (obr_minusUnif n K b c)
    {α₀ | ∃ (σ : K ≃+* K) (δ ν : Kˣ) (H : GL (Fin 2) K)
      (h : OHs (obr_M₀minus b c) (stdLev (m := n - 1) 1 1 δ ν H) σ),
      α₀ = omDesc (obr_M₀minus b c) h}
    (fun α => by
      obtain ⟨g, σ, δ, ν, H, h, e⟩ := o_std_minus n (by omega) hn b c hirr α
      exact ⟨g, _, ⟨σ, δ, ν, H, h, rfl⟩, e⟩) β
  exact ⟨g, σ, δ, ν, H, h, hx⟩

end NikolovSegal.Quasisimple.LargeField.O
