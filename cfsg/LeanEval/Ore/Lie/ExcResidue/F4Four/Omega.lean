module

public import LeanEval.Ore.Lie.ExcResidue.WeylFlip
public import LeanEval.Ore.Lie.ExcResidue.F4Three.LeviHom
public import CFSG.LieType.Chevalley.ToralCentralizerBruhat
public import CFSG.LieType.Chevalley.GraphFixedD4TorusWords

/-!
# The inverter `ω` for the `A₂ × A₁` Levi of `F₄` in characteristic 2 (piece (d), Weyl half)

`ω = ṅ_{w₀} ṅ_{w₀^J}⁻¹`: it conjugates `pinnedX` on the `A₂` path by the graph flip, fixes the `A₁`
root groups and acts on the torus `torusElt α₃ w` by the coroot `(-2,-2,-1,-1)`.
In characteristic 2 `n_i⁻¹ = n_i`, so `ω = ṅ_ℓ` for the single word `ℓ = w₀ ++ reverse w₀^J`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue.F4Four

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall
  CFSG.LeanEval.Ore.ExcResidue CFSG.LeanEval.Ore.ExcResidue.F4Three
  CFSG.LeanEval.Ore.ExcResidue.Q2Bit CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

variable {K : Type} [Field K]

/-- A word for `w₀ = -1` in `W(F₄)` (the image convention of `wordImage`). -/
@[expose] def w0F4 : List (Fin Tag.F4.rank) :=
  [3, 2, 1, 2, 0, 1, 2, 3, 2, 1, 2, 0, 1, 2, 3, 2, 1, 2, 0, 1, 2, 0, 1, 0].map fun n => (n : Fin 4)

/-- A word for `w₀^J`, the longest element of `⟨s₀, s₁, s₃⟩`. -/
@[expose] def w0JF4 : List (Fin Tag.F4.rank) := [0, 1, 0, 3].map fun n => (n : Fin 4)

/-- The word of `ω`. -/
@[expose] def omegaWord : List (Fin Tag.F4.rank) := w0F4 ++ w0JF4.reverse

theorem weylElt_inv_char2 [CharP K 2] {τ : Tag} (i : Fin τ.rank) :
    (weylElt τ K i 1)⁻¹ = weylElt τ K i 1 := by
  have h1 : (-1 : K) = 1 := by
    have : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
    linear_combination -this
  refine Units.ext ?_
  show (weylElt τ K i 1).inv = (weylElt τ K i 1).val
  simp [weylElt, h1]

theorem nWord_inv_char2 [CharP K 2] {τ : Tag} (l : List (Fin τ.rank)) :
    (nWord τ K l)⁻¹ = nWord τ K l.reverse := by
  induction l with
  | nil => simp [nWord]
  | cons i l ih =>
    simp only [nWord, List.map_cons, List.prod_cons, mul_inv_rev, List.reverse_cons,
      List.map_append, List.prod_append, List.map_nil, List.prod_nil, mul_one] at ih ⊢
    rw [ih, weylElt_inv_char2]

theorem img_A2 : ∀ i k : Fin 3, i ≠ k →
    wordImage Tag.F4 omegaWord (pathRoot nodeF4A2 i k) = pathRoot nodeF4A2 (Fin.rev k) (Fin.rev i) := by
  decide +kernel

theorem img_A1 : ∀ i k : Fin 2, i ≠ k →
    wordImage Tag.F4 omegaWord (pathRoot nodeF4A1 i k) = pathRoot nodeF4A1 i k := by
  decide +kernel

theorem omega_conj_pinnedX [CharP K 2] {α : Fin Tag.F4.rank → ℤ} (hα : IsRoot Tag.F4 α) (c : K) :
    nWord Tag.F4 K omegaWord * pinnedX Tag.F4 K α c * (nWord Tag.F4 K omegaWord)⁻¹ =
      pinnedX Tag.F4 K (wordImage Tag.F4 omegaWord α) c :=
  nWord_conj_pinnedX omegaWord hα c

/-- One step of the torus parameter under conjugation by `n_i`. -/
@[expose] def stepA (τ : Tag) (i : Fin τ.rank) (a : Fin τ.rank → Kˣ) : Fin τ.rank → Kˣ :=
  fun j => a j * a i ^ (-τ.cartan i j)

theorem weylElt_conj_rootDiagUnit' {τ : Tag} (a : Fin τ.rank → Kˣ) (i : Fin τ.rank) :
    weylElt τ K i 1 * rootDiagUnit τ a * (weylElt τ K i 1)⁻¹ = rootDiagUnit τ (stepA τ i a) := by
  have h := rootDiagUnit_conj_weylElt_one (K := K) a i
  have h2 : weylElt τ K i 1 * rootDiagUnit τ a * (weylElt τ K i 1)⁻¹ =
      (torusElt τ K i (a i))⁻¹ * rootDiagUnit τ a := by
    rw [eq_inv_mul_iff_mul_eq]
    calc torusElt τ K i (a i) * (weylElt τ K i 1 * rootDiagUnit τ a * (weylElt τ K i 1)⁻¹) =
        (rootDiagUnit τ a * weylElt τ K i 1 * (rootDiagUnit τ a)⁻¹) * rootDiagUnit τ a *
          (weylElt τ K i 1)⁻¹ := by rw [h]; group
      _ = rootDiagUnit τ a := by group
  have hinv : ∀ b : Fin τ.rank → Kˣ, (rootDiagUnit τ b : ModGL τ K)⁻¹ = rootDiagUnit τ b⁻¹ :=
    fun b => inv_eq_of_mul_eq_one_right (by rw [← rootDiagUnit_mul, mul_inv_cancel, rootDiagUnit_one])
  rw [h2, torusElt_eq_rootDiagUnit, hinv, ← rootDiagUnit_mul]
  congr 1
  funext j
  simp [stepA, mul_comm, zpow_neg]

theorem nWord_conj_rootDiagUnit {τ : Tag} (l : List (Fin τ.rank)) (a : Fin τ.rank → Kˣ) :
    nWord τ K l * rootDiagUnit τ a * (nWord τ K l)⁻¹ =
      rootDiagUnit τ (l.foldr (stepA τ) a) := by
  induction l with
  | nil => simp [nWord]
  | cons i l ih =>
    have h1 : nWord τ K (i :: l) = weylElt τ K i 1 * nWord τ K l := by simp [nWord]
    rw [h1, mul_inv_rev]
    calc weylElt τ K i 1 * nWord τ K l * rootDiagUnit τ a * ((nWord τ K l)⁻¹ * (weylElt τ K i 1)⁻¹)
        = weylElt τ K i 1 * (nWord τ K l * rootDiagUnit τ a * (nWord τ K l)⁻¹) *
            (weylElt τ K i 1)⁻¹ := by group
      _ = _ := by rw [ih, weylElt_conj_rootDiagUnit', List.foldr_cons]

/-- The exponent vector step. -/
@[expose] def stepZ (τ : Tag) (i : Fin τ.rank) (n : Fin τ.rank → ℤ) : Fin τ.rank → ℤ :=
  fun j => n j - n i * τ.cartan i j

theorem foldr_stepA_zpow {τ : Tag} (w : Kˣ) (l : List (Fin τ.rank)) (n : Fin τ.rank → ℤ) :
    l.foldr (stepA τ) (fun j => w ^ n j) = fun j => w ^ (l.foldr (stepZ τ) n j) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldr_cons, ih]
    funext j
    simp only [stepA, stepZ, ← zpow_mul, ← zpow_add]
    congr 1
    ring

theorem omega_exps : ∀ j : Fin Tag.F4.rank, omegaWord.foldr (stepZ Tag.F4) (fun j => (Tag.F4.cartan 2 j : ℤ)) j =
    (-2 : ℤ) * Tag.F4.cartan 0 j + (-2) * Tag.F4.cartan 1 j + (-1) * Tag.F4.cartan 2 j +
      (-1) * Tag.F4.cartan 3 j := by
  decide +kernel

theorem omega_torus [CharP K 2] (w : Kˣ) :
    nWord Tag.F4 K omegaWord * torusElt Tag.F4 K 2 w * (nWord Tag.F4 K omegaWord)⁻¹ =
      torusElt Tag.F4 K 0 (w ^ (-2 : ℤ)) * torusElt Tag.F4 K 1 (w ^ (-2 : ℤ)) *
        torusElt Tag.F4 K 2 w⁻¹ * torusElt Tag.F4 K 3 w⁻¹ := by
  rw [torusElt_eq_rootDiagUnit, nWord_conj_rootDiagUnit]
  simp only [torusElt_eq_rootDiagUnit, ← rootDiagUnit_mul]
  congr 1
  have := foldr_stepA_zpow (K := K) (τ := Tag.F4) w omegaWord (fun j => (Tag.F4.cartan 2 j : ℤ))
  rw [this]
  funext j
  simp only [Pi.mul_apply, ← zpow_mul, ← zpow_neg_one, ← zpow_add]
  congr 1
  rw [omega_exps j]

theorem exists_omega_F4four [CharP K 2] : ∃ ω : adjointGroup Tag.F4 K,
    (∀ i k : Fin 3, i ≠ k → ∀ c : K,
      (ω : ModGL Tag.F4 K) * pinnedX Tag.F4 K (pathRoot nodeF4A2 i k) c * (ω : ModGL Tag.F4 K)⁻¹ =
        pinnedX Tag.F4 K (pathRoot nodeF4A2 (Fin.rev k) (Fin.rev i)) c) ∧
    (∀ i k : Fin 2, i ≠ k → ∀ c : K,
      (ω : ModGL Tag.F4 K) * pinnedX Tag.F4 K (pathRoot nodeF4A1 i k) c * (ω : ModGL Tag.F4 K)⁻¹ =
        pinnedX Tag.F4 K (pathRoot nodeF4A1 i k) c) ∧
    (∀ w : Kˣ, (ω : ModGL Tag.F4 K) * torusElt Tag.F4 K 2 w * (ω : ModGL Tag.F4 K)⁻¹ =
      torusElt Tag.F4 K 0 (w ^ (-2 : ℤ)) * torusElt Tag.F4 K 1 (w ^ (-2 : ℤ)) *
        torusElt Tag.F4 K 2 w⁻¹ * torusElt Tag.F4 K 3 w⁻¹) := by
  refine ⟨⟨nWord Tag.F4 K omegaWord, nWord_mem _⟩, ?_, ?_, ?_⟩
  · intro i k hik c
    show nWord Tag.F4 K omegaWord * _ * (nWord Tag.F4 K omegaWord)⁻¹ = _
    rw [omega_conj_pinnedX (pathRoot_isRoot isPath_F4A2 hik) c, img_A2 i k hik]
  · intro i k hik c
    show nWord Tag.F4 K omegaWord * _ * (nWord Tag.F4 K omegaWord)⁻¹ = _
    rw [omega_conj_pinnedX (pathRoot_isRoot isPath_F4A1 hik) c, img_A1 i k hik]
  · intro w
    exact omega_torus w

end CFSG.LeanEval.Ore.ExcResidue.F4Four
