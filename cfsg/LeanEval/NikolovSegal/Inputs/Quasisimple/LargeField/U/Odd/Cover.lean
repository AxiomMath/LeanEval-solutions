module

public import Mathlib
public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.U.Odd.Vcover
public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.U.Main

/-!
# `AutCover`-type coverings of the Heisenberg radicals of `UO` (node `lfUO-cover`)
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.UO

open NikolovSegal.Quasisimple.Width.SU CFSG.ClassicalGroups.Unitary
  NikolovSegal.Quasisimple.LargeField.A
open Matrix hiding J
open NikolovSegal.Quasisimple.LargeField.U (StdPar stdAut' PCov dU leviGL radical_pcov
    radical_minus_pcov)

variable {F : Type} [Field F] {σ : F ≃+* F}

/-- A set `S ⊆ UO` is covered with `L` automorphisms, for every choice of standard parameters. -/
@[expose] def PCovO (hσ : IsUnitaryInvolution σ) {m : ℕ} (S : Set (UO σ (Fin (m + 1)))) (L : ℕ) :
    Prop :=
  ∀ π : Fin L → StdParO σ, ∃ c : Fin L → UO σ (Fin (m + 1)),
    CoverSet S Set.univ (fun k => MulAut.conj (c k) * stdAutO hσ.invol (π k))

open Pointwise in
theorem PCovO.mul (hσ : IsUnitaryInvolution σ) {m : ℕ} {S T : Set (UO σ (Fin (m + 1)))} {L₁ L₂ : ℕ}
    (hS : PCovO hσ S L₁) (hT : PCovO hσ T L₂) : PCovO hσ (S * T) (L₁ + L₂) := by
  intro π
  obtain ⟨c₁, h₁⟩ := hS (fun k => π (Fin.castAdd _ k))
  obtain ⟨c₂, h₂⟩ := hT (fun k => π (Fin.natAdd _ k))
  refine ⟨Fin.append c₁ c₂, ?_⟩
  have hm := h₁.mul h₂
  have hfun : (fun k : Fin (L₁ + L₂) =>
      (MulAut.conj (Fin.append c₁ c₂ k) * stdAutO hσ.invol (π k) : MulAut (UO σ (Fin (m + 1))))) =
      Fin.append (fun k : Fin L₁ => (MulAut.conj (c₁ k) * stdAutO hσ.invol (π (Fin.castAdd _ k)) :
          MulAut (UO σ (Fin (m + 1)))))
        (fun k : Fin L₂ => (MulAut.conj (c₂ k) * stdAutO hσ.invol (π (Fin.natAdd _ k)) :
          MulAut (UO σ (Fin (m + 1))))) := by
    funext k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k <;> simp
  rw [hfun]
  exact hm

theorem PCovO.mono (hσ : IsUnitaryInvolution σ) {m : ℕ} {S T : Set (UO σ (Fin (m + 1)))} {L : ℕ}
    (h : PCovO hσ S L) (hT : T ⊆ S) : PCovO hσ T L := fun π => by
  obtain ⟨c, hc⟩ := h π
  exact ⟨c, hc.mono hT subset_rfl⟩

theorem dU_one {m : ℕ} : (dU (1 : Fˣ) : GL (Fin (m + 1)) F) = 1 := by
  apply Units.ext
  rw [U.dU_coe]
  simp [U.dvec]


theorem leviGL_one {m : ℕ} : (leviGL σ (1 : GL (Fin (m + 1)) F) : GL (Fin (m + 1) ⊕ Fin (m + 1)) F)
    = 1 := by
  apply Units.ext
  rw [U.leviGL_val]
  simp [leviMat, cj_one, fromBlocks_one]

theorem stdAut'_one_val (hσ : IsUnitaryInvolution σ) {m : ℕ} (φ : F ≃+* F)
    (hφ : ∀ x, φ (σ x) = σ (φ x)) (h : UH σ (Fin (m + 1))) :
    ((stdAut' hσ ⟨1, φ, hφ⟩ h : UH σ (Fin (m + 1))) : GL (Fin (m + 1) ⊕ Fin (m + 1)) F) =
      U.glMap φ (h : GL (Fin (m + 1) ⊕ Fin (m + 1)) F) := by
  have e : ((stdAut' hσ ⟨1, φ, hφ⟩ h : UH σ (Fin (m + 1))) : GL (Fin (m + 1) ⊕ Fin (m + 1)) F) =
      leviGL σ (dU (1 : Fˣ)) * U.glMap φ (h : GL _ F) * (leviGL σ (dU (1 : Fˣ)))⁻¹ := rfl
  rw [e, dU_one, leviGL_one]
  simp

theorem stdAutO_eps (hσ : IsUnitaryInvolution σ) {m : ℕ} (π : StdParO σ) (h : UH σ (Fin (m + 1))) :
    stdAutO hσ.invol π (eps σ (Fin (m + 1)) h) =
      eps σ (Fin (m + 1)) (stdAut' hσ ⟨1, π.φ, π.hφ⟩ h) := by
  apply UO.ext_mat
  have h1 : UO.mat (stdAutO hσ.invol π (eps σ (Fin (m + 1)) h)) =
      dgM F (Fin (m + 1)) 1 π.d * (UO.mat (eps σ (Fin (m + 1)) h)).map π.φ *
        ((dgO (Fin (m + 1)) 1 π.d)⁻¹ : GL (XO (Fin (m + 1))) F).val := rfl
  rw [h1, eps_mat, eps_mat]
  have h2 := stdAut'_one_val hσ π.φ π.hφ h
  have h2' : UH.mat (stdAut' hσ ⟨1, π.φ, π.hφ⟩ h) = (UH.mat h).map π.φ := by
    have := congrArg (fun g : GL (Fin (m + 1) ⊕ Fin (m + 1)) F =>
        (g : Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) F)) h2
    exact this
  rw [h2']
  ext a b
  rcases a with (a | a) | a <;> rcases b with (b | b) | b <;>
    simp [dgM, dgO, Matrix.diagonal_mul, Matrix.mul_diagonal, fromBlocks, Matrix.of_apply,
      Matrix.diagonal_apply, Matrix.map_apply]


theorem skew_of_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι F)
    (h : S + cj σ S + vvs σ (0 : ι → F) = 0) : S ∈ skew σ ι := by
  rw [mem_skew']
  have := h
  simp [vvs] at this
  rw [add_comm]; exact this

theorem uU_zero_eq_eps (hσ : IsUnitaryInvolution σ) {m : ℕ} (S : Matrix (Fin (m + 1)) (Fin (m + 1))
    F)
    (h : S + cj σ S + vvs σ (0 : Fin (m + 1) → F) = 0) :
    uU hσ.invol 0 S h = eps σ (Fin (m + 1)) (uPl σ ⟨S, skew_of_zero S h⟩) := by
  apply UO.ext_mat
  rw [uU_mat, eps_mat, uPl_mat]
  ext a b
  rcases a with (a | a) | a <;> rcases b with (b | b) | b <;>
    simp [uMat, colV, rowV, fromBlocks, Matrix.of_apply]

theorem lU_zero_eq_eps (hσ : IsUnitaryInvolution σ) {m : ℕ} (S : Matrix (Fin (m + 1)) (Fin (m + 1))
    F)
    (h : S + cj σ S + vvs σ (0 : Fin (m + 1) → F) = 0) :
    lU hσ.invol 0 S h = eps σ (Fin (m + 1)) (lMi σ ⟨S, skew_of_zero S h⟩) := by
  apply UO.ext_mat
  rw [lU_mat, eps_mat, lMi_mat]
  ext a b
  rcases a with (a | a) | a <;> rcases b with (b | b) | b <;>
    simp [lMat, colV, rowV, fromBlocks, Matrix.of_apply]

/-- the set `Z⁺ = {u(0,S)}` -/
@[expose] def Zp (hσ : IsUnitaryInvolution σ) (m : ℕ) : Set (UO σ (Fin (m + 1))) :=
  {g | ∃ (S : Matrix (Fin (m + 1)) (Fin (m + 1)) F) (h : S + cj σ S + vvs σ (0 : Fin (m + 1) → F) =
      0),
    g = uU hσ.invol 0 S h}

/-- the set `Z⁻ = {l(0,T)}` -/
@[expose] def Zm (hσ : IsUnitaryInvolution σ) (m : ℕ) : Set (UO σ (Fin (m + 1))) :=
  {g | ∃ (S : Matrix (Fin (m + 1)) (Fin (m + 1)) F) (h : S + cj σ S + vvs σ (0 : Fin (m + 1) → F) =
      0),
    g = lU hσ.invol 0 S h}

theorem pcov_eps (hσ : IsUnitaryInvolution σ) {m L : ℕ} {S : Set (UH σ (Fin (m + 1)))}
    (h : PCov hσ S L) : PCovO hσ (eps σ (Fin (m + 1)) '' S) L := by
  intro π
  obtain ⟨c, hc⟩ := h (fun k => ⟨1, (π k).φ, (π k).hφ⟩)
  refine ⟨fun k => eps σ (Fin (m + 1)) (c k), ?_⟩
  have := (hc.map (eps σ (Fin (m + 1))) (β' := fun k =>
    (MulAut.conj (eps σ (Fin (m + 1)) (c k)) * stdAutO hσ.invol (π k) : MulAut
        (UO σ (Fin (m + 1)))))
    (fun k x => by
      rw [MulAut.mul_apply, MulAut.conj_apply, stdAutO_eps hσ (π k) x, MulAut.mul_apply,
        MulAut.conj_apply, map_mul, map_mul, map_inv]))
  exact this.mono subset_rfl (Set.subset_univ _)


/-- the set of all `u(v,S)` -/
@[expose] def PUset (hσ : IsUnitaryInvolution σ) (m : ℕ) : Set (UO σ (Fin (m + 1))) :=
  {g | ∃ (v : Fin (m + 1) → F) (S : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
      (h : S + cj σ S + vvs σ v = 0),
    g = uU hσ.invol v S h}

/-- the set of all `l(w,T)` -/
@[expose] def PLset (hσ : IsUnitaryInvolution σ) (m : ℕ) : Set (UO σ (Fin (m + 1))) :=
  {g | ∃ (v : Fin (m + 1) → F) (S : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
      (h : S + cj σ S + vvs σ v = 0),
    g = lU hσ.invol v S h}

theorem Zp_subset (hσ : IsUnitaryInvolution σ) (m : ℕ) :
    Zp hσ m ⊆ eps σ (Fin (m + 1)) '' (Set.range (uPl σ : skew σ (Fin (m + 1)) → UH σ (Fin (m + 1))))
        := by
  rintro _ ⟨S, h, rfl⟩
  exact ⟨_, ⟨⟨S, skew_of_zero S h⟩, rfl⟩, (uU_zero_eq_eps hσ S h).symm⟩

theorem Zm_subset (hσ : IsUnitaryInvolution σ) (m : ℕ) :
    Zm hσ m ⊆ eps σ (Fin (m + 1)) '' (Set.range (lMi σ : skew σ (Fin (m + 1)) → UH σ (Fin (m + 1))))
        := by
  rintro _ ⟨S, h, rfl⟩
  exact ⟨_, ⟨⟨S, skew_of_zero S h⟩, rfl⟩, (lU_zero_eq_eps hσ S h).symm⟩

theorem coverSet_append {G : Type*} [Group G] {L₁ L₂ : ℕ} {β₁ : Fin L₁ → MulAut G}
    {β₂ : Fin L₂ → MulAut G} {z ζ : G}
    (h₁ : ∃ x : Fin L₁ → G, z = prodFin fun i => twComm (β₁ i) (x i))
    (h₂ : ∃ x : Fin L₂ → G, ζ = prodFin fun i => twComm (β₂ i) (x i)) :
    ∃ x : Fin (L₁ + L₂) → G, z * ζ = prodFin fun i => twComm (Fin.append β₁ β₂ i) (x i) := by
  have c₁ : CoverSet ({z} : Set G) Set.univ β₁ := by
    rintro _ rfl
    obtain ⟨x, hx⟩ := h₁
    exact ⟨x, fun _ => trivial, hx⟩
  have c₂ : CoverSet ({ζ} : Set G) Set.univ β₂ := by
    rintro _ rfl
    obtain ⟨x, hx⟩ := h₂
    exact ⟨x, fun _ => trivial, hx⟩
  obtain ⟨x, -, hx⟩ := c₁.mul c₂ (z * ζ) ⟨z, rfl, ζ, rfl, rfl⟩
  exact ⟨x, hx⟩

theorem pcovO_plus : ∃ K₀ L : ℕ, ∀ (F : Type) [Field F] [Finite F] (σ : F ≃+* F)
    (hσ : IsUnitaryInvolution σ), K₀ < Nat.card F → ∀ m : ℕ,
    PCovO hσ (PUset hσ m) L := by
  obtain ⟨K₁, L₁, hv⟩ := vsolve
  obtain ⟨K₂, L₂, hr⟩ := radical_pcov
  refine ⟨max K₁ K₂, 1 * L₁ + L₂, fun F _ _ σ hσ hK m π => ?_⟩
  have k1 : K₁ < Nat.card F := lt_of_le_of_lt (le_max_left _ _) hK
  have k2 : K₂ < Nat.card F := lt_of_le_of_lt (le_max_right _ _) hK
  obtain ⟨lam, hlam, H⟩ := hv F σ hσ k1 1 (Or.inl rfl) (fun k => (π (Fin.castAdd _ k)).d)
    (fun k => (π (Fin.castAdd _ k)).φ)
  obtain ⟨c₂, hc₂⟩ := pcov_eps hσ (hr F σ hσ k2 m) (fun k => π (Fin.natAdd _ k))
  refine ⟨Fin.append (fun k => dgUO (Fin (m + 1)) (lam k) (hlam k)) c₂, ?_⟩
  rintro _ ⟨v, S, h, rfl⟩
  obtain ⟨x₁, hx₁⟩ := vblock_plus hσ (ι := Fin (m + 1)) lam hlam (fun k => π (Fin.castAdd _ k))
    (fun y => by
      obtain ⟨t, ht⟩ := H y
      exact ⟨t, by simpa using ht⟩) v
  set z := prodFin fun k => twComm (MulAut.conj (dgUO (Fin (m + 1)) (lam k) (hlam k)) *
    stdAutO hσ.invol (π (Fin.castAdd _ k)) : MulAut (UO σ (Fin (m + 1)))) (x₁ k) with hz
  have hζ : HasV hσ.invol (z⁻¹ * uU hσ.invol v S h) 0 := by
    have := (HasV.inv hσ.invol hx₁).mul hσ.invol (⟨S, h, rfl⟩ : HasV hσ.invol (uU hσ.invol v S h) v)
    simpa using this
  obtain ⟨S', h', e'⟩ := hζ
  have hmem : z⁻¹ * uU hσ.invol v S h ∈ Zp hσ m := ⟨S', h', e'⟩
  obtain ⟨x₂, -, hx₂⟩ := hc₂ _ (Zp_subset hσ m hmem)
  have := coverSet_append (β₁ := fun k => (MulAut.conj (dgUO (Fin (m + 1)) (lam k) (hlam k)) *
    stdAutO hσ.invol (π (Fin.castAdd _ k)) : MulAut (UO σ (Fin (m + 1)))))
    (β₂ := fun k => (MulAut.conj (c₂ k) * stdAutO hσ.invol (π (Fin.natAdd _ k)) :
      MulAut (UO σ (Fin (m + 1))))) (z := z) (ζ := z⁻¹ * uU hσ.invol v S h) ⟨x₁, rfl⟩ ⟨x₂, hx₂⟩
  obtain ⟨x, hx⟩ := this
  refine ⟨x, fun _ => trivial, ?_⟩
  rw [mul_inv_cancel_left] at hx
  rw [hx]
  congr 1
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp


theorem pcovO_minus : ∃ K₀ L : ℕ, ∀ (F : Type) [Field F] [Finite F] (σ : F ≃+* F)
    (hσ : IsUnitaryInvolution σ), K₀ < Nat.card F → ∀ m : ℕ,
    PCovO hσ (PLset hσ m) L := by
  obtain ⟨K₁, L₁, hv⟩ := vsolve
  obtain ⟨K₂, L₂, hr⟩ := radical_minus_pcov
  refine ⟨max K₁ K₂, 1 * L₁ + L₂, fun F _ _ σ hσ hK m π => ?_⟩
  have k1 : K₁ < Nat.card F := lt_of_le_of_lt (le_max_left _ _) hK
  have k2 : K₂ < Nat.card F := lt_of_le_of_lt (le_max_right _ _) hK
  obtain ⟨lam, hlam, H⟩ := hv F σ hσ k1 (-1) (Or.inr rfl) (fun k => (π (Fin.castAdd _ k)).d)
    (fun k => (π (Fin.castAdd _ k)).φ)
  obtain ⟨c₂, hc₂⟩ := pcov_eps hσ (hr F σ hσ k2 m) (fun k => π (Fin.natAdd _ k))
  refine ⟨Fin.append (fun k => dgUO (Fin (m + 1)) (lam k) (hlam k)) c₂, ?_⟩
  rintro _ ⟨v, S, h, rfl⟩
  obtain ⟨x₁, hx₁⟩ := vblock_minus hσ (ι := Fin (m + 1)) lam hlam (fun k => π (Fin.castAdd _ k))
    (fun y => by
      obtain ⟨t, ht⟩ := H y
      exact ⟨t, by simpa using ht⟩) v
  set z := prodFin fun k => twComm (MulAut.conj (dgUO (Fin (m + 1)) (lam k) (hlam k)) *
    stdAutO hσ.invol (π (Fin.castAdd _ k)) : MulAut (UO σ (Fin (m + 1)))) (x₁ k) with hz
  have hζ : HasW hσ.invol (z⁻¹ * lU hσ.invol v S h) 0 := by
    have := (HasW.inv hσ.invol hx₁).mul hσ.invol (⟨S, h, rfl⟩ : HasW hσ.invol (lU hσ.invol v S h) v)
    simpa using this
  obtain ⟨S', h', e'⟩ := hζ
  have hmem : z⁻¹ * lU hσ.invol v S h ∈ Zm hσ m := ⟨S', h', e'⟩
  obtain ⟨x₂, -, hx₂⟩ := hc₂ _ (Zm_subset hσ m hmem)
  have := coverSet_append (β₁ := fun k => (MulAut.conj (dgUO (Fin (m + 1)) (lam k) (hlam k)) *
    stdAutO hσ.invol (π (Fin.castAdd _ k)) : MulAut (UO σ (Fin (m + 1)))))
    (β₂ := fun k => (MulAut.conj (c₂ k) * stdAutO hσ.invol (π (Fin.natAdd _ k)) :
      MulAut (UO σ (Fin (m + 1))))) (z := z) (ζ := z⁻¹ * lU hσ.invol v S h) ⟨x₁, rfl⟩ ⟨x₂, hx₂⟩
  obtain ⟨x, hx⟩ := this
  refine ⟨x, fun _ => trivial, ?_⟩
  rw [mul_inv_cancel_left] at hx
  rw [hx]
  congr 1
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

end NikolovSegal.Quasisimple.LargeField.UO
