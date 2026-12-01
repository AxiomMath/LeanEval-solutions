module

public import LeanEval.Ore.Lie.ExcResidue.Q4Map
public import LeanEval.Ore.Lie.ExcResidue.Q4E8
public import LeanEval.Ore.Lie.ExcResidue.Q4TorusE
public import LeanEval.Ore.Lie.ExcResidue.MatCover.GF4

/-!
# `E8(4)`: the certificate over `𝔽₄` and its transport to every `K` with `|K| = 4`

`E8Cert` is stated entirely over the computable field `GF4`.  Every field is checked by
`decide +kernel` (the word relation `hSR` and the layer left inverses) or comes from the covering
pipeline (`cov1`, `covm`).  `E8Cert.toData` produces `Q4E8Data K`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall

/-- The `E8(4)` certificate over `GF4`. -/
structure E8Cert where
  lS : List (Fin (7 + 1) × Fin (7 + 1) × GF4)
  lR : List (Fin (7 + 1) × Fin (7 + 1) × GF4)
  hlS : ∀ p ∈ lS, p.1 ≠ p.2.1
  hSR : twProdC GF4 7 lS * twProdC GF4 7 lR * twProdC GF4 7 (twFlipC lS) = twProdC GF4 7 lR
  cov1 : ∀ A : Matrix.SpecialLinearGroup (Fin (7 + 1)) GF4,
    ∃ P Q : Matrix.SpecialLinearGroup (Fin (7 + 1)) GF4,
      A = P * twProdC GF4 7 lS * P⁻¹ * (Q * twProdC GF4 7 lS ^ (1 : ℤ) * Q⁻¹)
  covm : ∀ A : Matrix.SpecialLinearGroup (Fin (7 + 1)) GF4,
    ∃ P Q : Matrix.SpecialLinearGroup (Fin (7 + 1)) GF4,
      A = P * twProdC GF4 7 lS * P⁻¹ * (Q * twProdC GF4 7 lS ^ (-1 : ℤ) * Q⁻¹)
  certR : ∀ u : GF4ˣ, u ≠ 1 → ∀ d : ℤ, 1 ≤ d → d ≤ 3 →
    ∃ L : List (Fin Tag.E8.rank → ℤ), L.Nodup ∧
      (∀ α, (IsRoot Tag.E8 α ∧ parabolicDegree Tag.E8 (pathSet nodeE8) α = d) ↔ α ∈ L) ∧
      ∃ Lft : Matrix (Fin L.length) (Fin L.length) GF4,
        Lft * (layProdK Tag.E8 GF4 L (rootWord nodeE8 lS) - (((u ^ (-d) : GF4ˣ) : GF4)) • 1) = 1
  certO : ∀ u : GF4ˣ, u ≠ 1 → ∀ d : ℤ, 1 ≤ d → d ≤ 3 →
    ∃ L : List (Fin Tag.E8.rank → ℤ), L.Nodup ∧
      (∀ α, (IsRoot Tag.E8 α ∧ parabolicDegree Tag.E8 (pathSet nodeE8) α = -d) ↔ α ∈ L) ∧
      ∃ Lft : Matrix (Fin L.length) (Fin L.length) GF4,
        Lft * (layProdK Tag.E8 GF4 L (rootWord nodeE8 lS) - (((u ^ d : GF4ˣ) : GF4)) • 1) = 1

variable {K : Type} [Field K]

/-- transport of the cover along a ring equivalence -/
theorem cover_transfer {n : ℕ} (e : GF4 ≃+* K) (S : Matrix.SpecialLinearGroup (Fin n) GF4) (ε : ℤ)
    (h : ∀ A : Matrix.SpecialLinearGroup (Fin n) GF4,
      ∃ P Q : Matrix.SpecialLinearGroup (Fin n) GF4, A = P * S * P⁻¹ * (Q * S ^ ε * Q⁻¹))
    (A : Matrix.SpecialLinearGroup (Fin n) K) :
    ∃ P Q : Matrix.SpecialLinearGroup (Fin n) K,
      A = P * Matrix.SpecialLinearGroup.map (e : GF4 →+* K) S * P⁻¹ *
        (Q * Matrix.SpecialLinearGroup.map (e : GF4 →+* K) S ^ ε * Q⁻¹) := by
  obtain ⟨P, Q, hPQ⟩ := h (Matrix.SpecialLinearGroup.map (e.symm : K →+* GF4) A)
  refine ⟨Matrix.SpecialLinearGroup.map (e : GF4 →+* K) P,
    Matrix.SpecialLinearGroup.map (e : GF4 →+* K) Q, ?_⟩
  have h1 := congrArg (Matrix.SpecialLinearGroup.map (e : GF4 →+* K)) hPQ
  simp only [map_mul, map_inv, map_zpow] at h1
  rw [← h1]
  apply Subtype.ext
  ext i j
  simp [Matrix.SpecialLinearGroup.map_apply_coe]

variable [Finite K] [CharP K 2]

theorem E8Cert.hm : ∀ α ∈ parabolicRadicalRoots Tag.E8 (pathSet nodeE8),
    parabolicDegree Tag.E8 (pathSet nodeE8) α ≤ (3 : ℕ) := by
  have hJ : routePJ Tag.E8 = pathSet nodeE8 := routePJ_eq_pathSet (by decide)
  have := routePm_spec Tag.E8
  rw [hJ] at this
  exact fun α hα => this α hα

theorem map_cert_eq {K₁ K₂ : Type} [Field K₁] [Field K₂] (f : K₁ →+* K₂) {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) K₁) (c : K₁) (h : A * (B - c • 1) = 1) :
    A.map f * (B.map f - f c • 1) = 1 := by
  have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) K₁ => M.map f) h
  rw [Matrix.map_mul, Matrix.map_sub _ (map_sub f)] at h1
  have h2 : (c • (1 : Matrix (Fin n) (Fin n) K₁)).map f = f c • (1 : Matrix (Fin n) (Fin n) K₂) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [h2] at h1
  rw [h1]
  ext i j
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- Transport of the certificate to a field with four elements. -/
noncomputable def E8Cert.toData (C : E8Cert) (hK : Nat.card K = 4) : Q4E8Data K := by
  classical
  let e : GF4 ≃+* K := Classical.choice (GF4.ringcard K hK)
  have hJ : routePJ Tag.E8 = pathSet nodeE8 := routePJ_eq_pathSet (by decide)
  let T := q4TorusE8 K hK
  have hlS' : ∀ p ∈ mapWord (e : GF4 →+* K) C.lS, p.1 ≠ p.2.1 := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact C.hlS q hq
  have hS : twProdC K 7 (mapWord (e : GF4 →+* K) C.lS) =
      Matrix.SpecialLinearGroup.map (e : GF4 →+* K) (twProdC GF4 7 C.lS) :=
    (map_twProdC _ 7 C.lS).symm
  have key : ∀ {ε₀' : Fin (7 + 1) → Fin (7 + 1) → ℤ}
      {π' : Matrix.SpecialLinearGroup (Fin (7 + 1)) K →* ModGL Tag.E8 K},
      PathHomSpec nodeE8 ε₀' π' → ∀ ζ : Kˣ, ζ ≠ 1 →
      (∀ y ∈ parabolicRadical Tag.E8 K (pathSet nodeE8),
        (levelElt Tag.E8 K ζ * π' (twProdC K 7 (mapWord (e : GF4 →+* K) C.lS))) * y =
          y * (levelElt Tag.E8 K ζ * π' (twProdC K 7 (mapWord (e : GF4 →+* K) C.lS))) → y = 1) ∧
      (∀ y ∈ oppRadical Tag.E8 K (pathSet nodeE8),
        (levelElt Tag.E8 K ζ * π' (twProdC K 7 (mapWord (e : GF4 →+* K) C.lS))) * y =
          y * (levelElt Tag.E8 K ζ * π' (twProdC K 7 (mapWord (e : GF4 →+* K) C.lS))) → y = 1) := by
    intro ε₀' π' hπ ζ hζ
    let u : GF4ˣ := (Units.mapEquiv (e : GF4 ≃* K)).symm ζ
    have hu : Units.map (e : GF4 →* K) u = ζ := (Units.mapEquiv (e : GF4 ≃* K)).apply_symm_apply ζ
    have hu1 : u ≠ 1 := by
      intro h; apply hζ; rw [← hu, h]; simp
    have hcast : ∀ k : ℤ, (((ζ ^ k : Kˣ)) : K) = e (((u ^ k : GF4ˣ)) : GF4) := by
      intro k
      rw [← hu]
      simp [map_zpow]
    have ha : levelElt Tag.E8 K ζ ∈ parabolicLevi Tag.E8 K (pathSet nodeE8) :=
      torusGroup_le_parabolicLevi _ (T.lev_mem ζ)
    have hz : ∀ (d : ℤ) (x : RootModule Tag.E8 K), x ∈ parabolicGraded Tag.E8 K (pathSet nodeE8) d →
        (levelElt Tag.E8 K ζ : Module.End K (RootModule Tag.E8 K)) x = ((ζ ^ d : Kˣ) : K) • x :=
      fun d x hx => levelElt_act ζ (by rw [hJ]; exact hx)
    refine fpf_of_layers (Or.inr (Or.inr (Or.inr rfl))) isPath_E8 hπ 3 E8Cert.hm _ hlS'
      (levelElt Tag.E8 K ζ) ζ ha hz ?_ ?_
    · intro d hd1 hd3
      obtain ⟨L, hnd, hLay, Lft, hLft⟩ := C.certR u hu1 d hd1 (by exact_mod_cast hd3)
      refine ⟨L, hnd, hLay, Lft.map (e : GF4 →+* K), ?_⟩
      rw [rootWord_mapWord, layProdK_map, hcast]
      exact map_cert_eq (e : GF4 →+* K) _ _ _ hLft
    · intro d hd1 hd3
      obtain ⟨L, hnd, hLay, Lft, hLft⟩ := C.certO u hu1 d hd1 (by exact_mod_cast hd3)
      refine ⟨L, hnd, hLay, Lft.map (e : GF4 →+* K), ?_⟩
      rw [rootWord_mapWord, layProdK_map, hcast]
      exact map_cert_eq (e : GF4 →+* K) _ _ _ hLft
  refine
    { T := T
      lS := mapWord (e : GF4 →+* K) C.lS
      lR := mapWord (e : GF4 →+* K) C.lR
      hSR := ?_
      fpfO := ?_
      fpfR := ?_
      cov1 := ?_
      covm := ?_ }
  · have := congrArg (Matrix.SpecialLinearGroup.map (e : GF4 →+* K)) C.hSR
    simpa only [map_mul, map_twProdC, mapWord_twFlipC] using this
  · intro ε₀' π' hπ ζ hζ
    exact (key hπ ζ hζ).2
  · intro ε₀' π' hπ ζ hζ
    exact (key hπ ζ hζ).1
  · intro A
    rw [hS]
    exact cover_transfer e _ _ C.cov1 A
  · intro A
    rw [hS]
    exact cover_transfer e _ _ C.covm A

end CFSG.LeanEval.Ore.ExcResidue
