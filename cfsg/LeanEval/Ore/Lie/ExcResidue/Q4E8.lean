module

public import LeanEval.Ore.Lie.ExcResidue.RouteP4SS
public import LeanEval.Ore.Lie.ExcResidue.Q4Inst
public import LeanEval.Ore.Lie.ExcResidue.WeylFlipC

/-!
# Route P at `q = 4`, `E8`: from the cover, the fixed-point-freeness and the torus inputs

`S = twProd lS` is a (cyclic semisimple) element of `SL₈(4)` given as a word in transvections, with a
reality word `lR` (`S R F = R`, `F` the path flip of `S`).  The cover and the fixed-point-freeness of
`lev λ * π S` on both radicals are hypotheses (certificates from x-rg-cover / x-rg-act).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore
  CFSG.LeanEval.Ore.ExcSmall

variable {τ : Tag} {K : Type} [Field K] [Finite K] [CharP K 2] {m : ℕ} {node : Fin m → Fin τ.rank}
  {ε₀ : Fin (m + 1) → Fin (m + 1) → ℤ}
  {π : Matrix.SpecialLinearGroup (Fin (m + 1)) K →* ModGL τ K}

/-- the inverter `ω = π R · ṅ_w` with its two inversion properties -/
theorem exists_inverter (hπ : PathHomSpec node ε₀ π) (hp : IsPath τ m node)
    (w : List (Fin τ.rank))
    (hw : ∀ i k : Fin (m + 1), i ≠ k →
      wordImage τ w (pathRoot node i k) = pathRoot node (Fin.rev k) (Fin.rev i))
    (lS lR : List (Fin (m + 1) × Fin (m + 1) × K))
    (h : twProdC K m lS * twProdC K m lR * twProdC K m (twFlipC lS) = twProdC K m lR)
    (lev : Kˣ → ModGL τ K) (J : Set (Fin τ.rank)) (hJ : J = pathSet node)
    (hlev_mem : ∀ ζ, lev ζ ∈ torusGroup τ K)
    (hlev_act : ∀ (ζ : Kˣ) (d : ℤ) (x : RootModule τ K), x ∈ parabolicGraded τ K J d →
      (lev ζ : Module.End K (RootModule τ K)) x = ((ζ ^ d : Kˣ) : K) • x)
    (hinv : ∀ ζ, nWord τ K w * lev ζ * (nWord τ K w)⁻¹ = lev ζ⁻¹) :
    ∃ ω : adjointGroup τ K,
      (∀ ζ, (ω : ModGL τ K) * lev ζ * (ω : ModGL τ K)⁻¹ = lev ζ⁻¹) ∧
      (ω : ModGL τ K) * (π (twProdC K m lS))⁻¹ * (ω : ModGL τ K)⁻¹ = π (twProdC K m lS) := by
  have hmem : π (twProdC K m lR) * nWord τ K w ∈ adjointGroup τ K :=
    mul_mem (twProdC_mem hπ lR) (nWord_mem w)
  refine ⟨⟨_, hmem⟩, fun ζ => ?_, ?_⟩
  · show π (twProdC K m lR) * nWord τ K w * lev ζ * (π (twProdC K m lR) * nWord τ K w)⁻¹ = lev ζ⁻¹
    have hL : π (twProdC K m lR) ∈ parabolicLevi τ K J := by
      rw [hJ]; exact path_hom_mem_levi hp hπ _
    have hc : lev ζ⁻¹ * π (twProdC K m lR) = π (twProdC K m lR) * lev ζ⁻¹ :=
      levelTorus_commute J ζ⁻¹ (hlev_act ζ⁻¹) hL
    calc π (twProdC K m lR) * nWord τ K w * lev ζ * (π (twProdC K m lR) * nWord τ K w)⁻¹
        = π (twProdC K m lR) * (nWord τ K w * lev ζ * (nWord τ K w)⁻¹) * (π (twProdC K m lR))⁻¹ := by
          group
      _ = lev ζ⁻¹ := by rw [hinv, ← hc]; group
  · have hF := flip_twProdC hπ hp w hw lS
    set S := twProdC K m lS
    set R := twProdC K m lR
    set F := twProdC K m (twFlipC lS)
    set n := nWord τ K w
    have hS : S = R * F⁻¹ * R⁻¹ := by
      calc S = S * R * F * F⁻¹ * R⁻¹ := by group
        _ = R * F⁻¹ * R⁻¹ := by rw [h]
    have hn : n * (π S)⁻¹ * n⁻¹ = (π F)⁻¹ := by
      rw [← hF]; group
    show π R * n * (π S)⁻¹ * (π R * n)⁻¹ = π S
    calc π R * n * (π S)⁻¹ * (π R * n)⁻¹ = π R * (n * (π S)⁻¹ * n⁻¹) * (π R)⁻¹ := by group
      _ = π (R * F⁻¹ * R⁻¹) := by rw [hn]; simp [map_mul, map_inv]
      _ = π S := by rw [← hS]

/-- All the data for `E8(4)`: torus inputs, the semisimple `S` with its reality word, the
fixed-point-freeness of `lev λ * π S` on both radicals, and the cover for `ε = ±1`. -/
structure Q4E8Data (K : Type) [Field K] [Finite K] [CharP K 2] where
  T : Q4TorusIn Tag.E8 K ExcSmall.nodeE8
  lS : List (Fin (7 + 1) × Fin (7 + 1) × K)
  lR : List (Fin (7 + 1) × Fin (7 + 1) × K)
  hSR : twProdC K 7 lS * twProdC K 7 lR * twProdC K 7 (twFlipC lS) = twProdC K 7 lR
  fpfO : ∀ {ε₀' : Fin (7 + 1) → Fin (7 + 1) → ℤ}
      {π' : Matrix.SpecialLinearGroup (Fin (7 + 1)) K →* ModGL Tag.E8 K},
      PathHomSpec ExcSmall.nodeE8 ε₀' π' →
      ∀ ζ : Kˣ, ζ ≠ 1 → ∀ y ∈ oppRadical Tag.E8 K (pathSet ExcSmall.nodeE8),
        (T.lev ζ * π' (twProdC K 7 lS)) * y = y * (T.lev ζ * π' (twProdC K 7 lS)) → y = 1
  fpfR : ∀ {ε₀' : Fin (7 + 1) → Fin (7 + 1) → ℤ}
      {π' : Matrix.SpecialLinearGroup (Fin (7 + 1)) K →* ModGL Tag.E8 K},
      PathHomSpec ExcSmall.nodeE8 ε₀' π' →
      ∀ ζ : Kˣ, ζ ≠ 1 → ∀ y ∈ parabolicRadical Tag.E8 K (pathSet ExcSmall.nodeE8),
        (T.lev ζ * π' (twProdC K 7 lS)) * y = y * (T.lev ζ * π' (twProdC K 7 lS)) → y = 1
  cov1 : ∀ A : Matrix.SpecialLinearGroup (Fin (7 + 1)) K,
      ∃ P Q : Matrix.SpecialLinearGroup (Fin (7 + 1)) K,
        A = P * twProdC K 7 lS * P⁻¹ * (Q * twProdC K 7 lS ^ (1 : ℤ) * Q⁻¹)
  covm : ∀ A : Matrix.SpecialLinearGroup (Fin (7 + 1)) K,
      ∃ P Q : Matrix.SpecialLinearGroup (Fin (7 + 1)) K,
        A = P * twProdC K 7 lS * P⁻¹ * (Q * twProdC K 7 lS ^ (-1 : ℤ) * Q⁻¹)

theorem q4_E8 (hK : Nat.card K = 4) (D : Q4E8Data K) :
    commutatorSet (AdjointQuotient Tag.E8 K) = Set.univ := by
  obtain ⟨ε₀, π, hπ⟩ := path_hom_ct (K := K) ExcSmall.isPath_E8 ExcSmall.pathRootsOK_E8 (Or.inr rfl)
  have hJ : routePJ Tag.E8 = pathSet ExcSmall.nodeE8 := routePJ_eq_pathSet (by decide)
  obtain ⟨ω, hω1, hω2⟩ := exists_inverter hπ ExcSmall.isPath_E8 D.T.w D.T.hw D.lS D.lR D.hSR D.T.lev
    (routePJ Tag.E8) hJ D.T.lev_mem D.T.lev_act D.T.inv
  refine q4ss_adjointQuotient ExcSmall.isPath_E8 ExcSmall.pathRootsOK_E8 hπ hK D.T.lev D.T.lev_mem
    D.T.lev_mul D.T.lev_one (by rw [← hJ]; exact D.T.lev_act) ?_ (twProdC K 7 D.lS) (D.fpfO hπ)
    (D.fpfR hπ) D.cov1 D.covm ω hω1 hω2
  intro t ht
  obtain ⟨ζ, h, rfl, hh⟩ := D.T.split t ht
  have := closure_torus_le_range hπ hJ hh
  obtain ⟨D', rfl⟩ := this
  exact ⟨ζ, D', rfl⟩

end CFSG.LeanEval.Ore.ExcResidue
