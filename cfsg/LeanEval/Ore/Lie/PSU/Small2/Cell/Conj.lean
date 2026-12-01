module

public import LeanEval.Ore.Lie.PSU.Small.Cell21
public import LeanEval.Ore.Lie.PSU.Small.Cell19
public import LeanEval.Ore.Lie.PSU.Small2.Cell.ConjBlk

/-!
# Conjugating `x · lev(l) · z` by `radU` (piece C1, even case)

For `g = x · lev(l) · z` with `z` having lower block `Y`, and `u ∈ radU` with block `U`, if `1 - Y U`
is invertible then `u g u⁻¹ = x' · lev(l') · z'` with `l' = l · (1 + U (1-YU)⁻¹ Y)`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Small2

open Matrix CFSG.LeanEval.Ore.SUn.Cell

variable {K : Type} [Field K] {σ : K →+* K} {m : ℕ}

/-- the block matrix of `x · lev(l) · z` -/
theorem rr_xlz {x z : GL (Fin (m + m)) K} {X Y : Matrix (Fin m) (Fin m) K} (l : GL (Fin m) K)
    (hx : rr K m (x : Matrix (Fin (m + m)) (Fin (m + m)) K) = fromBlocks 1 X 0 1)
    (hz : rr K m (z : Matrix (Fin (m + m)) (Fin (m + m)) K) = fromBlocks 1 0 Y 1) :
    rr K m ((x * levElt σ m l * z : GL (Fin (m + m)) K) : Matrix (Fin (m + m)) (Fin (m + m)) K) =
      xLz X (l : Matrix (Fin m) (Fin m) K)
        (Jm K m * adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * Jm K m) Y := by
  rw [Units.val_mul, Units.val_mul, map_mul, map_mul, hx, hz, rr_levElt]
  rfl

theorem rr_inv_radU {u : GL (Fin (m + m)) K} {U : Matrix (Fin m) (Fin m) K}
    (hu : rr K m (u : Matrix (Fin (m + m)) (Fin (m + m)) K) = fromBlocks 1 U 0 1) :
    rr K m ((u⁻¹ : GL (Fin (m + m)) K) : Matrix (Fin (m + m)) (Fin (m + m)) K) =
      fromBlocks 1 (-U) 0 1 := by
  have h1 : rr K m ((u⁻¹ : GL (Fin (m + m)) K) : Matrix (Fin (m + m)) (Fin (m + m)) K) *
      rr K m (u : Matrix (Fin (m + m)) (Fin (m + m)) K) = 1 := by
    rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  have h2 : fromBlocks 1 U 0 1 * (fromBlocks 1 (-U) 0 1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K)
      = 1 := by simp [fromBlocks_multiply]
  calc _ = rr K m ((u⁻¹ : GL (Fin (m + m)) K) : Matrix (Fin (m + m)) (Fin (m + m)) K) *
        (rr K m (u : Matrix (Fin (m + m)) (Fin (m + m)) K) * fromBlocks 1 (-U) 0 1) := by
          rw [hu, h2, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]

/-- the lower-right Levi block and its inverse -/
theorem levD_mul (l : GL (Fin m) K) :
    (Jm K m * adjM σ (l : Matrix (Fin m) (Fin m) K) * Jm K m) *
      (Jm K m * adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * Jm K m) = 1 ∧
    (Jm K m * adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * Jm K m) *
      (Jm K m * adjM σ (l : Matrix (Fin m) (Fin m) K) * Jm K m) = 1 := by
  obtain ⟨h1, h2⟩ := levBlk_mul σ m l
  have e1 : toBlocks₂₂ (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K) = 1 := by
    rw [← Matrix.fromBlocks_one, Matrix.toBlocks_fromBlocks₂₂]
  constructor
  · have := congrArg toBlocks₂₂ h2
    simpa [levBlk, levBlkInv, fromBlocks_multiply, e1] using this
  · have := congrArg toBlocks₂₂ h1
    simpa [levBlk, levBlkInv, fromBlocks_multiply, e1] using this

/-- re-apply `ldu_even` to an element whose block matrix is in `xLz` form with invertible corner -/
theorem ldu_reapply (hσ : ∀ x, σ (σ x) = x) {g' : GL (Fin (m + m)) K} (hg' : g' ∈ SUn σ (m + m))
    {X1 P1 Q1 Y1 : Matrix (Fin m) (Fin m) K}
    (h : rr K m (g' : Matrix (Fin (m + m)) (Fin (m + m)) K) = xLz X1 P1 Q1 Y1) (hQ : IsUnit Q1) :
    ∃ x' ∈ radU σ m, ∃ z' ∈ radV σ m, ∃ l' : GL (Fin m) K,
      g' = x' * levElt σ m l' * z' ∧ rr K m (x' : Matrix (Fin (m + m)) (Fin (m + m)) K) =
        fromBlocks 1 X1 0 1 ∧
      rr K m (z' : Matrix (Fin (m + m)) (Fin (m + m)) K) = fromBlocks 1 0 Y1 1 ∧
      (l' : Matrix (Fin m) (Fin m) K) = P1 := by
  have hD : IsUnit (toBlocks₂₂ (rr K m (g' : Matrix (Fin (m + m)) (Fin (m + m)) K))) := by
    rw [h, xLz_eq]; simpa using hQ
  obtain ⟨x', hxm, z', hzm, l', hl', -⟩ := ldu_even hσ g' hg' hD
  obtain ⟨X', hX', hxX'⟩ : ∃ X' : Matrix (Fin m) (Fin m) K, _ ∧
      rr K m (x' : Matrix (Fin (m + m)) (Fin (m + m)) K) = fromBlocks 1 X' 0 1 := id hxm
  obtain ⟨Y', hY', hzY'⟩ : ∃ Y' : Matrix (Fin m) (Fin m) K, _ ∧
      rr K m (z' : Matrix (Fin (m + m)) (Fin (m + m)) K) = fromBlocks 1 0 Y' 1 := id hzm
  have h3 : rr K m (g' : Matrix (Fin (m + m)) (Fin (m + m)) K) =
      xLz X' (l' : Matrix (Fin m) (Fin m) K)
        (Jm K m * adjM σ ((l'⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * Jm K m) Y' := by
    rw [hl']; exact rr_xlz l' hxX' hzY'
  rw [h] at h3
  obtain ⟨e1, e2, e3, e4⟩ := xLz_unique hQ h3
  exact ⟨x', hxm, z', hzm, l', hl', by rw [hxX', e1], by rw [hzY', e4], e2.symm⟩

/-- **Conjugation by `radU`**. -/
theorem conjU_even (hσ : ∀ x, σ (σ x) = x) {x z u : GL (Fin (m + m)) K}
    {X Y U E : Matrix (Fin m) (Fin m) K} (l : GL (Fin m) K)
    (hx : rr K m (x : Matrix (Fin (m + m)) (Fin (m + m)) K) = fromBlocks 1 X 0 1)
    (hz : rr K m (z : Matrix (Fin (m + m)) (Fin (m + m)) K) = fromBlocks 1 0 Y 1)
    (hu : rr K m (u : Matrix (Fin (m + m)) (Fin (m + m)) K) = fromBlocks 1 U 0 1)
    (huS : u ∈ SUn σ (m + m))
    (hg : x * levElt σ m l * z ∈ SUn σ (m + m))
    (hE : (1 - Y * U) * E = 1) (hE' : E * (1 - Y * U) = 1) :
    ∃ x' ∈ radU σ m, ∃ z' ∈ radV σ m, ∃ l' : GL (Fin m) K,
      u * (x * levElt σ m l * z) * u⁻¹ = x' * levElt σ m l' * z' ∧
      rr K m (x' : Matrix (Fin (m + m)) (Fin (m + m)) K) = fromBlocks 1
        (X + U - (l : Matrix (Fin m) (Fin m) K) * U * E *
          (Jm K m * adjM σ (l : Matrix (Fin m) (Fin m) K) * Jm K m)) 0 1 ∧
      rr K m (z' : Matrix (Fin (m + m)) (Fin (m + m)) K) = fromBlocks 1 0 (E * Y) 1 ∧
      (l' : Matrix (Fin m) (Fin m) K) = (l : Matrix (Fin m) (Fin m) K) * (1 + U * E * Y) := by
  set g := x * levElt σ m l * z with hgdef
  have hg' : u * g * u⁻¹ ∈ SUn σ (m + m) :=
    (SUn σ (m + m)).mul_mem ((SUn σ (m + m)).mul_mem huS hg) ((SUn σ (m + m)).inv_mem huS)
  obtain ⟨hDD', hDD⟩ := levD_mul (σ := σ) l
  have hblk := conjU_blk X U (l : Matrix (Fin m) (Fin m) K)
    (Jm K m * adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * Jm K m)
    (Jm K m * adjM σ (l : Matrix (Fin m) (Fin m) K) * Jm K m) Y E hDD' hE hE'
  have hrr : rr K m ((u * g * u⁻¹ : GL (Fin (m + m)) K) : Matrix (Fin (m + m)) (Fin (m + m)) K) =
      xLz (X + U - (l : Matrix (Fin m) (Fin m) K) * U * E *
          (Jm K m * adjM σ (l : Matrix (Fin m) (Fin m) K) * Jm K m))
        ((l : Matrix (Fin m) (Fin m) K) * (1 + U * E * Y))
        ((Jm K m * adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * Jm K m) *
          (1 - Y * U)) (E * Y) := by
    rw [Units.val_mul, Units.val_mul, map_mul, map_mul, hu, rr_inv_radU hu, hgdef,
      rr_xlz l hx hz, ← hblk]
  have hDu : IsUnit ((Jm K m * adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * Jm K m) *
      (1 - Y * U)) := by
    refine IsUnit.mul ⟨⟨_, _, hDD, hDD'⟩, rfl⟩ ⟨⟨_, E, hE, hE'⟩, rfl⟩
  obtain ⟨x', hxm, z', hzm, l', hl', hx', hz', hl''⟩ := ldu_reapply hσ hg' hrr hDu
  exact ⟨x', hxm, z', hzm, l', hl', hx', hz', hl''⟩

/-- **Conjugation by `radV`**. -/
theorem conjW_even (hσ : ∀ x, σ (σ x) = x) {x z w : GL (Fin (m + m)) K}
    {X Y V E : Matrix (Fin m) (Fin m) K} (l : GL (Fin m) K)
    (hx : rr K m (x : Matrix (Fin (m + m)) (Fin (m + m)) K) = fromBlocks 1 X 0 1)
    (hz : rr K m (z : Matrix (Fin (m + m)) (Fin (m + m)) K) = fromBlocks 1 0 Y 1)
    (hw : rr K m (w : Matrix (Fin (m + m)) (Fin (m + m)) K) = fromBlocks 1 0 V 1)
    (hwS : w ∈ SUn σ (m + m))
    (hg : x * levElt σ m l * z ∈ SUn σ (m + m))
    (hE : (1 + V * X) * E = 1) (hE' : E * (1 + V * X) = 1) :
    ∃ x' ∈ radU σ m, ∃ z' ∈ radV σ m, ∃ l' : GL (Fin m) K,
      w * (x * levElt σ m l * z) * w⁻¹ = x' * levElt σ m l' * z' ∧
      rr K m (x' : Matrix (Fin (m + m)) (Fin (m + m)) K) = fromBlocks 1 (X * E) 0 1 ∧
      rr K m (z' : Matrix (Fin (m + m)) (Fin (m + m)) K) = fromBlocks 1 0
        ((Jm K m * adjM σ (l : Matrix (Fin m) (Fin m) K) * Jm K m) * (E * (V * (l : Matrix (Fin m) (Fin m) K))) + Y - V) 1 ∧
      (l' : Matrix (Fin m) (Fin m) K) = (1 - X * E * V) * (l : Matrix (Fin m) (Fin m) K) := by
  set g := x * levElt σ m l * z with hgdef
  have hg' : w * g * w⁻¹ ∈ SUn σ (m + m) :=
    (SUn σ (m + m)).mul_mem ((SUn σ (m + m)).mul_mem hwS hg) ((SUn σ (m + m)).inv_mem hwS)
  obtain ⟨hDD', hDD⟩ := levD_mul (σ := σ) l
  have hwi : rr K m ((w⁻¹ : GL (Fin (m + m)) K) : Matrix (Fin (m + m)) (Fin (m + m)) K) =
      fromBlocks 1 0 (-V) 1 := by
    have h1 : rr K m ((w⁻¹ : GL (Fin (m + m)) K) : Matrix (Fin (m + m)) (Fin (m + m)) K) *
        rr K m (w : Matrix (Fin (m + m)) (Fin (m + m)) K) = 1 := by
      rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
    have h2 : fromBlocks 1 0 V 1 * (fromBlocks 1 0 (-V) 1 :
        Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K) = 1 := by simp [fromBlocks_multiply]
    calc _ = rr K m ((w⁻¹ : GL (Fin (m + m)) K) : Matrix (Fin (m + m)) (Fin (m + m)) K) *
          (rr K m (w : Matrix (Fin (m + m)) (Fin (m + m)) K) * fromBlocks 1 0 (-V) 1) := by
            rw [hw, h2, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  have hblk := conjW_blk X V (l : Matrix (Fin m) (Fin m) K)
    (Jm K m * adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * Jm K m)
    (Jm K m * adjM σ (l : Matrix (Fin m) (Fin m) K) * Jm K m) Y E hDD' hDD hE hE'
  have hrr : rr K m ((w * g * w⁻¹ : GL (Fin (m + m)) K) : Matrix (Fin (m + m)) (Fin (m + m)) K) =
      xLz (X * E) ((1 - X * E * V) * (l : Matrix (Fin m) (Fin m) K))
        ((1 + V * X) * (Jm K m * adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * Jm K m))
        ((Jm K m * adjM σ (l : Matrix (Fin m) (Fin m) K) * Jm K m) * (E * (V * (l : Matrix (Fin m) (Fin m) K))) + Y - V) := by
    rw [Units.val_mul, Units.val_mul, map_mul, map_mul, hw, hwi, hgdef,
      rr_xlz l hx hz, ← hblk]
  have hDu : IsUnit ((1 + V * X) *
      (Jm K m * adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * Jm K m)) := by
    refine IsUnit.mul ⟨⟨_, E, hE, hE'⟩, rfl⟩ ⟨⟨_, _, hDD, hDD'⟩, rfl⟩
  obtain ⟨x', hxm, z', hzm, l', hl', hx', hz', hl''⟩ := ldu_reapply hσ hg' hrr hDu
  exact ⟨x', hxm, z', hzm, l', hl', hx', hz', hl''⟩

end CFSG.LeanEval.Ore.SUn.Small2
