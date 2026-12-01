module

public import LeanEval.Ore.Lie.PSU.RankGauss.Defs
public import LeanEval.Ore.Lie.TwistedE6.G.SU6Gram

/-!
# Bridge: `SU6 θ` (twisted-`E₆` side) and `SUn σ 6` (PSU RankGauss side), characteristic 2

Both are the special unitary group of the antidiagonal Hermitian form on `k⁶`, one as a subgroup of
`SL(6, k)` (fixed points of the graph automorphism `tau θ`), the other as a subgroup of
`GL (Fin 6) k`.  `su6EquivSUn` is the isomorphism induced by `SL → GL`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore

open Matrix CFSG.LeanEval.Ore.SUn CFSG.LeanEval.Ore.TwistedE6Core
open scoped MatrixGroups

variable {k : Type} [Field k] {θ : k →+* k}

theorem Jn6_eq_Gc : (Jn 6 : Matrix (Fin 6) (Fin 6) k) = Gc k := by
  ext a b
  simp only [Jn, Gc, Matrix.of_apply]
  split_ifs <;> first | rfl | omega

/-- `g ∈ SU6 θ` iff its image in `GL₆` lies in `SUn θ 6` -/
theorem mem_SU6_iff_SUn (h2 : (2 : k) = 0) (g : SL(6, k)) :
    g ∈ SU6 θ ↔ Matrix.SpecialLinearGroup.toGL g ∈ SUn θ 6 := by
  rw [mem_SU6_iff h2]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · show adjN θ ((Matrix.SpecialLinearGroup.toGL g : GL (Fin 6) k) : Matrix (Fin 6) (Fin 6) k) * Jn 6 *
        ((Matrix.SpecialLinearGroup.toGL g : GL (Fin 6) k) : Matrix (Fin 6) (Fin 6) k) = Jn 6
      rw [Jn6_eq_Gc]; exact h
    · show ((Matrix.SpecialLinearGroup.toGL g : GL (Fin 6) k) : Matrix (Fin 6) (Fin 6) k).det = 1
      exact g.2
  · intro h
    have := h.1
    change adjN θ ((Matrix.SpecialLinearGroup.toGL g : GL (Fin 6) k) : Matrix (Fin 6) (Fin 6) k) * Jn 6 *
        ((Matrix.SpecialLinearGroup.toGL g : GL (Fin 6) k) : Matrix (Fin 6) (Fin 6) k) = Jn 6 at this
    rw [Jn6_eq_Gc] at this; exact this

/-- the embedding `SU6 θ →* SUn θ 6` -/
@[expose] def su6ToSUn (h2 : (2 : k) = 0) : SU6 θ →* SUn θ 6 :=
  ((Matrix.SpecialLinearGroup.toGL).comp (SU6 θ).subtype).codRestrict (SUn θ 6) fun g =>
    (mem_SU6_iff_SUn h2 (g : SL(6, k))).1 g.2

theorem su6ToSUn_injective (h2 : (2 : k) = 0) : Function.Injective (su6ToSUn (θ := θ) h2) := by
  intro g g' h
  have h1 : Matrix.SpecialLinearGroup.toGL (g : SL(6, k)) = Matrix.SpecialLinearGroup.toGL (g' : SL(6, k)) :=
    congrArg Subtype.val h
  exact Subtype.ext (Matrix.SpecialLinearGroup.toGL_injective h1)

theorem su6ToSUn_surjective (h2 : (2 : k) = 0) : Function.Surjective (su6ToSUn (θ := θ) h2) := by
  rintro ⟨A, hA⟩
  have hdet : (A : Matrix (Fin 6) (Fin 6) k).det = 1 := hA.2
  let g : SL(6, k) := ⟨(A : Matrix (Fin 6) (Fin 6) k), hdet⟩
  have hgA : Matrix.SpecialLinearGroup.toGL g = A := Units.ext rfl
  have hg : g ∈ SU6 θ := (mem_SU6_iff_SUn h2 g).2 (by rw [hgA]; exact hA)
  exact ⟨⟨g, hg⟩, Subtype.ext hgA⟩

/-- **The bridge.** `SU6 θ ≃* SUn θ 6` in characteristic 2. -/
@[expose] def su6EquivSUn (h2 : (2 : k) = 0) : SU6 θ ≃* SUn θ 6 :=
  MulEquiv.ofBijective (su6ToSUn h2) ⟨su6ToSUn_injective h2, su6ToSUn_surjective h2⟩

theorem su6EquivSUn_val (h2 : (2 : k) = 0) (g : SU6 θ) :
    ((su6EquivSUn h2 g : SUn θ 6) : GL (Fin 6) k) = Matrix.SpecialLinearGroup.toGL (g : SL(6, k)) := rfl

theorem su6EquivSUn_val' (h2 : (2 : k) = 0) (g : SU6 θ) :
    (((su6EquivSUn h2 g : SUn θ 6) : GL (Fin 6) k) : Matrix (Fin 6) (Fin 6) k) =
      ((g : SL(6, k)) : Matrix (Fin 6) (Fin 6) k) := rfl

end CFSG.LeanEval.Ore
