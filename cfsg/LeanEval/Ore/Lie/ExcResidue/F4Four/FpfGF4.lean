module

public import LeanEval.Ore.Lie.ExcResidue.F4Four.FpfElt
public import LeanEval.Ore.Lie.ExcResidue.Q4Map
public import LeanEval.Ore.Lie.ExcResidue.MatCover.GF4

/-!
# F4(4): fixed-point-freeness certificates over `GF4`, transported to every `K` with `|K| = 4`
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue.F4Four

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore
  CFSG.LeanEval.Ore.ExcSmall CFSG.LeanEval.Ore.ExcResidue.Q2Bit CFSG.LeanEval.Ore.ExcResidue.F4Three
  CFSG.LeanEval.Ore.ExcResidue

section map

variable {τ : Tag} {K₁ K₂ : Type} [Field K₁] [Field K₂] (f : K₁ →+* K₂)

theorem stepMatK_map (L : List (Fin τ.rank → ℤ)) (δ : Fin τ.rank → ℤ) (c : K₁) :
    stepMatK τ K₂ L δ (f c) = (stepMatK τ K₁ L δ c).map f := by
  ext i j
  simp only [stepMatK, Matrix.of_apply, Matrix.map_apply, map_add, map_one, map_zero,
    apply_ite f, map_list_sum, List.map_map, Function.comp_def, map_mul, map_intCast, map_pow]

theorem prodMatK_map (L : List (Fin τ.rank → ℤ)) (ds : List ((Fin τ.rank → ℤ) × K₁)) :
    prodMatK τ K₂ L (ds.map fun p => (p.1, f p.2)) = (prodMatK τ K₁ L ds).map f := by
  induction ds with
  | nil =>
    simp only [prodMatK, List.map_nil, List.prod_nil]
    exact (Matrix.map_one f (map_zero f) (map_one f)).symm
  | cons p ds ih =>
    simp only [prodMatK, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih, stepMatK_map, Matrix.map_mul]

end map

instance charP_GF4 : CharP GF4 2 := CharTwo.of_one_ne_zero_of_two_eq_zero (by decide) (by decide)

/-- `ω` as a unit of `GF4`. -/
@[expose] def wG : GF4ˣ := Units.mk0 GF4.w (by decide)

section transport

variable {K : Type} [Field K] [Finite K] [CharP K 2]

theorem eltMat_map {τ : Tag} {K₁ K₂ : Type} [Field K₁] [Field K₂] [CharP K₁ 2] [CharP K₂ 2]
    (f : K₁ →+* K₂) (L : List (Fin τ.rank → ℤ)) (ds : List ((Fin τ.rank → ℤ) × K₁))
    (i : Fin τ.rank) (v : K₁ˣ) :
    eltMat τ K₂ L (ds.map fun p => (p.1, f p.2)) i (Units.map f.toMonoidHom v) =
      (eltMat τ K₁ L ds i v).map f := by
  unfold eltMat
  rw [prodMatK_map, Matrix.map_mul, Matrix.diagonal_map (map_zero f)]
  congr 1
  congr 1
  funext j
  simp [map_zpow]

theorem dsElt_map (e : GF4 →+* K) (l3 : List (Fin 3 × Fin 3 × GF4)) (l2 : List (Fin 2 × Fin 2 × GF4)) :
    dsElt (mapWord e l3) (mapWord e l2) = (dsElt l3 l2).map fun p => (p.1, e p.2) := by
  simp only [dsElt, rootWord_mapWord, List.map_append]

/-- **Fixed-point-freeness of a source from `GF4` layer certificates.** -/
theorem fpf_src_gf4 (e : GF4 ≃+* K) (l3 : List (Fin 3 × Fin 3 × GF4)) (l2 : List (Fin 2 × Fin 2 × GF4))
    (hl3 : ∀ p ∈ l3, p.1 ≠ p.2.1) (hl2 : ∀ p ∈ l2, p.1 ≠ p.2.1) (n : ℕ)
    (certR : ∀ d : ℤ, 1 ≤ d → d ≤ 4 → ∃ L : List (Fin Tag.F4.rank → ℤ), L.Nodup ∧
      (∀ α, (IsRoot Tag.F4 α ∧ α nd4 = d) ↔ α ∈ L) ∧
      ∃ Lft : Matrix (Fin L.length) (Fin L.length) GF4,
        Lft * (eltMat Tag.F4 GF4 L (dsElt l3 l2) 2 (wG ^ n) - 1) = 1)
    (certO : ∀ d : ℤ, 1 ≤ d → d ≤ 4 → ∃ L : List (Fin Tag.F4.rank → ℤ), L.Nodup ∧
      (∀ α, (IsRoot Tag.F4 α ∧ α nd4 = -d) ↔ α ∈ L) ∧
      ∃ Lft : Matrix (Fin L.length) (Fin L.length) GF4,
        Lft * (eltMat Tag.F4 GF4 L (dsElt l3 l2) 2 (wG ^ n) - 1) = 1)
    (c : ModGL Tag.F4 K) (hc : c ∈ parabolicLevi Tag.F4 K J4)
    (hcv : c = pinnedWordC Tag.F4 K (dsElt (mapWord (e : GF4 →+* K) l3) (mapWord (e : GF4 →+* K) l2)) *
      torusElt Tag.F4 K 2 (Units.map (e : GF4 →+* K).toMonoidHom (wG ^ n))) :
    (∀ y ∈ parabolicRadical Tag.F4 K J4, c * y = y * c → y = 1) ∧
    (∀ y ∈ oppRadical Tag.F4 K J4, c * y = y * c → y = 1) := by
  have hl3' : ∀ p ∈ mapWord (e : GF4 →+* K) l3, p.1 ≠ p.2.1 := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact hl3 q hq
  have hl2' : ∀ p ∈ mapWord (e : GF4 →+* K) l2, p.1 ≠ p.2.1 := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact hl2 q hq
  have key : ∀ (L : List (Fin Tag.F4.rank → ℤ)) (Lft : Matrix (Fin L.length) (Fin L.length) GF4),
      Lft * (eltMat Tag.F4 GF4 L (dsElt l3 l2) 2 (wG ^ n) - 1) = 1 →
      Lft.map (e : GF4 →+* K) * (eltMat Tag.F4 K L (dsElt (mapWord (e : GF4 →+* K) l3)
        (mapWord (e : GF4 →+* K) l2)) 2 (Units.map (e : GF4 →+* K).toMonoidHom (wG ^ n)) - 1) = 1 := by
    intro L Lft h
    rw [dsElt_map, eltMat_map]
    have h1 := congrArg (fun M : Matrix (Fin L.length) (Fin L.length) GF4 => M.map (e : GF4 →+* K)) h
    rw [Matrix.map_mul, Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _)] at h1
    exact h1
  refine fpf_elt_layers (K := K) c hc _ _ hl3' hl2' _ hcv ?_ ?_
  · intro d hd1 hd4
    obtain ⟨L, hnd, hLay, Lft, hLft⟩ := certR d hd1 hd4
    exact ⟨L, hnd, hLay, Lft.map _, key L Lft hLft⟩
  · intro d hd1 hd4
    obtain ⟨L, hnd, hLay, Lft, hLft⟩ := certO d hd1 hd4
    exact ⟨L, hnd, hLay, Lft.map _, key L Lft hLft⟩

end transport

end CFSG.LeanEval.Ore.ExcResidue.F4Four
