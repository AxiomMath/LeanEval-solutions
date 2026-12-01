module

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfLink
public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfWitData
public import LeanEval.Ore.Lie.TwistedE6.G.ThreeSrc
public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfFinal
public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfWitA1
public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfWitA2
public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfWitA3
public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfWitB1
public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfWitB2
public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfWitB3

/-!
# ²E₆(3), node 1: the source elements `Node1Pi (srcC1A, srcC3A α)`, `Node1Pi (srcC1B, srcC3B α)` as words (T3-F)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ThreeFpf

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.Minuscule CFSG.LieType.CurtisTits CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.RootSystem CFSG.ClassicalInvolution.ModelFacts CFSG.LieType.Universal
  MinData.Valid CFSG.LeanEval.Ore.TwistedE6Core CFSG.LeanEval.Ore.ThreeFpf.F9
open scoped MatrixGroups

variable {k : Type} [Field k] [Finite k] {θ : k →+* k} (E : Emb k) (hFr : ∀ c, θ c = c ^ 3)

/-- the `F₉`-matrix of a ψ-letter -/
@[expose] def elemF9 (l : ℕ × F9) : Matrix (Fin 3) (Fin 3) F9 :=
  if l.1 = 0 then 1 + Matrix.single 0 1 l.2
  else if l.1 = 6 then 1 + Matrix.single 1 0 l.2
  else if l.1 = 2 then 1 + Matrix.single 1 2 l.2
  else if l.1 = 10 then 1 + Matrix.single 2 1 l.2 else 1

theorem coe_elem3 (l : ℕ × F9) :
    ((elem3 E l : SL(3, k)) : Matrix (Fin 3) (Fin 3) k) = E.phi.mapMatrix (elemF9 l) := by
  unfold elem3 elemF9
  split_ifs <;>
    (ext a b; fin_cases a <;> fin_cases b <;>
      simp [coe_tv, Matrix.single_apply, RingHom.mapMatrix_apply, Matrix.one_apply])

theorem coe_prod3 : ∀ (w : List (ℕ × F9)),
    (((w.map (elem3 E)).prod : SL(3, k)) : Matrix (Fin 3) (Fin 3) k) =
      E.phi.mapMatrix ((w.map elemF9).prod)
  | [] => by simp
  | l :: w => by
    simp only [List.map_cons, List.prod_cons, Matrix.SpecialLinearGroup.coe_mul, map_mul]
    rw [coe_elem3, coe_prod3 w]

@[expose] def srcW2A : List (ℕ × F9) := srcWordA.take 3
@[expose] def srcW3A : List (ℕ × F9) := srcWordA.drop 3
@[expose] def srcW2B : List (ℕ × F9) := srcWordB.take 4
@[expose] def srcW3B : List (ℕ × F9) := srcWordB.drop 4

theorem srcWordA_split : srcWordA = srcW2A ++ srcW3A := (List.take_append_drop 3 srcWordA).symm
theorem srcWordB_split : srcWordB = srcW2B ++ srcW3B := (List.take_append_drop 4 srcWordB).symm

/-- the companion matrix over `F₉` -/
@[expose] def comp9 (m : F9) : Matrix (Fin 3) (Fin 3) F9 := !![0, 0, 1; 1, 0, -m; 0, 1, 0]

theorem w3A_prod : (srcW3A.map elemF9).prod = comp9 ⟨0, 1⟩ := by decide +kernel
theorem w3B_prod : (srcW3B.map elemF9).prod = comp9 ⟨2, 1⟩ := by decide +kernel

theorem srcComp_coe (m : F9) (m' : k) (hm : E.phi m = m') :
    ((srcComp (0 : k) m' : SL(3, k)) : Matrix (Fin 3) (Fin 3) k) = E.phi.mapMatrix (comp9 m) := by
  subst hm
  unfold srcComp comp9
  ext a b
  fin_cases a <;> fin_cases b <;> simp [RingHom.mapMatrix_apply]

theorem srcC3A_eq {α : k} (hα : E.phi ⟨2, 1⟩ = α) :
    srcC3A α = (srcW3A.map (elem3 E)).prod := by
  apply Subtype.ext
  rw [coe_prod3, w3A_prod, srcC3A]
  refine srcComp_coe E ⟨0, 1⟩ _ ?_
  rw [← hα, ← map_one E.phi, ← map_add]
  exact congrArg E.phi (by decide)

theorem srcC3B_eq {α : k} (hα : E.phi ⟨2, 1⟩ = α) :
    srcC3B α = (srcW3B.map (elem3 E)).prod := by
  apply Subtype.ext
  rw [coe_prod3, w3B_prod, srcC3B]
  exact srcComp_coe E ⟨2, 1⟩ _ hα

/-- the `F₉`-matrix of an `α₂`-letter -/
@[expose] def elem2F9 (l : ℕ × F9) : Matrix (Fin 2) (Fin 2) F9 :=
  if l.1 = 1 then !![1, l.2; 0, 1] else if l.1 = 8 then !![1, 0; l.2, 1] else 1

/-- `SL₂(Apar θ j3) → SL₂(k)` -/
@[expose] def mapA : SL(2, Apar θ j3) →* SL(2, k) :=
  (Matrix.SpecialLinearGroup.map (fixedFieldE6 θ).subtype : SL(2, fixedFieldE6 θ) →* SL(2, k))

theorem mapA_u (a : Apar θ j3) : mapA (uSL a) = slUpper k (show fixedFieldE6 θ from a : k) :=
  map_subtype_uSL (θ := θ) a

theorem mapA_v (a : Apar θ j3) : mapA (vSL a) = slLower k (show fixedFieldE6 θ from a : k) :=
  map_subtype_vSL' (θ := θ) a

theorem coe_mapA (g : SL(2, Apar θ j3)) : (mapA g : SL(2, k)).1 =
    (fixedFieldE6 θ).subtype.mapMatrix (g.1 : Matrix (Fin 2) (Fin 2) (fixedFieldE6 θ)) :=
  Matrix.SpecialLinearGroup.map_apply_coe _ g

theorem map_elem2 {l : ℕ × F9} (h : (l.1 = 1 ∨ l.1 = 8) ∧ l.2.b = 0) :
    (mapA (elem2 E hFr l) : SL(2, k)).1 = E.phi.mapMatrix (elem2F9 l) := by
  obtain ⟨j, c⟩ := l
  obtain ⟨hj, hb⟩ := h
  simp only at hj hb
  unfold elem2 elem2F9
  rw [dif_pos hb]
  rcases hj with rfl | rfl
  · simp only [if_true]
    rw [mapA_u]
    ext x y
    fin_cases x <;> fin_cases y <;> simp [slUpper, RingHom.mapMatrix_apply, fpt]
  · simp only [show ((8 : ℕ) = 1) = False from by decide, if_false, if_true]
    rw [mapA_v]
    ext x y
    fin_cases x <;> fin_cases y <;> simp [slLower, RingHom.mapMatrix_apply, fpt]

theorem map_prod2 : ∀ (w : List (ℕ × F9)), (∀ l ∈ w, (l.1 = 1 ∨ l.1 = 8) ∧ l.2.b = 0) →
    (mapA ((w.map (elem2 E hFr)).prod) : SL(2, k)).1 = E.phi.mapMatrix ((w.map elem2F9).prod)
  | [], _ => by simp
  | l :: w, hw => by
    have h1 := map_elem2 E hFr (hw l (by simp))
    have h2 := map_prod2 w (fun l' hl' => hw l' (by simp [hl']))
    simp only [List.map_cons, List.prod_cons, map_mul, Matrix.SpecialLinearGroup.coe_mul] at h1 h2 ⊢
    rw [h1, h2]

theorem sl2_ext (c1 P : SL(2, Apar θ j3)) (h : (mapA c1 : SL(2, k)).1 = (mapA P : SL(2, k)).1) :
    c1 = P := by
  apply Subtype.ext
  ext i j
  have := congrFun (congrFun h i) j
  exact Subtype.ext this

theorem w2A_prod : (srcW2A.map elem2F9).prod = !![0, 1; ⟨2, 0⟩, 1] := by decide +kernel
theorem w2B_prod : (srcW2B.map elem2F9).prod = !![0, 1; ⟨2, 0⟩, 0] := by decide +kernel

theorem phi_two : E.phi ⟨2, 0⟩ = -1 := by
  have h : E.phi (⟨2, 0⟩ + 1) = E.phi 0 := congrArg E.phi (by decide)
  rw [map_add, map_one, map_zero] at h
  linear_combination h

theorem srcC1A_eq : (srcC1A : SL(2, Apar θ j3)) = (srcW2A.map (elem2 E hFr)).prod := by
  apply sl2_ext
  rw [map_prod2 E hFr _ (by decide), w2A_prod]
  have hL : (mapA (srcC1A : SL(2, Apar θ j3)) : SL(2, k)).1 = !![(0 : k), 1; -1, 1] := by
    ext x y
    fin_cases x <;> fin_cases y <;> rfl
  rw [hL]
  ext x y
  fin_cases x <;> fin_cases y <;> simp [RingHom.mapMatrix_apply, phi_two E]

theorem srcC1B_eq : (srcC1B : SL(2, Apar θ j3)) = (srcW2B.map (elem2 E hFr)).prod := by
  apply sl2_ext
  rw [map_prod2 E hFr _ (by decide), w2B_prod]
  have hL : (mapA (srcC1B : SL(2, Apar θ j3)) : SL(2, k)).1 = !![(0 : k), 1; -1, 0] := by
    ext x y
    fin_cases x <;> fin_cases y <;> rfl
  rw [hL]
  ext x y
  fin_cases x <;> fin_cases y <;> simp [RingHom.mapMatrix_apply, phi_two E]

theorem node1Pi_srcA (hθ : ∀ c, θ (θ c) = c) {α : k} (hα : E.phi ⟨2, 1⟩ = α) :
    Node1Pi hθ (srcC1A, srcC3A α) = gw E hFr srcWordA := by
  rw [srcWordA_split]
  exact node1Pi_eq_gw E hFr hθ _ _ srcW2A srcW3A (by decide +kernel) (by decide +kernel)
    (srcC1A_eq E hFr) (srcC3A_eq E hα)

theorem node1Pi_srcB (hθ : ∀ c, θ (θ c) = c) {α : k} (hα : E.phi ⟨2, 1⟩ = α) :
    Node1Pi hθ (srcC1B, srcC3B α) = gw E hFr srcWordB := by
  rw [srcWordB_split]
  exact node1Pi_eq_gw E hFr hθ _ _ srcW2B srcW3B (by decide +kernel) (by decide +kernel)
    (srcC1B_eq E hFr) (srcC3B_eq E hα)

/-- **fpf of source A.** -/
theorem fpf_srcA (hθ : ∀ c, θ (θ c) = c) :
    ∀ z ∈ NegRadN k θ (nf 1) 1, gw E hFr srcWordA * z = z * gw E hFr srcWordA → z = 1 :=
  fpf_neg_of_tabs E hFr hθ srcWordA srcA_good wA1 wA2 wA3 tabA_A1 tabB_A1 wA1_okS
    tabA_A2 tabB_A2 wA2_okS tabA_A3 tabB_A3 wA3_okS

/-- **fpf of source B.** -/
theorem fpf_srcB (hθ : ∀ c, θ (θ c) = c) :
    ∀ z ∈ NegRadN k θ (nf 1) 1, gw E hFr srcWordB * z = z * gw E hFr srcWordB → z = 1 :=
  fpf_neg_of_tabs E hFr hθ srcWordB srcB_good wB1 wB2 wB3 tabA_B1 tabB_B1 wB1_okS
    tabA_B2 tabB_B2 wB2_okS tabA_B3 tabB_B3 wB3_okS

end CFSG.LeanEval.Ore.ThreeFpf

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LeanEval.Ore.ThreeFpf CFSG.LieType.Steinberg.TwistedE6

variable {k : Type} [Field k] [Finite k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

/-- **fpf of source A.** -/
theorem three_fpf_A_proof (hk : Nat.card k = 3 ^ 2) (hFr : ∀ c, θ c = c ^ 3) (α : k)
    (hα : α ^ 2 = α + 1) :
    ∀ z ∈ NegRadN k θ (nf 1) 1,
      Node1Pi hθ (srcC1A, srcC3A α) * z = z * Node1Pi hθ (srcC1A, srcC3A α) → z = 1 := by
  obtain ⟨E, hE⟩ := exists_emb_of_alpha (k := k) (by simpa using hk) hα
  rw [node1Pi_srcA E hFr hθ hE]
  exact fpf_srcA E hFr hθ

/-- **fpf of source B.** -/
theorem three_fpf_B_proof (hk : Nat.card k = 3 ^ 2) (hFr : ∀ c, θ c = c ^ 3) (α : k)
    (hα : α ^ 2 = α + 1) :
    ∀ z ∈ NegRadN k θ (nf 1) 1,
      Node1Pi hθ (srcC1B, srcC3B α) * z = z * Node1Pi hθ (srcC1B, srcC3B α) → z = 1 := by
  obtain ⟨E, hE⟩ := exists_emb_of_alpha (k := k) (by simpa using hk) hα
  rw [node1Pi_srcB E hFr hθ hE]
  exact fpf_srcB E hFr hθ

end CFSG.LeanEval.Ore.TwistedE6Core
