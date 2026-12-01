module

public import LeanEval.Ore.Lie.ExcResidue.F4Four.FpfGF4

/-!
# F4(4): per-source certificate record and the layers of `F4 ∖ α₃`
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue.F4Four

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore
  CFSG.LeanEval.Ore.ExcSmall CFSG.LeanEval.Ore.ExcResidue.Q2Bit CFSG.LeanEval.Ore.ExcResidue
  CFSG.LieType.Chevalley.RootWalk

/-- code `0, 1, 2, ≥3 ↦ z, o, w, v` -/
@[expose] def codeG4 (n : ℕ) : GF4 :=
  match n with
  | 0 => GF4.z
  | 1 => GF4.o
  | 2 => GF4.w
  | _ => GF4.v

/-- matrix from base-4 row numerals (entry `j` of a row is digit `j`) -/
@[expose] def rowsMatG (n : ℕ) (rows : List ℕ) : Matrix (Fin n) (Fin n) GF4 :=
  Matrix.of fun i j => codeG4 ((rows.getD i 0 / 4 ^ (j : ℕ)) % 4)

theorem rootList_nodup (τ : Tag) : (rootList τ).Nodup := by
  unfold rootList
  refine List.Nodup.map_on (fun a ha b hb h => ?_) (List.nodup_range)
  exact rootCertificate_root_injOn (List.mem_range.1 ha) (List.mem_range.1 hb) h

theorem lay_nodup (τ : Tag) (nd : Fin τ.rank) (d : ℤ) : (lay τ nd d).Nodup :=
  (rootList_nodup τ).filter _

theorem lay_iff_F4 (d : ℤ) (α : Fin Tag.F4.rank → ℤ) :
    (IsRoot Tag.F4 α ∧ α nd4 = d) ↔ α ∈ lay Tag.F4 nd4 d := (mem_lay_iff).symm

/-- the certificate record of a source `(l3, l2, n)` over `GF4` -/
structure SrcCert (l3 : List (Fin 3 × Fin 3 × GF4)) (l2 : List (Fin 2 × Fin 2 × GF4)) (n : ℕ) : Prop where
  hl3 : ∀ p ∈ l3, p.1 ≠ p.2.1
  hl2 : ∀ p ∈ l2, p.1 ≠ p.2.1
  certR : ∀ d : ℤ, 1 ≤ d → d ≤ 4 → ∃ L : List (Fin Tag.F4.rank → ℤ), L.Nodup ∧
      (∀ α, (IsRoot Tag.F4 α ∧ α nd4 = d) ↔ α ∈ L) ∧
      ∃ Lft : Matrix (Fin L.length) (Fin L.length) GF4,
        Lft * (eltMat Tag.F4 GF4 L (dsElt l3 l2) 2 (wG ^ n) - 1) = 1
  certO : ∀ d : ℤ, 1 ≤ d → d ≤ 4 → ∃ L : List (Fin Tag.F4.rank → ℤ), L.Nodup ∧
      (∀ α, (IsRoot Tag.F4 α ∧ α nd4 = -d) ↔ α ∈ L) ∧
      ∃ Lft : Matrix (Fin L.length) (Fin L.length) GF4,
        Lft * (eltMat Tag.F4 GF4 L (dsElt l3 l2) 2 (wG ^ n) - 1) = 1

theorem SrcCert.fpf {l3 : List (Fin 3 × Fin 3 × GF4)} {l2 : List (Fin 2 × Fin 2 × GF4)} {n : ℕ}
    (C : SrcCert l3 l2 n) {K : Type} [Field K] [Finite K] [CharP K 2] (e : GF4 ≃+* K)
    (c : ModGL Tag.F4 K) (hc : c ∈ parabolicLevi Tag.F4 K J4)
    (hcv : c = pinnedWordC Tag.F4 K (dsElt (mapWord (e : GF4 →+* K) l3) (mapWord (e : GF4 →+* K) l2)) *
      torusElt Tag.F4 K 2 (Units.map (e : GF4 →+* K).toMonoidHom (wG ^ n))) :
    (∀ y ∈ parabolicRadical Tag.F4 K J4, c * y = y * c → y = 1) ∧
    (∀ y ∈ oppRadical Tag.F4 K J4, c * y = y * c → y = 1) :=
  fpf_src_gf4 e l3 l2 C.hl3 C.hl2 n C.certR C.certO c hc hcv

/-- **Fixed-point-freeness of the source `elt w ((e A₃, e A₂), n)`** from its `GF4` certificate, for
`w = e ω` and a Levi hom `π` with `TwoHomSpec` and `π zD = h_{α₃}(w)`. -/
theorem SrcCert.fpf_elt {l3 : List (Fin 3 × Fin 3 × GF4)} {l2 : List (Fin 2 × Fin 2 × GF4)} {n : ℕ}
    (C : SrcCert l3 l2 n) {K : Type} [Field K] [Finite K] [CharP K 2] (e : GF4 ≃+* K)
    (A3 : Matrix.SpecialLinearGroup (Fin 3) GF4) (A2 : Matrix.SpecialLinearGroup (Fin 2) GF4)
    (hA3 : twProdC GF4 2 l3 = A3) (hA2 : twProdC GF4 1 l2 = A2)
    {π : LSub (Units.map (e : GF4 →+* K).toMonoidHom wG) →* ModGL Tag.F4 K}
    (hπ : TwoHomSpec nodeF4A2 nodeF4A1
      (π.comp (incG1L (Units.map (e : GF4 →+* K).toMonoidHom wG))))
    (hz : π ⟨zD (Units.map (e : GF4 →+* K).toMonoidHom wG), Subgroup.subset_closure (Or.inr rfl)⟩ =
      torusElt Tag.F4 K 2 (Units.map (e : GF4 →+* K).toMonoidHom wG))
    (hπL : ∀ c, π c ∈ parabolicLevi Tag.F4 K J4) :
    (∀ y ∈ parabolicRadical Tag.F4 K J4,
      π ⟨elt (Units.map (e : GF4 →+* K).toMonoidHom wG)
          ((Matrix.SpecialLinearGroup.map (e : GF4 →+* K) A3,
            Matrix.SpecialLinearGroup.map (e : GF4 →+* K) A2), n),
        elt_mem _ _⟩ * y = y * π ⟨elt (Units.map (e : GF4 →+* K).toMonoidHom wG)
          ((Matrix.SpecialLinearGroup.map (e : GF4 →+* K) A3,
            Matrix.SpecialLinearGroup.map (e : GF4 →+* K) A2), n), elt_mem _ _⟩ → y = 1) ∧
    (∀ y ∈ oppRadical Tag.F4 K J4,
      π ⟨elt (Units.map (e : GF4 →+* K).toMonoidHom wG)
          ((Matrix.SpecialLinearGroup.map (e : GF4 →+* K) A3,
            Matrix.SpecialLinearGroup.map (e : GF4 →+* K) A2), n),
        elt_mem _ _⟩ * y = y * π ⟨elt (Units.map (e : GF4 →+* K).toMonoidHom wG)
          ((Matrix.SpecialLinearGroup.map (e : GF4 →+* K) A3,
            Matrix.SpecialLinearGroup.map (e : GF4 →+* K) A2), n), elt_mem _ _⟩ → y = 1) := by
  obtain ⟨ε₁, ε₂, π₁, π₂, h₁, h₂, hπ'⟩ := hπ
  have h3 : twProdC K 2 (mapWord (e : GF4 →+* K) l3) =
      Matrix.SpecialLinearGroup.map (e : GF4 →+* K) A3 := by
    rw [← hA3, map_twProdC]
  have h2 : twProdC K 1 (mapWord (e : GF4 →+* K) l2) =
      Matrix.SpecialLinearGroup.map (e : GF4 →+* K) A2 := by
    rw [← hA2, map_twProdC]
  have hl3' : ∀ p ∈ mapWord (e : GF4 →+* K) l3, p.1 ≠ p.2.1 := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact C.hl3 q hq
  have hl2' : ∀ p ∈ mapWord (e : GF4 →+* K) l2, p.1 ≠ p.2.1 := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact C.hl2 q hq
  have hpi := pi_elt _ h₁ h₂ hπ' hz (mapWord (e : GF4 →+* K) l3) (mapWord (e : GF4 →+* K) l2) hl3' hl2' n
  rw [h3, h2] at hpi
  have hmap : Units.map (e : GF4 →+* K).toMonoidHom wG ^ n =
      Units.map (e : GF4 →+* K).toMonoidHom (wG ^ n) := by simp
  rw [hmap] at hpi
  exact C.fpf e _ (hπL _) hpi

end CFSG.LeanEval.Ore.ExcResidue.F4Four
