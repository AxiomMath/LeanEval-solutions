module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.Accept
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Interface
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.Interface
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.TwoGen
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.perfect.Defs
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.perfect.Dense
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.perfect.Comm20
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.perfect.Assemble

/-! # Fixed-generator Key Theorem: the perfect (quasi-semisimple) case (NS12 §3.4)

`[Z,G] = 1`, `N = N'`, `N/Z ≅ Sⁿ` with `n ≥ 3` components.  Re-lift generation by conjugating
perturbations (NS12 Prop `prop5.1new`(ii), from Mann–Shalev `hM`), then solve `h ∈ N` with
`∏_{i<10} W(i)φ(i) = N` (NS12 Thm `comm20`, from T1 `hT1` and the Gowers trick). -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u

open KeyThm

/-- **Perfect case** of the fixed-generator Key Theorem.  Uniform in `G` (the constants depend only
on `m`); `hB` (bounded generation of simple groups, from the classification) is needed for the
diagonal-type maximal subgroups in the dense lift `dense_conj_gen`.

Proof: blocks `b` are perturbed by `a_b = pertA …` with `a'_b ∈ N^{km}` in the dense set `W(b)`
of `good_dense`/`dense_conj_gen` (re-lifting generation by conjugation, Prop `prop5.1new`(ii));
`comm20` (Gowers trick on the sets `W(b)φ(b)`) solves `∏_b ∏_j [a'_{bj}, x_{bj}] = h·val⁻¹`; the
value is computed by `prodFin_pert`. -/
theorem fcase_perfect (hM : MaxSubgroupGrowthASWeak.{u}) (hB : NikolovSegal.BoundedGenSimple.{u})
    (hT1 : KeyThm.TwistedQuasisimple.{u}) (m : ℕ) :
    ∃ B₀ k₀ : ℕ, ∀ (G : Type u) [Group G] (B k : ℕ), B₀ ≤ B → k₀ ≤ k →
    ∀ [Finite G] (g : Fin m → G), Subgroup.closure (Set.range g) = ⊤ →
    ∀ (H N Z : Subgroup G) [H.Normal], ⁅H, (⊤ : Subgroup G)⁆ = H → N ≤ H →
    IsQMN N → IsZOf N Z → ⁅Z, (⊤ : Subgroup G)⁆ = ⊥ → ⁅N, N⁆ = N →
    3 ≤ Nat.card {M : Subgroup G // QSS.Comp.IsMinS N Z M} →
    ∀ (h : G) (v : FDatum G B k m), v.InH H → v.GenMod g N → (v.val g)⁻¹ * h ∈ N →
    ∃ w : FDatum G B k m, w.InH H ∧ w.GenMod g ⊥ ∧ w.val g = h := by
  obtain ⟨δ₀, hδ₀, Dc, hcomm⟩ := comm20 hT1
  obtain ⟨C, hC⟩ := dense_conj_gen hM hB m δ₀ hδ₀
  refine ⟨11, max C Dc * m, ?_⟩
  intro G _ B k hB' hk _ g hg H N Z _ hH hNH hN hZ hZc hNN h3 h v hvH hvg hvh
  classical
  haveI hNn : N.Normal := hN.1
  haveI hZn : Z.Normal := hZ.1
  have hS : PerfSetup N Z := ⟨hN, hZ, hZc, hNN, h3⟩
  have hZcen : Z ≤ Subgroup.center G := by
    have := Subgroup.commutator_eq_bot_iff_le_centralizer.1 hZc
    simpa [Subgroup.centralizer_univ] using this
  have hmin : ∀ M : Subgroup G, M.Normal → Z ≤ M → M ≤ N → M = Z ∨ M = N := by
    intro M hM hZM hMN
    by_cases hlt : M < N
    · exact Or.inl (le_antisymm (hZ.2.2 M hM hlt) hZM)
    · exact Or.inr (eq_of_le_of_not_lt hMN hlt)
  obtain ⟨j₀, hj₀⟩ := exists_moving N Z hZ.2.1 hZcen hNN hmin h3 g hg
  set y := rep g k with hy
  set c : Fin B → G := fun b => cProd (v b) y with hc
  -- the index set of the copies of `g j₀`
  set Jf : Fin m → Finset (Fin (k * m)) := fun j₀ =>
    Finset.univ.image (fun i : Fin k => finProdFinEquiv (i, j₀)) with hJf
  have hJfcard : ∀ j₀, (Jf j₀).card = k := by
    intro j₀
    rw [hJf]
    dsimp only
    rw [Finset.card_image_of_injective _ (fun a b hab => by simpa using hab)]
    simp
  have hyJf : ∀ j₀, ∀ j ∈ Jf j₀, y j = g j₀ := by
    intro j₀ j hj
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hj
    simp [hy, rep]
  set J := Jf j₀ with hJ
  have hJcard : J.card = k := hJfcard j₀
  have hyJ : ∀ j ∈ J, y j = g j₀ := hyJf j₀
  have hkD : Dc * m ≤ 1 * J.card := by
    rw [hJcard]; calc Dc * m ≤ max C Dc * m := Nat.mul_le_mul_right _ (le_max_right _ _)
      _ ≤ k := hk
      _ = 1 * k := (one_mul k).symm
  -- block data
  set M : Fin B → G := fun b => pre c b with hMdef
  set x : Fin B → Fin (k * m) → G := fun b j => M b * v.dir g b j * (M b)⁻¹ with hxdef
  have hxgen : ∀ b, Subgroup.closure (Set.range (x b)) ⊔ N = ⊤ := by
    intro b
    have h1 := closure_sup_conj (K := N) (M b) (hvg b)
    have h2 : Subgroup.map (MulAut.conj (M b)).toMonoidHom
        (Subgroup.closure (Set.range (v.dir g b))) = Subgroup.closure (Set.range (x b)) := by
      rw [MonoidHom.map_closure, ← Set.range_comp]
      congr 2
    rwa [h2] at h1
  have hxmov : ∀ b, ∀ j ∈ J, 1 * ncomp N Z ≤ m * movedComps N Z (x b j) := by
    intro b j hj
    have : x b j = (tau y (v b) j * (M b)⁻¹)⁻¹ * y j * (tau y (v b) j * (M b)⁻¹) := by
      simp only [hxdef, FDatum.dir, cj, hy]
      group
    rw [this, movedComps_conj, hyJ j hj, one_mul]
    exact hj₀
  have hdense : ∀ b, ∃ W : Set (Fin (k * m) → N),
      (1 - δ₀) * (Nat.card N : ℝ) ^ (k * m) ≤ Nat.card W ∧
      ∀ a' ∈ W, Subgroup.closure (Set.range fun j => cj (y j)
        (tau y (fun j => pertA y (v b) (M b) (fun j => ((a' j : N) : G)) j * v b j) j)) = ⊤ := by
    intro b
    refine good_dense N y (v b) (M b) δ₀ ?_
    have hgen : Subgroup.closure (Set.range fun j => cj (y j) (v b j * hPre y j)) ⊔ N = ⊤ := by
      rw [← closure_tau_eq]; exact hvg b
    refine hC G g hg N Z hS (k * m) _ hgen 1 m one_pos j₀.pos (fun b' β hb' hs hinv => ?_)
    obtain ⟨j₁, hj₁⟩ := exists_moving_blocks N Z hZ.2.1 hZcen hNN hmin g hg hb' hs hinv
    refine ⟨Jf j₁, ?_, ?_⟩
    · rw [hJfcard]; calc C * m ≤ max C Dc * m := Nat.mul_le_mul_right _ (le_max_left _ _)
        _ ≤ k := hk
        _ = 1 * k := (one_mul k).symm
    intro j hj
    have : cj (y j) (v b j * hPre y j) = (v b j * hPre y j)⁻¹ * y j * (v b j * hPre y j) := rfl
    rw [this, compMovedBlocks_conj N Z hs hinv, hyJf j₁ j hj, one_mul]
    exact hj₁
  choose W hWcard hWgen using hdense
  have hκ : h * (v.val g)⁻¹ ∈ N := by
    have := Subgroup.Normal.conj_mem inferInstance _ hvh (v.val g)
    convert this using 1
    group
  obtain ⟨a, haW, hasol⟩ := hcomm G N Z hS (k * m) B (le_trans (by norm_num) hB') x hxgen
    (fun _ => J) 1 m one_pos (Fin.pos j₀) (fun b j hj => hxmov b j hj) (fun _ => hkD) W hWcard _ hκ
  let w : FDatum G B k m := fun b j => pertA y (v b) (M b) (fun j => ((a b j : N) : G)) j * v b j
  refine ⟨w, ?_, ?_, ?_⟩
  · intro b j
    exact H.mul_mem (hNH (pertA_mem N y (v b) (M b) _ (fun j => (a b j).2) j)) (hvH b j)
  · intro b
    rw [sup_bot_eq]
    exact hWgen b (a b) (haW b)
  · have hval : w.val g = prodFin (fun b => (pre c b)⁻¹ *
        (prodFin fun j => pcomm ((a b j : N) : G) (x b j)) * pre c b * c b) := by
      unfold FDatum.val
      congr 1; funext b
      show cProd (w b) y = _
      rw [cProd_pertA]
      rfl
    rw [hval, prodFin_pert, hasol]
    show h * (v.val g)⁻¹ * prodFin c = h
    have : v.val g = prodFin c := rfl
    rw [← this]; group

end NikolovSegal.RelComm
