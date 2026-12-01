module

public import LeanEval.Ore.Lie.F4.GaussH2Deg
public import LeanEval.Ore.Lie.F4.GaussH1

/-!
# H1′ with the sharpened thresholds (`q₀ = 4 + Dsum τ ≤ 7`)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.TauCetiBridge.BigCell
  CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley Polynomial

variable {τ : Tag} {K : Type} [Field K]

/-- Generic version of `coord_after_R`: the target coordinate is `unit * R(w)` for a nonzero
polynomial `R`. -/
theorem coord_after_R_poly (k i : Fin τ.rank) (hik : i ≠ k) {U : ModGL τ K} {b : K}
    (hUk : Coord τ K k U b) {D : ℕ} {R : K[X]} (hR0 : R ≠ 0) (hRd : R.natDegree ≤ D)
    (hR : ∀ w : K, Ecoord τ K i (yUnit τ K k (-w) * (U * xUnit τ K k (-b)) * yUnit τ K k w) =
      R.eval w) :
    ∃ B : Finset K, B.card ≤ D ∧
      ∀ (w : K) (h : ModGL τ K), h ∈ torusGroup τ K → ∀ b' : K, w ∉ B →
        ∃ b'' : K, b'' ≠ 0 ∧ Coord τ K i (h⁻¹ * (yUnit τ K k (-w) * (U * xUnit τ K k (-b)) *
          yUnit τ K k w) * h * xUnit τ K k b') b'' := by
  classical
  obtain ⟨q, hq, rfl⟩ := hUk
  have hqx : q * xUnit τ K k b * xUnit τ K k (-b) = q := by rw [xUnit_neg]; group
  rw [hqx] at hR ⊢
  refine ⟨R.roots.toFinset, (Multiset.toFinset_card_le _).trans ((card_roots' R).trans hRd), ?_⟩
  intro w h hh b' hw
  have hRw : R.eval w ≠ 0 := fun e => hw (Multiset.mem_toFinset.2 ((mem_roots hR0).2 e))
  have hq'rad : yUnit τ K k (-w) * q * yUnit τ K k w ∈ Rad τ K k := by
    have := conj_mem_Rad (yUnit_mem_levi k (-w)) hq
    have e : (yUnit τ K k (-w))⁻¹ = yUnit τ K k w := by rw [← yUnit_neg, neg_neg]
    rwa [e] at this
  obtain ⟨β, hβ⟩ := Coord.exists (k := i) (Rad_le_pos k hq'rad)
  have hβE : β = R.eval w := by rw [← hβ.E, ← hR w]
  obtain ⟨ε, hε⟩ := Coord.torus (k := i) (inv_mem hh)
  have h1 := hε _ _ hβ
  simp only [inv_inv] at h1
  refine ⟨(ε : K) * β, ?_, h1.mul_x hik.symm b'⟩
  rw [hβE]
  exact mul_ne_zero ε.ne_zero hRw


theorem coord_after_R' : DirtHyp τ K (ddeg τ) := by
  classical
  intro j k hkj U b bk hU hUk hbk
  have hq : Coord τ K k (U * xUnit τ K j (-b)) bk := hUk.mul_x hkj.symm _
  obtain ⟨R, hRd, hRev, hR0, -⟩ := y_conj_coord_poly (K := K) (k := j) (i := k) hkj
    (natMat τ K ((U * xUnit τ K j (-b) : ModGL τ K) : Module.End K (RootModule τ K)))
  have hRne : R ≠ 0 := by
    intro h0
    rw [h0, coeff_zero] at hR0
    have : bk = 0 := by rw [← hq.E]; exact hR0.symm
    exact hbk this
  exact coord_after_R_poly j k hkj hU hRne hRd (fun w => by
    rw [← hRev w]; simp only [Ecoord, idxH, idxNeg, Ymat, Units.val_mul, map_mul])

/-- H1' (generic case). -/
theorem h1_explicit :
    ∀ (K : Type) [Field K] [Finite K], 5 ≤ Nat.card K →
      ∀ (g : adjointGroup τ K) (cm cp : Fin (nPos τ) → K) (a : Fin τ.rank → Kˣ),
        SimpleNe cp →
        bigCellMat cm a cp = natMat τ K (g.1 : Module.End K (RootModule τ K)) →
        ∃ (k : adjointGroup τ K) (cm' cp' : Fin (nPos τ) → K),
          bigCellMat cm' (fun _ => 1) cp' =
            natMat τ K ((k * g * k⁻¹ : adjointGroup τ K).1 : Module.End K (RootModule τ K)) := by
  intro K _ _ hK g cm cp a hcp h
  have hD := Dlat_le_one τ
  have hK' : 3 + Dlat τ < Nat.card K := by omega
  have hG : (g : ModGL τ K) = ((nLong K)⁻¹ * uProd K cm * nLong K) * rootDiagUnit τ a *
      uProd K cp := by
    apply Units.ext
    apply (natMat τ K).injective
    rw [← h, bigCellMat_eq_natMat]
  have hT : rootDiagUnit τ a ∈ torusGroup τ K := torus_mem_of_cell g.2 h
  have hI : Inv τ K 0 ((nLong K)⁻¹ * uProd K cm * nLong K) (rootDiagUnit τ a) (uProd K cp) :=
    ⟨conj_mem_negUnipotent (uProd_mem_posUnipotent cm), by rw [Hge_zero]; exact hT,
      uProd_mem_posUnipotent cp, fun k _ => uProd_coord hcp k⟩
  obtain ⟨kk, hkk, V', U', hV', hU', he⟩ := iterate (ddeg τ) (Dlat τ) (fun j => sum_ddeg_later_le_Dlat j) coord_after_R' hK' τ.rank 0 (by omega) _ _ _ hI
  refine ⟨⟨kk, hkk⟩, ?_⟩
  obtain ⟨cm', cp', hc⟩ := exists_bigCellMat_one hV' hU'
  refine ⟨cm', cp', ?_⟩
  rw [hc]
  congr 2
  show V' * U' = kk * (g : ModGL τ K) * kk⁻¹
  rw [← he, hG]


/-- H1' (generic case), explicit threshold `5`. -/
theorem exists_conj_bigCell_one_of_simple_ne :
    ∃ q₀ : ℕ, ∀ (K : Type) [Field K] [Finite K], q₀ ≤ Nat.card K →
      ∀ (g : adjointGroup τ K) (cm cp : Fin (nPos τ) → K) (a : Fin τ.rank → Kˣ),
        SimpleNe cp →
        bigCellMat cm a cp = natMat τ K (g.1 : Module.End K (RootModule τ K)) →
        ∃ (k : adjointGroup τ K) (cm' cp' : Fin (nPos τ) → K),
          bigCellMat cm' (fun _ => 1) cp' =
            natMat τ K ((k * g * k⁻¹ : adjointGroup τ K).1 : Module.End K (RootModule τ K)) :=
  ⟨5, h1_explicit⟩

end CFSG.LeanEval.Ore.Chev
