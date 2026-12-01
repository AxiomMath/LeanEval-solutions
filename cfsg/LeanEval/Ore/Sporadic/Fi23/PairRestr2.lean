module

public import LeanEval.Ore.Sporadic.Fi23.PairRestr

/-!
# Fi23: the restricted pair search for the Fi23 tables, and its transfer to the frozen representatives
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open Equiv CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.Fi23

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace Fi23Tables

variable (T : Fi23Tables)

/-- the configuration with restricted candidates at the levels `< L` -/
@[expose] def cfgR (ord : ℕ) (F : List ℕ) (L : ℕ) (cg cg2 : List PA) : Cfg 31671 6 (List PA) where
  E := pathEnc T.path
  lab := T.lab
  Ts := restrTs T.path F T.pos L
  ord := ord
  cg := cg
  cg2 := cg2
  FX := []
  FXs := 0

/-- Assembles the `Setup` for a pair of valid codes using restricted transversals, given the fixed-point conditions. -/
theorem setupR (ord : ℕ) (F : List ℕ) (L : ℕ) {cg cg2 : List PA} (hg : T.path.Valid cg)
    (hg2 : T.path.Valid cg2) (hfix : ∀ i < L, app (T.path.perm cg) i = i)
    (hF : ∀ z < 31671, app (T.path.perm cg2) z = z → z ∈ F) :
    Setup Gp (T.path.perm cg) (T.path.perm cg2) (T.cfgR ord F L cg cg2) where
  hmn := by norm_num
  FX_spec := fun fp hfp => absurd hfp (by simp [cfgR])
  cg_pr := ⟨hg, rfl⟩
  cg2_pr := ⟨hg2, rfl⟩
  lab_inv := T.lab_inv
  Ts_mem := fun i hi x t ht => restrTs_mem T.path F T.pos L hi x ht
  cover := restr_cover T.path (by norm_num) ⟨hg, rfl⟩ ⟨hg2, rfl⟩ L F T.pos hfix hF
    (fun i hi k hk => T.pos_eq i hi k hk) fi23_cover_raw
  base := fi23_base

/-- The permutation coded by `P⁻¹ c P` is the conjugate of the permutation coded by `c`. -/
theorem perm_conj {c P : List PA} (hc : T.path.Valid c) (hP : T.path.Valid P) :
    T.path.perm (invPath P ++ c ++ P) = (T.path.perm P)⁻¹ * T.path.perm c * T.path.perm P := by
  have h1 : (pathEnc T.path).PR (invPath P) (T.path.perm P)⁻¹ :=
    pathEnc_inv T.path ⟨hP, rfl⟩
  have h2 := (pathEnc T.path).mc_pr h1 (⟨hc, rfl⟩ : (pathEnc T.path).PR c (T.path.perm c))
  have h3 := (pathEnc T.path).mc_pr h2 (⟨hP, rfl⟩ : (pathEnc T.path).PR P (T.path.perm P))
  exact (pathEnc T.path).pr_unique ⟨h3.1, rfl⟩ h3

/-- The code `P⁻¹ c P` of a conjugate is valid when `c` and `P` are valid. -/
theorem valid_conj {c P : List PA} (hc : T.path.Valid c) (hP : T.path.Valid P) :
    T.path.Valid (invPath P ++ c ++ P) := by
  intro a ha
  simp only [List.mem_append] at ha
  rcases ha with (h | h) | h
  · exact T.path.valid_inv hP a h
  · exact hc a h
  · exact hP a h

/-- **Restricted search ⟹ non-transporter** for the representatives `cj`, `ck`, conjugated by the path codes `P`, `Q`. -/
theorem noTrans_of_restr (ord : ℕ) (F : List ℕ) (L : ℕ) (hL : L ≤ 6) {cj ck P Q : List PA}
    (hcj : T.path.Valid cj) (hck : T.path.Valid ck) (hP : T.path.Valid P) (hQ : T.path.Valid Q)
    (hfix : ∀ i < L, T.path.ev (invPath P ++ cj ++ P) i = i)
    (hF : ∀ z < 31671, T.path.ev (invPath Q ++ ck ++ Q) z = z → z ∈ F)
    (h : (T.cfgR ord F L (invPath P ++ cj ++ P) (invPath Q ++ ck ++ Q)).sub 6 0 [] = 0) :
    ¬ ∃ y ∈ Gp, y * T.path.perm cj = T.path.perm ck * y := by
  rintro ⟨y, hy, hyc⟩
  have hv1 := T.valid_conj hcj hP
  have hv2 := T.valid_conj hck hQ
  refine no_transporter (T.setupR ord F L hv1 hv2 (fun i hi => ?_) (fun z hz hzf => ?_)) h
    ⟨(T.path.perm Q)⁻¹ * y * T.path.perm P,
      Gp.mul_mem (Gp.mul_mem (Gp.inv_mem (T.path.perm_mem _ hQ)) hy) (T.path.perm_mem _ hP), ?_⟩
  · rw [← T.path.ev_eq _ hv1 i (by omega)]; exact hfix i hi
  · exact hF z hz (by rw [T.path.ev_eq _ hv2 z hz]; exact hzf)
  · rw [T.perm_conj hcj hP, T.perm_conj hck hQ]
    calc (T.path.perm Q)⁻¹ * y * T.path.perm P * ((T.path.perm P)⁻¹ * T.path.perm cj * T.path.perm P)
        = (T.path.perm Q)⁻¹ * (y * T.path.perm cj) * T.path.perm P := by group
      _ = (T.path.perm Q)⁻¹ * (T.path.perm ck * y) * T.path.perm P := by rw [hyc]
      _ = ((T.path.perm Q)⁻¹ * T.path.perm ck * T.path.perm Q) * ((T.path.perm Q)⁻¹ * y * T.path.perm P) := by group

end Fi23Tables

end CFSG.LeanEval.Ore.Fi23S
