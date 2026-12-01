module

public import LeanEval.Ore.Sporadic.HNE.Cls2

set_option maxRecDepth 100000

/-!
# `C(2B)`: the class theorem
-/

public section

namespace CFSG.LeanEval.Ore.HNE

open CFSG.LeanEval.Ore.Sporadic CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.HNSchreier
  CFSG.LeanEval.Ore.HNW CFSG.LeanEval.Ore.HNData CFSG.Sporadic.LySchreier CFSG.KC.Ord
  CFSG.KS.SporSch.LyM CFSG.Sporadic.He.Native CFSG.Sporadic.HNSchreier.Native CFSG.KD.OrdHN

/-- iterated packed product -/
@[expose] noncomputable def powE (X : ℕ) : ℕ → ℕ
  | 0 => ONE
  | k + 1 => mul X (powE X k)

theorem PR_powE {X : ℕ} {g : JH} (h : PR X g) : ∀ k, PR (powE X k) (g ^ k)
  | 0 => by simpa [powE] using PR.one
  | k + 1 => by
    rw [pow_succ']
    exact h.mul (PR_powE h k)

theorem perm_eq_of_base4 {x y : P 1920} (hx : x ∈ Gp4) (hy : y ∈ Gp4)
    (h : ∀ j < 3, app x j = app y j) : x = y := by
  have : x⁻¹ * y = 1 := by
    apply chain4.2.1 _ (Gp4.mul_mem (Gp4.inv_mem hx) hy)
    intro j hj
    rw [app_mul, ← h j hj, app_inv_app]
  exact inv_mul_eq_one.1 this

/-- **Class theorem for `C(2B)`.**  `w` is a word in `h1, h2` whose power `r^k` is the central
involution `z`; `cs` is a path code of `ρ r` (agreeing with it on the base points); the search
succeeds with orbit lists `A`. -/
theorem cent_class (w : List ℤ) (hw : ∀ l ∈ w, okLetter l) (k : ℕ)
    (hk : powE (PW Gh GhI w) k = PZ) {cs : List PA} (hv : pd4.Valid cs)
    (hb : ∀ j < 3, pd4.ev cs j = wordEv w j) (ord : ℕ) (A : ℕ → List ℕ)
    (hA : ∀ i < 3, ∀ t ∈ pathTs pd4 i, pd4.ev t i ∈ A i ∨
      (cfg4 ord cs cs).condK i [] t = false ∨ (cfg4 ord cs cs).sub (3 - 1 - i) (i + 1) t = 0) :
    Nat.card (Subgroup.centralizer ({(evalWord hg4 w : JH)} : Set JH)) ≤ Nprod A 0 3 := by
  set r : E4 := evalWord hE w with hr
  have hrJ : (r : JH) = evalWord hg4 w := coe_evalWord w
  have hpow : PR PZ ((evalWord hg4 w) ^ k) := by
    have := PR_powE (PR_PW PR_Gh PR_GhI w) k
    rwa [hk] at this
  have hz : zJ ∈ Subgroup.zpowers (r : JH) := by
    refine ⟨k, ?_⟩
    simp only [zpow_natCast]
    rw [hrJ]
    exact (PR.unique PR_PZ hpow).symm
  have h1 := card_cent_Gp4 r hz
  have heq : (⟨rho4 r, rho4_mem r⟩ : Gp4) = ⟨pd4.perm cs, pd4.perm_mem cs hv⟩ := by
    refine Subtype.ext (perm_eq_of_base4 (rho4_mem r) (pd4.perm_mem cs hv) fun j hj => ?_)
    rw [app_word w hw j (by omega), ← hb j hj, pd4.ev_eq cs hv j (by omega)]
  rw [← hrJ, h1, heq]
  exact cent_Gp_le ord hv A hA

end CFSG.LeanEval.Ore.HNE
