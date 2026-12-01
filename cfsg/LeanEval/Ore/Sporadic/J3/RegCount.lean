module

public import CFSG.Certificates.Kernel.J3C.SoundU
import CFSG.Certificates.Kernel.Spor.RawOrbEval

/-!
# J3: exact centraliser / transporter counts through the regular pair `(b0, b1)`

If `a^e b0 = b1` and `(b0, b1)` is a base of the two-level chain (so only `1` fixes both), then every
`x ∈ G` with `x a = b x` is determined by `x b0`, and `x b0 = PTS0 k` for a unique tree node `k`
with `regCond k`.  So `|{x ∈ G | x a = b x}| ≤ regCnt`.
-/

public section

namespace CFSG.KS.CentReg

open CFSG.KC.Enum CFSG.KS CFSG.KS.PEnum CFSG.KS.TBfs CFSG.KS.PC

/-- Entry `x` of a table packed with 15 bits per entry. -/
@[expose] noncomputable def rT (T x : Nat) : Nat :=
  Nat.land (Nat.shiftRight T (Nat.mul x (nat_lit 15))) (nat_lit 32767)

/-- The `e`-fold iterate of the table function `A`, applied to `x`. -/
@[expose] noncomputable def iterN (A : Nat → Nat) (e x : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) x (fun _ y => A y) e

/-- Image of the point `z` under the composite of the `j`-th second-level and the `k`-th first-level transversal words of the two-level stabiliser chain. -/
@[expose] noncomputable def xfun (L : Nat → Nat → Nat) (PAR0 LAB0 PAR1 LAB1 : Nat → Nat)
    (k j z : Nat) : Nat :=
  hd (walkK L PAR0 LAB0 k (List.cons (hd (walkK L PAR1 LAB1 j (List.cons z List.nil))) List.nil))

/-- The inverse of `xfun`: the preimage of `z` under the composite two-level transversal word. -/
@[expose] noncomputable def xinv (L : Nat → Nat → Nat) (PAR0 LAB0 PAR1 LAB1 : Nat → Nat)
    (k j z : Nat) : Nat :=
  hd (walkInvK L PAR1 LAB1 j (List.cons (hd (walkInvK L PAR0 LAB0 k (List.cons z List.nil)))
    List.nil))

/-- `y` is the second point (`a^e b0`); `IDX` inverts `j ↦ s_j y` on the orbit (candidate `j`). -/
@[expose] noncomputable def regCond (L : Nat → Nat → Nat) (PTS0 PAR0 LAB0 IDX PTS1 PAR1 LAB1 : Nat → Nat)
    (cnt1 : Nat) (A B : Nat → Nat) (b0 b1 y e k : Nat) : Bool :=
  strictB (r32 PTS0 k) fun q =>
  strictB (iterN B e q) fun rq =>
  strictB (hd (walkInvK L PAR0 LAB0 k (List.cons rq List.nil))) fun y' =>
  strictB (IDX y') fun j =>
    bAnd(Nat.blt j cnt1, bAnd(Nat.beq (hd (walkK L PAR1 LAB1 j (List.cons y List.nil))) y',
      bAnd(Nat.beq (xfun L PAR0 LAB0 PAR1 LAB1 k j (A b0)) (B q),
        Nat.beq (xfun L PAR0 LAB0 PAR1 LAB1 k j (A b1))
          (B (xfun L PAR0 LAB0 PAR1 LAB1 k j b1)))))

/-- Number of candidate transversal indices `k` passing `regCond`; an upper bound for the number of elements of the group conjugating `a` to `b`. -/
@[expose] noncomputable def regCnt (L : Nat → Nat → Nat) (PTS0 PAR0 LAB0 : Nat → Nat) (cnt0 : Nat)
    (IDX PTS1 PAR1 LAB1 : Nat → Nat) (cnt1 : Nat) (A B : Nat → Nat) (b0 b1 y e : Nat) : Nat :=
  cntN cnt0 (regCond L PTS0 PAR0 LAB0 IDX PTS1 PAR1 LAB1 cnt1 A B b0 b1 y e)

section Sound

variable {n : Nat}

theorem iterN_eq {A : Nat → Nat} {a : Equiv.Perm (Fin n)} (hA : ∀ x < n, A x = actN a x) :
    ∀ (e x : Nat), x < n → iterN A e x = actN (a ^ e) x := by
  intro e
  induction e with
  | zero => intro x hx; simp [iterN, actN_one]
  | succ e ih =>
    intro x hx
    have h : iterN A (e + 1) x = A (iterN A e x) := rfl
    rw [h, ih x hx, hA _ (actN_lt _ hx), ← actN_mul, pow_succ']

theorem xfun_eq {r0 r1 c0 c1 b0 b1 : Nat} {L : Nat → Nat → Nat} {LV0 LV1 : Nat → Nat}
    {PTS0 POS0 PAR0 LAB0 TI0 PTS1 POS1 PAR1 LAB1 TI1 : Nat → Nat}
    {σ : Nat → Equiv.Perm (Fin n)}
    (R0 : Rep n b0 c0 r0 L LV0 PTS0 POS0 PAR0 LAB0 TI0)
    (R1 : Rep n b1 c1 r1 L LV1 PTS1 POS1 PAR1 LAB1 TI1)
    (hσ0 : ∀ t < r0, ∀ x < n, actN (σ (LV0 t)) x = L (LV0 t) x)
    (hσ1 : ∀ t < r1, ∀ x < n, actN (σ (LV1 t)) x = L (LV1 t) x)
    {k j : Nat} (hk : k < c0) (hj : j < c1) {z : Nat} (hz : z < n) :
    xfun L PAR0 LAB0 PAR1 LAB1 k j z = actN (tw σ PAR0 LAB0 k * tw σ PAR1 LAB1 j) z := by
  unfold xfun hd
  rw [walkK_tw R1 hσ1 hj (q := [z]) (by simpa using hz)]
  simp only [List.map_cons, List.map_nil, List.getD_cons_zero]
  rw [walkK_tw R0 hσ0 hk (q := [actN (tw σ PAR1 LAB1 j) z]) (by simpa using actN_lt _ hz)]
  simp only [List.map_cons, List.map_nil, List.getD_cons_zero]
  rw [actN_mul]

/-- Soundness of `regCnt`: the number of elements `x` of the group with `x * a = b * x` is at most `regCnt …`. -/
theorem regCnt_sound {r0 r1 c0 c1 b0 b1 y e : Nat} {L : Nat → Nat → Nat} {LV0 LV1 : Nat → Nat}
    {PTS0 POS0 PAR0 LAB0 TI0 PTS1 POS1 PAR1 LAB1 TI1 : Nat → Nat}
    {σ : Nat → Equiv.Perm (Fin n)}
    (R0 : Rep n b0 c0 r0 L LV0 PTS0 POS0 PAR0 LAB0 TI0)
    (R1 : Rep n b1 c1 r1 L LV1 PTS1 POS1 PAR1 LAB1 TI1)
    (hσ0 : ∀ t < r0, ∀ x < n, actN (σ (LV0 t)) x = L (LV0 t) x)
    (hσi0 : ∀ t < r0, ∀ x < n, actN (σ (LV0 t))⁻¹ x = L (Nat.xor (LV0 t) 1) x)
    (hσ1 : ∀ t < r1, ∀ x < n, actN (σ (LV1 t)) x = L (LV1 t) x)
    {G : Subgroup (Equiv.Perm (Fin n))} (hG0 : ∀ t < r0, σ (LV0 t) ∈ G)
    (hG1 : ∀ t < r1, σ (LV1 t) ∈ G ∧
      σ (LV1 t) (⟨b0, root_lt R0⟩ : Fin n) = ⟨b0, root_lt R0⟩)
    (hc : Nat.card G ≤ c0 * c1) {A B IDX : Nat → Nat} {a b : Equiv.Perm (Fin n)}
    (hA : ∀ x < n, A x = actN a x) (hB : ∀ x < n, B x = actN b x)
    (hy : y < n) (he : iterN A e b0 = y)
    (hIDX : ∀ j < c1, IDX (hd (walkK L PAR1 LAB1 j (List.cons y List.nil))) = j) :
    {x : Equiv.Perm (Fin n) | x ∈ G ∧ x * a = b * x}.ncard ≤
      regCnt L PTS0 PAR0 LAB0 c0 IDX PTS1 PAR1 LAB1 c1 A B b0 b1 y e := by
  classical
  have hb0 : b0 < n := root_lt R0
  have hb1 : b1 < n := root_lt R1
  obtain ⟨hrep0, hrep1⟩ := two_level R0 R1 hσ0 hσ1 hG0 hG1 hc
  have hyfin : (⟨y, hy⟩ : Fin n) = (a ^ e) (⟨b0, hb0⟩ : Fin n) :=
    Fin.ext (by rw [← actN_fin, ← iterN_eq hA e b0 hb0, he])
  have hpow : ∀ x : Equiv.Perm (Fin n), x * a = b * x → ∀ m : ℕ, x * a ^ m = b ^ m * x := by
    intro x hx m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', pow_succ', ← mul_assoc, hx, mul_assoc, ih, ← mul_assoc]
  have hxy : ∀ x : Equiv.Perm (Fin n), x * a = b * x →
      x (⟨y, hy⟩ : Fin n) = (b ^ e) (x (⟨b0, hb0⟩ : Fin n)) := by
    intro x hx
    rw [hyfin, ← Equiv.Perm.mul_apply, hpow x hx e, Equiv.Perm.mul_apply]
  -- for x in S: the pair (k, j)
  have hdec : ∀ x : Equiv.Perm (Fin n), x ∈ G → x * a = b * x →
      ∃ k < c0, ∃ j < c1, r32 PTS0 k = (x (⟨b0, hb0⟩ : Fin n) : Nat) ∧
        x = tw σ PAR0 LAB0 k * tw σ PAR1 LAB1 j ∧
        j = IDX (hd (walkInvK L PAR0 LAB0 k (List.cons (iterN B e (r32 PTS0 k)) List.nil))) ∧
        regCond L PTS0 PAR0 LAB0 IDX PTS1 PAR1 LAB1 c1 A B b0 b1 y e k = true := by
    intro x hxG hxe
    obtain ⟨k, hk, hkx⟩ := hrep0 x hxG
    set t := tw σ PAR0 LAB0 k with ht
    have htpt : actN t b0 = r32 PTS0 k := tw_pt R0 hσ0 k hk
    have htG : t ∈ G := tw_mem R0 hG0 k hk
    have hq : r32 PTS0 k < n := (R0.pt k hk).lt
    have hxy' : (x (⟨y, hy⟩ : Fin n) : Nat) = actN (b ^ e) (r32 PTS0 k) := by
      rw [hxy x hxe, hkx, actN_fin]
    have hrq : iterN B e (r32 PTS0 k) = (x (⟨y, hy⟩ : Fin n) : Nat) := by
      rw [iterN_eq hB e _ hq, hxy']
    have hxlt : (x (⟨y, hy⟩ : Fin n) : Nat) < n := Fin.isLt _
    set h := t⁻¹ * x with hh
    have hhG : h ∈ G := G.mul_mem (G.inv_mem htG) hxG
    have hh0 : h (⟨b0, hb0⟩ : Fin n) = ⟨b0, hb0⟩ := by
      rw [hh, Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq]
      apply Fin.ext
      rw [← hkx, ← actN_fin, htpt]
    obtain ⟨j, hj, hjpt, hhj⟩ := hrep1 h hhG hh0
    have hy' : hd (walkInvK L PAR0 LAB0 k (List.cons (x (⟨y, hy⟩ : Fin n) : Nat) List.nil)) =
        (h (⟨y, hy⟩ : Fin n) : Nat) := by
      unfold hd
      rw [walkInvK_tw R0 hσi0 hk (q := [(x (⟨y, hy⟩ : Fin n) : Nat)]) (by simpa using hxlt)]
      simp only [List.map_cons, List.map_nil, List.getD_cons_zero, actN_fin, hh,
        Equiv.Perm.mul_apply]
      rfl
    have hwy : hd (walkK L PAR1 LAB1 j (List.cons y List.nil)) = (h (⟨y, hy⟩ : Fin n) : Nat) := by
      unfold hd
      rw [walkK_tw R1 hσ1 hj (q := [y]) (by simpa using hy)]
      simp only [List.map_cons, List.map_nil, List.getD_cons_zero]
      rw [hhj, ← actN_fin]
    have hxf : ∀ z < n, xfun L PAR0 LAB0 PAR1 LAB1 k j z = actN x z := by
      intro z hz
      rw [xfun_eq R0 R1 hσ0 hσ1 hk hj hz, ← hhj, hh, mul_inv_cancel_left]
    have hidj : IDX (h (⟨y, hy⟩ : Fin n) : Nat) = j := by rw [← hwy]; exact hIDX j hj
    refine ⟨k, hk, j, hj, hkx, ?_, ?_, ?_⟩
    · rw [← hhj, hh, mul_inv_cancel_left]
    · rw [hrq, hy', hidj]
    · unfold regCond
      simp only [Raw.Orb.strictB_eq, Raw.Orb.bAnd_eq, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq]
      rw [hrq, hy', hidj]
      refine ⟨hj, hwy, ?_, ?_⟩
      · rw [hxf _ (by rw [hA _ hb0]; exact actN_lt _ hb0), hA _ hb0, ← actN_mul, hxe, actN_mul,
          hkx, hB _ (Fin.isLt _), actN_fin x ⟨b0, hb0⟩]
      · rw [hxf _ (by rw [hA _ hb1]; exact actN_lt _ hb1), hA _ hb1, ← actN_mul, hxe, actN_mul,
          hxf _ hb1, hB _ (actN_lt _ hb1)]
  let Sset : Set (Equiv.Perm (Fin n)) := {x | x ∈ G ∧ x * a = b * x}
  let F : Equiv.Perm (Fin n) → Nat := fun x =>
    if h : x ∈ G ∧ x * a = b * x then Classical.choose (hdec x h.1 h.2) else 0
  have hF : ∀ x ∈ Sset, ∃ j < c1, F x < c0 ∧ x = tw σ PAR0 LAB0 (F x) * tw σ PAR1 LAB1 j ∧
      j = IDX (hd (walkInvK L PAR0 LAB0 (F x) (List.cons (iterN B e (r32 PTS0 (F x))) List.nil))) ∧
      regCond L PTS0 PAR0 LAB0 IDX PTS1 PAR1 LAB1 c1 A B b0 b1 y e (F x) = true := by
    intro x hx
    have hx' : x ∈ G ∧ x * a = b * x := hx
    have hspec := Classical.choose_spec (hdec x hx'.1 hx'.2)
    simp only [F, dif_pos hx']
    obtain ⟨hk, j, hj, -, hxj, hjj, hcd⟩ := hspec
    exact ⟨j, hj, hk, hxj, hjj, hcd⟩
  have hcard : Sset.ncard ≤ ((Finset.range c0).filter fun k =>
      regCond L PTS0 PAR0 LAB0 IDX PTS1 PAR1 LAB1 c1 A B b0 b1 y e k = true).card := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn F (fun x hx => ?_) (fun x hx x' hx' hFF => ?_)
      (Finset.finite_toSet _)
    · obtain ⟨j, hj, hk, -, -, hcd⟩ := hF x hx
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
      exact ⟨hk, hcd⟩
    · obtain ⟨j, hj, hk, hxj, hjj, -⟩ := hF x hx
      obtain ⟨j', hj', hk', hxj', hjj', -⟩ := hF x' hx'
      have : j = j' := by rw [hjj, hjj', hFF]
      rw [hxj, hxj', hFF, this]
  unfold regCnt
  rw [cntN_eq]
  exact hcard

theorem xinv_eq {r0 r1 c0 c1 b0 b1 : Nat} {L : Nat → Nat → Nat} {LV0 LV1 : Nat → Nat}
    {PTS0 POS0 PAR0 LAB0 TI0 PTS1 POS1 PAR1 LAB1 TI1 : Nat → Nat}
    {σ : Nat → Equiv.Perm (Fin n)}
    (R0 : Rep n b0 c0 r0 L LV0 PTS0 POS0 PAR0 LAB0 TI0)
    (R1 : Rep n b1 c1 r1 L LV1 PTS1 POS1 PAR1 LAB1 TI1)
    (hσi0 : ∀ t < r0, ∀ x < n, actN (σ (LV0 t))⁻¹ x = L (Nat.xor (LV0 t) 1) x)
    (hσi1 : ∀ t < r1, ∀ x < n, actN (σ (LV1 t))⁻¹ x = L (Nat.xor (LV1 t) 1) x)
    {k j : Nat} (hk : k < c0) (hj : j < c1) {z : Nat} (hz : z < n) :
    xinv L PAR0 LAB0 PAR1 LAB1 k j z = actN (tw σ PAR0 LAB0 k * tw σ PAR1 LAB1 j)⁻¹ z := by
  unfold xinv hd
  rw [walkInvK_tw R0 hσi0 hk (q := [z]) (by simpa using hz)]
  simp only [List.map_cons, List.map_nil, List.getD_cons_zero]
  rw [walkInvK_tw R1 hσi1 hj (q := [actN (tw σ PAR0 LAB0 k)⁻¹ z]) (by simpa using actN_lt _ hz)]
  simp only [List.map_cons, List.map_nil, List.getD_cons_zero]
  rw [mul_inv_rev, actN_mul]

/-- Pointwise commutator `⁅u, v⁆` of `u = t_{k1} s_{j1}`, `v = t_{k2} s_{j2}`. -/
@[expose] noncomputable def commF (L : Nat → Nat → Nat) (PAR0 LAB0 PAR1 LAB1 : Nat → Nat)
    (k1 j1 k2 j2 z : Nat) : Nat :=
  xfun L PAR0 LAB0 PAR1 LAB1 k1 j1 (xfun L PAR0 LAB0 PAR1 LAB1 k2 j2
    (xinv L PAR0 LAB0 PAR1 LAB1 k1 j1 (xinv L PAR0 LAB0 PAR1 LAB1 k2 j2 z)))

theorem hIDX_of_allN {c1 : Nat} {L : Nat → Nat → Nat} {PAR1 LAB1 IDX : Nat → Nat} {y : Nat}
    (h : allN c1 (fun j => Nat.beq (IDX (hd (walkK L PAR1 LAB1 j (List.cons y List.nil)))) j) = true) :
    ∀ j < c1, IDX (hd (walkK L PAR1 LAB1 j (List.cons y List.nil))) = j := by
  intro j hj
  exact Nat.eq_of_beq_eq_true (Raw.Orb.allN_iff.1 h j hj)

theorem forall_of_allN {c : Nat} {f g : Nat → Nat}
    (h : allN c (fun z => Nat.beq (f z) (g z)) = true) : ∀ z < c, f z = g z := by
  intro z hz
  exact Nat.eq_of_beq_eq_true (Raw.Orb.allN_iff.1 h z hz)

theorem forall_of_halves {f g : Nat → Nat}
    (hA : allN 10260 (fun z => Nat.beq (f z) (g z)) = true)
    (hB : allN 10260 (fun z => Nat.beq (f (z + 10260)) (g (z + 10260))) = true) :
    ∀ z < 20520, f z = g z := by
  intro z hz
  by_cases h : z < 10260
  · exact Nat.eq_of_beq_eq_true (Raw.Orb.allN_iff.1 hA z h)
  · have := Nat.eq_of_beq_eq_true (Raw.Orb.allN_iff.1 hB (z - 10260) (by omega))
    rwa [show z - 10260 + 10260 = z by omega] at this

end Sound

end CFSG.KS.CentReg
