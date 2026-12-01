module

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.Commutator.Finite
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import CFSG.FeitThompson.Representations.ExtraspecialQuotientAlternatingForm
public import CFSG.Sporadic.Recognition.LyonsAS44Frattini

/-! # Automorphisms of extraspecial normal subgroups induced from the ambient `p`-group

If `W` is a nonabelian normal subgroup of exponent `p` with cyclic centre in a finite `p`-group
`P`, and `[W, P] ≤ Z(P)`, then every automorphism of `W` induced by conjugation by an element of
`P` is inner (`exists_mem_forall_commutator_eq`); a step in the `fpp` reduction of
Nikolov–Segal (Inventiones 2012, §4). -/

@[expose] public section

open scoped commutatorElement

namespace NikolovSegal.RelComm

open Subgroup CFSG.FeitThompson

set_option maxSynthPendingDepth 3

/-- Let `W` be a subgroup of a finite `p`-group `P` of exponent `p`, nonabelian, with cyclic
centre, and all commutators `⁅w, g⁆` (`w ∈ W`, `g ∈ P`) central in `P`. Then `W` is extraspecial and
every automorphism of `W` induced by an element of `P` is inner:
for each `x ∈ P` there is `w ∈ W` with `⁅x, v⁆ = ⁅w, v⁆` for all `v ∈ W`. -/
theorem exists_mem_forall_commutator_eq {P : Type*} [Group P] [Finite P] {p : ℕ} [hp : Fact p.Prime]
    (hP : IsPGroup p P) (W : Subgroup P) [W.Normal]
    (hexp : ∀ w ∈ W, w ^ p = 1)
    (hc : ∀ w ∈ W, ∀ g : P, ⁅w, g⁆ ∈ Subgroup.center P)
    (hnab : ∃ a ∈ W, ∃ b ∈ W, a * b ≠ b * a)
    (hcyc : IsCyclic (Subgroup.center W)) :
    ∀ x : P, ∃ w ∈ W, ∀ v ∈ W, ⁅x, v⁆ = ⁅w, v⁆ := by
  have hW : IsPGroup p W := hP.to_subgroup W
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  have hexpW : ∀ w : W, w ^ p = 1 := fun w => Subtype.ext (hexp w w.2)
  -- the centre of `W` has order at most `p`
  have hcen : Nat.card (center W) ≤ p := by
    obtain ⟨g, hg⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq_top (center W)).1 hcyc
    rw [← hg, Nat.card_zpowers]
    exact Nat.le_of_dvd hp.out.pos (orderOf_dvd_of_pow_eq_one (hexpW g))
  have hcomW : _root_.commutator W ≤ center W := by
    rw [_root_.commutator_def]
    refine Subgroup.commutator_le.2 fun a _ b _ => ?_
    rw [mem_center_iff]
    intro u
    apply Subtype.ext
    exact mem_center_iff.1 (hc a a.2 b) u
  have hne : _root_.commutator W ≠ ⊥ := by
    obtain ⟨a, ha, b, hb, hab⟩ := hnab
    intro h
    have hmem : ⁅(⟨a, ha⟩ : W), (⟨b, hb⟩ : W)⁆ ∈ _root_.commutator W :=
      Subgroup.commutator_mem_commutator (mem_top _) (mem_top _)
    rw [h, mem_bot] at hmem
    exact hab (congrArg Subtype.val (commutatorElement_eq_one_iff_mul_comm.1 hmem))
  obtain ⟨k, hk⟩ := hW.exists_card_eq
  have hcard : Nat.card (_root_.commutator W) = p ∨ p ∣ Nat.card (_root_.commutator W) := by
    have hdvd : Nat.card (_root_.commutator W) ∣ p ^ k := hk ▸ Subgroup.card_subgroup_dvd_card _
    obtain ⟨i, hi, hi'⟩ := (Nat.dvd_prime_pow hp.out).1 hdvd
    have hi0 : i ≠ 0 := by
      rintro rfl
      exact hne (Subgroup.eq_bot_of_card_eq _ (by simpa using hi'))
    exact Or.inr (hi' ▸ dvd_pow_self p hi0)
  have hpc : p ≤ Nat.card (_root_.commutator W) := by
    rcases hcard with h | h
    · exact h.ge
    · exact Nat.le_of_dvd Nat.card_pos h
  have hle : Nat.card (_root_.commutator W) ≤ Nat.card (center W) := Subgroup.card_le_of_le hcomW
  have hcenp : Nat.card (center W) = p := le_antisymm hcen (hpc.trans hle)
  have hceq : _root_.commutator W = center W :=
    Subgroup.eq_of_le_of_card_ge hcomW (by omega)
  have hfr : frattini W = _root_.commutator W :=
    CFSG.Sporadic.Recognition.LyonsSims.frattini_eq_of_commutator_eq hW (_root_.commutator_def W).symm
      (fun a => by rw [hexpW a]; exact one_mem _)
  have ext : IsExtraspecial p W :=
    ⟨hp.out, inferInstance, hW, hceq.symm, hfr.symm, hcenp⟩
  obtain ⟨z, hz, hzo⟩ := ext.exists_zpowers_eq_center
  have hnd : (ext.commForm hz hzo).Nondegenerate := by
    haveI : Module.Finite (ZMod p) ext.QuotientCenter := Module.Finite.of_finite
    exact LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
      (IsExtraspecial.commForm_separatingLeft hz hzo)
  -- elements of the centre of `W` are central in `P`
  have hcenP : ∀ v : W, v ∈ center W → (v : P) ∈ Subgroup.center P := by
    intro v hv
    rw [← hceq] at hv
    have : _root_.commutator W ≤ (Subgroup.center P).comap W.subtype := by
      rw [_root_.commutator_def]
      exact Subgroup.commutator_le.2 fun a _ b _ => hc a a.2 b
    exact this hv
  intro x
  have hcx : ∀ v : W, ⁅x, (v : P)⁆ ∈ Subgroup.center P := fun v => by
    rw [← commutatorElement_inv]
    exact inv_mem (hc v v.2 x)
  have hxW : ∀ v : W, ⁅x, (v : P)⁆ ∈ W := fun v => by
    have := mul_mem ((inferInstance : W.Normal).conj_mem _ v.2 x) (inv_mem v.2)
    simpa [commutatorElement_def, mul_assoc] using this
  let g1 : W →* W :=
    { toFun := fun v => ⟨⁅x, (v : P)⁆, hxW v⟩
      map_one' := by apply Subtype.ext; simp
      map_mul' := fun v v' => by
        apply Subtype.ext
        have h := mem_center_iff.1 (hcx v') ((v : P)⁻¹)
        change ⁅x, (v : P) * v'⁆ = ⁅x, (v : P)⁆ * ⁅x, (v' : P)⁆
        calc ⁅x, (v : P) * v'⁆ = x * v * x⁻¹ * (⁅x, (v' : P)⁆ * (v : P)⁻¹) := by
              simp only [commutatorElement_def]; group
          _ = x * v * x⁻¹ * ((v : P)⁻¹ * ⁅x, (v' : P)⁆) := by rw [← h]
          _ = ⁅x, (v : P)⁆ * ⁅x, (v' : P)⁆ := by simp only [commutatorElement_def]; group }
  have hg1c : ∀ v : W, g1 v ∈ center W := fun v => by
    rw [mem_center_iff]
    intro u
    apply Subtype.ext
    exact mem_center_iff.1 (hcx v) u
  have hg1z : ∀ v : W, g1 v ∈ zpowers z := fun v => hz ▸ hg1c v
  let g2 : W →* Multiplicative (ZMod p) :=
    { toFun := fun v => Multiplicative.ofAdd (zmodLog p z (g1 v))
      map_one' := by
        change Multiplicative.ofAdd (zmodLog p z (g1 1)) = 1
        rw [map_one, zmodLog_one hzo]; rfl
      map_mul' := fun v v' => by
        change Multiplicative.ofAdd (zmodLog p z (g1 (v * v'))) = _
        rw [map_mul, zmodLog_mul hzo (hg1z v) (hg1z v')]; rfl }
  have hg2 : center W ≤ g2.ker := by
    intro v hv
    rw [MonoidHom.mem_ker]
    have : g1 v = 1 := by
      apply Subtype.ext
      have h := hcenP v hv
      exact commutatorElement_eq_one_iff_mul_comm.2 (mem_center_iff.1 h x)
    change Multiplicative.ofAdd (zmodLog p z (g1 v)) = 1
    rw [this, zmodLog_one hzo]; rfl
  let φf : ext.QuotientCenter → ZMod p := fun u =>
    Multiplicative.toAdd (g2 (Function.surjInv ext.proj_surjective u))
  have hφproj : ∀ a : W, φf (ext.proj a) = Multiplicative.toAdd (g2 a) := by
    intro a
    have h := Function.surjInv_eq ext.proj_surjective (ext.proj a)
    rw [ext.proj_eq_proj_iff] at h
    have := hg2 h
    rw [MonoidHom.mem_ker, map_mul, map_inv] at this
    exact congrArg Multiplicative.toAdd (inv_mul_eq_one.1 this)
  have hφadd : ∀ u v, φf (u + v) = φf u + φf v := fun u v => by
    obtain ⟨a, rfl⟩ := ext.proj_surjective u
    obtain ⟨b, rfl⟩ := ext.proj_surjective v
    rw [← ext.proj_mul, hφproj, hφproj, hφproj, map_mul]; rfl
  let φl : Module.Dual (ZMod p) ext.QuotientCenter :=
    { toFun := φf
      map_add' := hφadd
      map_smul' := fun c u => by
        have h := map_nsmul (AddMonoidHom.mk' φf hφadd) c.val u
        rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_val, ZMod.cast_id] at h
        simpa using h }
  set u0 := ((ext.commForm hz hzo).toDual hnd).symm φl with hu0
  have huv : ∀ v, ext.commForm hz hzo u0 v = φf v := by
    intro v
    rw [← LinearMap.BilinForm.toDual_def hnd, hu0, LinearEquiv.apply_symm_apply]
    rfl
  obtain ⟨w, hw⟩ := ext.proj_surjective u0
  refine ⟨(w : P), w.2, fun v hv => ?_⟩
  have h1 := huv (ext.proj ⟨v, hv⟩)
  rw [← hw, IsExtraspecial.commForm_apply_proj_eq_iff hz hzo] at h1
  have h2 : φf (ext.proj ⟨v, hv⟩) = zmodLog p z (g1 ⟨v, hv⟩) := hφproj _
  rw [h2, pow_val_zmodLog hzo (hg1z _)] at h1
  have := congrArg Subtype.val h1
  have e1 : ((g1 ⟨v, hv⟩ : W) : P) = ⁅x, v⁆ := rfl
  rw [e1] at this
  exact this.trans rfl

end NikolovSegal.RelComm
