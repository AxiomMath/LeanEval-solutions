module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.SR.F4Iface
public import CFSG.LieType.Ree.LargeReeInvolutionCentralizersRankOne
public import CFSG.LieType.Chevalley.CoordinateFieldFixedSubgroup
public import CFSG.LieType.Ree.SmallReeOuterThreeKernel

/-!
# Node `lf-SR-F4-sz`: the Suzuki subgroup of `²F₄(2^{2a+1})`
-/

public noncomputable section

namespace NikolovSegal.Quasisimple.LargeField.SR

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree
  CFSG.SectionRank.LargeRee CFSG.LieType.Ree.LargeReeInvolution
  CFSG.SignalizerFunctorTheorem.NearModels.Suzuki CFSG.LieType.Steinberg CFSG.LieType.Steinberg.Adjoint

section F4Z

variable {a : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]

theorem f4z_exists (σ : K ≃+* K) (x : reeFixed ReeTag.F4 K a) :
    ∃ y : reeFixed ReeTag.F4 K a, reeFixedEmb K a y =
      Units.map (entrywiseHom σ.toRingHom) (reeFixedEmb K a x) := by
  have hx : reeFixedEmb K a x ∈ ReeTag.F4.reeGamma K a := by
    rw [← map_reeFixed_eq_reeGamma]
    exact ⟨x.1, x.2, rfl⟩
  have h := ReeTag.exactEntrywiseAut_mem_reeGamma (a := a) (t := ReeTag.F4) σ hx
  rw [← map_reeFixed_eq_reeGamma] at h
  obtain ⟨y, hy, hyx⟩ := h
  exact ⟨⟨y, hy⟩, hyx⟩

theorem f4z_vMat (σ : K ≃+* K) {g y : adjointGroup ReeTag.F4.tag K}
    (h : (y : ModGL ReeTag.F4.tag K) = Units.map (entrywiseHom σ.toRingHom) (g : ModGL _ K)) :
    vMat y = (vMat g).map σ := by
  ext i j
  have e : endHom K y = entrywise σ.toRingHom (endHom K g) := by
    have := congrArg (fun u : ModGL ReeTag.F4.tag K => (u.val : Module.End K (RootModule ReeTag.F4.tag K))) h
    exact this
  simp only [vMat, blockMat, Matrix.of_apply, Matrix.map_apply]
  rw [e, entrywise_single]
  rfl

theorem f4z_emb_reeTorusHom (hK : Nat.card K = ReeTag.F4.prime ^ (2 * a + 1))
    {j : Fin ReeTag.F4.tag.rank} (hj : j ∈ ReeTag.F4.longSet) (u : Kˣ) :
    reeFixedEmb K a (reeTorusHom a hK hj u) =
      torusElt ReeTag.F4.tag K j u * torusElt ReeTag.F4.tag K (ReeTag.F4.perm j)
        (u ^ (ReeTag.F4.prime ^ a)) :=
  rfl

theorem f4z_map_torus (σ : K ≃+* K) (hK : Nat.card K = ReeTag.F4.prime ^ (2 * a + 1))
    {j : Fin ReeTag.F4.tag.rank} (hj : j ∈ ReeTag.F4.longSet) (u : Kˣ) :
    Units.map (entrywiseHom σ.toRingHom) (reeFixedEmb K a (reeTorusHom a hK hj u)) =
      reeFixedEmb K a (reeTorusHom a hK hj (Units.map σ.toRingHom.toMonoidHom u)) := by
  rw [f4z_emb_reeTorusHom, f4z_emb_reeTorusHom, map_mul, entrywise_torusElt, entrywise_torusElt,
    map_pow]

theorem f4z_emb_relNrep :
    reeFixedEmb K a (relNrepHom K a (blockGen 1)) =
      canonicalRep (coxeterSystem ReeTag.F4.tag) K (ReeTag.F4.blockElt (fi 1)) :=
  rfl

theorem f4z_map_r2 (hK : Nat.card K = ReeTag.F4.prime ^ (2 * a + 1)) (σ : K ≃+* K)
    {g : reeFixed ReeTag.F4 K a} (hg : g ∈ r2 K a hK) :
    Units.map (entrywiseHom σ.toRingHom) (reeFixedEmb K a g) ∈
      (r2 K a hK).map (reeFixedEmb K a) := by
  let f : reeFixed ReeTag.F4 K a →* ModGL ReeTag.F4.tag K :=
    (Units.map (entrywiseHom σ.toRingHom)).comp (reeFixedEmb K a)
  have key : r2 K a hK ≤ ((r2 K a hK).map (reeFixedEmb K a)).comap f := by
    refine r2_le hK (fun x hx => ?_) (fun u => ?_) ?_
    · have hx' : x ∈ blockX (K := K) a 1 := hx
      have h1 : reeFixedEmb K a x ∈ ReeTag.F4.reeFixedOrbitUnipotent K a ⟨1, by decide⟩ := by
        rw [← map_blockX_one]
        exact ⟨x, hx', rfl⟩
      obtain ⟨hU, hΓ⟩ := Subgroup.mem_inf.1 h1
      have h2 : Units.map (entrywiseHom σ.toRingHom) (reeFixedEmb K a x) ∈
          ReeTag.F4.reeFixedOrbitUnipotent K a ⟨1, by decide⟩ :=
        Subgroup.mem_inf.2 ⟨entrywise_mem_rootSpan hU,
          ReeTag.exactEntrywiseAut_mem_reeGamma σ hΓ⟩
      rw [← map_blockX_one] at h2
      obtain ⟨z, hz, hzz⟩ := h2
      exact ⟨z, blockX_le_r2 hK hz, hzz⟩
    · refine ⟨reeTorusHom a hK fi_one_mem_longSet (Units.map σ.toRingHom.toMonoidHom u),
        blockT_le_r2 hK ⟨_, rfl⟩, ?_⟩
      exact (f4z_map_torus σ hK fi_one_mem_longSet u).symm
    · refine ⟨relNrepHom K a (blockGen 1), relNrepHom_mem_r2 hK, ?_⟩
      change reeFixedEmb K a (relNrepHom K a (blockGen 1)) =
        Units.map (entrywiseHom σ.toRingHom) (reeFixedEmb K a (relNrepHom K a (blockGen 1)))
      rw [f4z_emb_relNrep, entrywise_canonicalRep]
  obtain ⟨z, hz, hzz⟩ := key hg
  exact ⟨z, hz, hzz⟩

/-- The inclusion `r2 → Γ`. -/
@[expose] def f4z_incl (hK : Nat.card K = ReeTag.F4.prime ^ (2 * a + 1)) :
    r2 K a hK →* ReeTag.F4.reeGamma K a :=
  ((reeFixedEmb K a).comp (r2 K a hK).subtype).codRestrict (ReeTag.F4.reeGamma K a)
    fun g => by
      rw [← map_reeFixed_eq_reeGamma]
      exact ⟨g.1.1, g.1.2, rfl⟩

theorem f4z_coe_incl (hK : Nat.card K = ReeTag.F4.prime ^ (2 * a + 1)) (g : r2 K a hK) :
    ((f4z_incl hK g : ReeTag.F4.reeGamma K a) : ModGL ReeTag.F4.tag K) =
      reeFixedEmb K a (g : reeFixed ReeTag.F4 K a) :=
  rfl

end F4Z

section Main

variable {a : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]

theorem f4_sz_hom_pf (ha : 1 ≤ a) (hK : Nat.card K = 2 ^ (2 * a + 1)) :
    ∃ ι : suzukiGroup a K →* ReeTag.F4.reeGamma K a,
      (∀ (σ : K ≃+* K) (x : suzukiGroup a K),
        ι (szFieldAut a K σ x) = ReeTag.F4.reeGammaFieldAut K a σ (ι x)) ∧
        F4Fact a K 1 ι.range := by
  let e := r2EquivSuzuki K a hK ha
  refine ⟨(f4z_incl hK).comp e.symm.toMonoidHom, ?_, ?_⟩
  · intro σ x
    obtain ⟨y, rfl⟩ := e.surjective x
    obtain ⟨y', hy'r, hy'⟩ := f4z_map_r2 hK σ y.2
    have hv : vMat ((y' : reeFixed ReeTag.F4 K a) : adjointGroup ReeTag.F4.tag K) =
        (vMat ((y.1 : reeFixed ReeTag.F4 K a) : adjointGroup ReeTag.F4.tag K)).map σ :=
      f4z_vMat σ hy'
    have h1 : e ⟨y', hy'r⟩ = szFieldAut a K σ (e y) := Subtype.ext (Units.ext (by
      rw [coe_szFieldAut]
      exact hv))
    rw [← h1]
    refine Subtype.ext ?_
    rw [ReeTag.coe_reeGammaFieldAut]
    change reeFixedEmb K a ((e.symm (e ⟨y', hy'r⟩) : r2 K a hK) : reeFixed ReeTag.F4 K a) =
      Units.map (entrywiseHom σ.toRingHom)
        (reeFixedEmb K a ((e.symm (e y) : r2 K a hK) : reeFixed ReeTag.F4 K a))
    rw [e.symm_apply_apply, e.symm_apply_apply]
    exact hy'
  · have hr : ∀ z : r2 K a hK, f4z_incl hK z ∈
        ((f4z_incl hK).comp e.symm.toMonoidHom).range := fun z =>
      ⟨e z, by
        change f4z_incl hK (e.symm (e z)) = f4z_incl hK z
        rw [e.symm_apply_apply]⟩
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun b x hx => ?_⟩
    · have h1 : (x : ModGL ReeTag.F4.tag K) ∈
          ReeTag.F4.reeFixedOrbitUnipotent K a ⟨1, by decide⟩ := hx
      rw [← map_blockX_one] at h1
      obtain ⟨z, hz, hzz⟩ := h1
      have : x = f4z_incl hK ⟨z, blockX_le_r2 hK hz⟩ := Subtype.ext hzz.symm
      rw [this]
      exact hr _
    · have hw : ReeTag.F4.fixedOrbitElement (Fin.cast rfl (1 : Fin 2)) =
          ReeTag.F4.blockElt (fi 1) := by
        rw [ReeTag.fixedOrbitElement_eq_blockElt]
        rfl
      rw [hw] at hx
      have : x = f4z_incl hK ⟨relNrepHom K a (blockGen 1), relNrepHom_mem_r2 hK⟩ :=
        Subtype.ext hx
      rw [this]
      exact hr _
    · have : x = f4z_incl hK ⟨reeTorusHom a hK fi_one_mem_longSet b,
          blockT_le_r2 hK ⟨b, rfl⟩⟩ := Subtype.ext hx
      rw [this]
      exact hr _

end Main

end NikolovSegal.Quasisimple.LargeField.SR
