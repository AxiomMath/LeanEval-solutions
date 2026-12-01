module

public import LeanEval.Chowla.ChowlaDraft.Etale.KummerSheafBridge.Cover
public import LeanEval.Chowla.ChowlaDraft.Etale.KummerSheafBridge.Sign
public import LeanEval.Chowla.ChowlaDraft.Etale.KummerSheafBridge.Functoriality

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Bridge: the mod-ℓ reduction of the ℓ-adic sheaf of the quadratic character is the Kummer sheaf

Re-export module.  The content is split into
* `KummerSheafBridge.Cover`: the Kummer sheaf `L_G`, the sign module and the geometric fibre of the
  double cover;
* `KummerSheafBridge.Sign`: the identification of `L_G` with the lisse sheaf of the sign module and
  the bridge to `LAdicSheaf.representationSheaf` of `quadraticCoverCharacter`;
* `KummerSheafBridge.Functoriality`: square classes, tensor products and base change of `L_G`.
-/
