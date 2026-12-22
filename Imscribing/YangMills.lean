module

import Imscribing.YangMills.ContinuumClosure
import Imscribing.YangMills.IIDPoincareContinuation
import Imscribing.YangMills.LorentzBoostAndMinkowskiFields
import Imscribing.YangMills.OSPoincareMasterDischarge
import Imscribing.YangMills.SemigroupToUnitaryGroupCFC
import Imscribing.YangMills.CanonicalLatticeBorchers4D
import Imscribing.YangMills.CanonicalFiniteVolumeBorchers4D
import Imscribing.YangMills.BalabanRGToClayMaster

/-!
YangMills — a thin shim over the five cached modules:
  YangMills.Core                        (§§1–21)
  YangMills.CubicHaar4D                 (§§23–26, 28, 32–33, 36)
  YangMills.OSCompletion                (§§22, 27, 29–31, 34–35, 37–38)
  YangMills.FeynmanKacAndStrongCoupling (§§39–44)
  YangMills.ContinuumClosure            (§45)
All declarations remain in namespace `YangMills`; nothing was renamed.
-/
