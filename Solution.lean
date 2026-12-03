module

public import GS

public section

/-!
# Proof of the advertised statement

`GS.fejerSum_add_log_tendsto` (in `GS/Main.lean`) is the full proof; this file restates it
under the name `Challenge.lean` advertises, so Comparator can check that the statements agree.
-/

open Filter Topology Real

namespace GS

theorem fejerSum_asymptotic :
    Tendsto (fun H : ℕ => fejerSum H + Real.log H) atTop
      (𝓝 (2 - Real.eulerMascheroniConstant - Real.log (2 * π))) :=
  fejerSum_add_log_tendsto

end GS
