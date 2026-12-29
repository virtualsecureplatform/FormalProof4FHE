module
public import FormalProof4FHE.HasteBoots.HayateRustSource.SwitchesRounds
public import FormalProof4FHE.HasteBoots.HayateRustRegisterView

@[expose] public section
-- Generated from normal control flow by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource

set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

namespace plainStep
def tags : HayateRustRegisterView.Views
  | 33 => .truth
  | 40 => .truth
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end plainStep

namespace liftStep
def tags : HayateRustRegisterView.Views
  | 33 => .truth
  | 40 => .truth
  | 166 => .disc
  | 207 => .truth
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end liftStep

namespace beep
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end beep

namespace liftStepOutsideFold
def tags : HayateRustRegisterView.Views
  | 166 => .disc
  | 207 => .truth
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end liftStepOutsideFold

namespace plainStepOutsideFold
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end plainStepOutsideFold


end FormalProof4FHE.HasteBoots.HayateRustSource
