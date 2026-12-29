module
public import FormalProof4FHE.HasteBoots.HayateRustSource.SwitchesZero
public import FormalProof4FHE.HasteBoots.HayateRustRegisterView

@[expose] public section
-- Generated from normal control flow by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource

set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

namespace zero
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end zero

namespace packedRounds
def tags : HayateRustRegisterView.Views
  | 14 => .truth
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end packedRounds

namespace packedVisits
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end packedVisits

namespace round
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end round

namespace zeroRounds
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end zeroRounds

namespace checks
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end checks


end FormalProof4FHE.HasteBoots.HayateRustSource
