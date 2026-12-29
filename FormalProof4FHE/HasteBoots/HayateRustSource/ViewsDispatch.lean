module
public import FormalProof4FHE.HasteBoots.HayateRustSource.SwitchesDispatch
public import FormalProof4FHE.HasteBoots.HayateRustRegisterView

@[expose] public section
-- Generated from normal control flow by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource

set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

namespace plainEntry
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end plainEntry

namespace liftEntry
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end liftEntry

namespace dispatch
def tags : HayateRustRegisterView.Views
  | 60 => .disc
  | 61 => .disc
  | 66 => .truth
  | 117 => .truth
  | 135 => .truth
  | 327 => .truth
  | 368 => .truth
  | 387 => .disc
  | 388 => .disc
  | 389 => .disc
  | 393 => .truth
  | 397 => .truth
  | 480 => .disc
  | 511 => .truth
  | 525 => .disc
  | 556 => .truth
  | 572 => .disc
  | 803 => .truth
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end dispatch

namespace plainEntryTrait
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end plainEntryTrait

namespace liftEntryTrait
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end liftEntryTrait


end FormalProof4FHE.HasteBoots.HayateRustSource
