module
public import FormalProof4FHE.HasteBoots.HayateRustSource.SwitchesAssist2
public import FormalProof4FHE.HasteBoots.HayateRustRegisterView

@[expose] public section
-- Generated from normal control flow by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource

set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

namespace multChild
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end multChild

namespace topProducts
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end topProducts

namespace startProducts
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end startProducts

namespace productLayers
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end productLayers

namespace lookupFinish
def tags : HayateRustRegisterView.Views
  | 3 => .truth
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end lookupFinish

namespace directUsed
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end directUsed

namespace helper38
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end helper38

namespace helper39
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end helper39

namespace helper40
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end helper40

namespace beginDeferred
def tags : HayateRustRegisterView.Views
  | 21 => .truth
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end beginDeferred

namespace plainGamma
def tags : HayateRustRegisterView.Views
  | 3 => .disc
  | 5 => .disc
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end plainGamma

namespace liftGamma
def tags : HayateRustRegisterView.Views
  | 3 => .truth
  | 6 => .truth
  | 14 => .disc
  | 16 => .disc
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end liftGamma

namespace helper44
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end helper44

namespace helper45
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end helper45

namespace stackedPreflight
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end stackedPreflight

namespace stackedUsed
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end stackedUsed


end FormalProof4FHE.HasteBoots.HayateRustSource
