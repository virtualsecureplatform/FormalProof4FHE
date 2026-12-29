module
public import FormalProof4FHE.HasteBoots.HayateRustSource.SwitchesLookup
public import FormalProof4FHE.HasteBoots.HayateRustRegisterView

@[expose] public section
-- Generated from normal control flow by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource

set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

namespace lookup
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end lookup

namespace stacked
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end stacked

namespace algebra
def tags : HayateRustRegisterView.Views
  | 7 => .disc
  | 31 => .truth
  | 95 => .truth
  | 99 => .truth
  | 104 => .truth
  | 112 => .truth
  | 156 => .disc
  | 301 => .truth
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end algebra

namespace stackedAlgebra
def tags : HayateRustRegisterView.Views
  | 7 => .disc
  | 31 => .truth
  | 95 => .truth
  | 99 => .truth
  | 104 => .truth
  | 112 => .truth
  | 156 => .disc
  | 301 => .truth
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end stackedAlgebra


end FormalProof4FHE.HasteBoots.HayateRustSource
