module
public import FormalProof4FHE.HasteBoots.HayateRustSource.SwitchesPcs
public import FormalProof4FHE.HasteBoots.HayateRustRegisterView

@[expose] public section
-- Generated from normal control flow by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource

set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

namespace batchFold
def tags : HayateRustRegisterView.Views
  | 11 => .truth
  | 15 => .truth
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end batchFold

namespace batchFoldPlain
def tags : HayateRustRegisterView.Views
  | 10 => .truth
  | 14 => .truth
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end batchFoldPlain

namespace lift
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end lift

namespace plain
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end plain

namespace liftChecks
def tags : HayateRustRegisterView.Views
  | 6 => .disc
  | 15 => .truth
  | 19 => .truth
  | 23 => .truth
  | 27 => .truth
  | 31 => .truth
  | 35 => .truth
  | 39 => .truth
  | 43 => .truth
  | 48 => .truth
  | 56 => .truth
  | 133 => .truth
  | 184 => .truth
  | 200 => .truth
  | 238 => .truth
  | 288 => .disc
  | 298 => .disc
  | 319 => .truth
  | 573 => .truth
  | 899 => .truth
  | 934 => .truth
  | 940 => .truth
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end liftChecks

namespace plainChecks
def tags : HayateRustRegisterView.Views
  | 6 => .truth
  | 7 => .disc
  | 13 => .truth
  | 22 => .truth
  | 30 => .truth
  | 35 => .truth
  | 39 => .truth
  | 43 => .truth
  | 47 => .truth
  | 71 => .truth
  | 115 => .truth
  | 154 => .disc
  | 472 => .truth
  | 507 => .truth
  | 513 => .truth
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end plainChecks

namespace liftOutsideFold
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end liftOutsideFold

namespace plainOutsideFold
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end plainOutsideFold

namespace liftChecksOutsideFold
def tags : HayateRustRegisterView.Views
  | 6 => .disc
  | 288 => .disc
  | 298 => .disc
  | 573 => .truth
  | 899 => .truth
  | 940 => .truth
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end liftChecksOutsideFold

namespace plainChecksOutsideFold
def tags : HayateRustRegisterView.Views
  | 6 => .truth
  | 7 => .disc
  | 115 => .truth
  | 154 => .disc
  | 472 => .truth
  | 513 => .truth
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end plainChecksOutsideFold


end FormalProof4FHE.HasteBoots.HayateRustSource
