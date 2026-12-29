module
public import FormalProof4FHE.HasteBoots.HayateRustSource.SwitchesAssist6
public import FormalProof4FHE.HasteBoots.HayateRustRegisterView

@[expose] public section
-- Generated from normal control flow by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource

set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

namespace internalNode
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end internalNode

namespace helper97
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end helper97

namespace helper98
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end helper98

namespace helper99
def tags : HayateRustRegisterView.Views
  | 6 => .disc
  | 58 => .truth
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end helper99

namespace helper100
def tags : HayateRustRegisterView.Views
  | 136 => .truth
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end helper100

namespace helper101
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end helper101

namespace helper102
def tags : HayateRustRegisterView.Views
  | 166 => .disc
  | 207 => .truth
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end helper102

namespace helper103
def tags : HayateRustRegisterView.Views
  | 136 => .truth
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end helper103

namespace helper104
def tags : HayateRustRegisterView.Views
  | 20 => .disc
  | 21 => .disc
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end helper104

namespace helper105
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end helper105

namespace helper106
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end helper106

namespace extensionFixed
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end extensionFixed

namespace tableCallback
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end tableCallback

namespace helper109
def tags : HayateRustRegisterView.Views
  | 6 => .disc
  | 58 => .truth
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end helper109

namespace helper110
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end helper110

namespace helper111
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end helper111


end FormalProof4FHE.HasteBoots.HayateRustSource
