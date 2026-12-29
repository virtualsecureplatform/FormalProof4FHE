module
public import FormalProof4FHE.HasteBoots.HayateRustSource.SwitchesAssist4
public import FormalProof4FHE.HasteBoots.HayateRustRegisterView

@[expose] public section
-- Generated from normal control flow by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource

set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

namespace plainCube
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end plainCube

namespace variableStep
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end variableStep

namespace liftCube
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end liftCube

namespace hiddenCube
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end hiddenCube

namespace plainContext
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end plainContext

namespace helper69
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end helper69

namespace helper70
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

end helper70

namespace commitRoots
def tags : HayateRustRegisterView.Views
  | 1 => .truth
  | 21 => .truth
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end commitRoots

namespace quadraticSteps
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end quadraticSteps

namespace helper73
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end helper73

namespace proofOfWork
def tags : HayateRustRegisterView.Views
  | 6 => .truth
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end proofOfWork

namespace indices
def tags : HayateRustRegisterView.Views
  | 4 => .truth
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end indices

namespace extensionPath
def tags : HayateRustRegisterView.Views
  | 11 => .disc
  | 51 => .truth
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end extensionPath

namespace tablePaths
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end tablePaths

namespace liftContext
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end liftContext

namespace extensionCoin
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end extensionCoin


end FormalProof4FHE.HasteBoots.HayateRustSource
