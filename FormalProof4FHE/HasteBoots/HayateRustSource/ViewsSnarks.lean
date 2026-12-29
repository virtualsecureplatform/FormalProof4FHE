module
public import FormalProof4FHE.HasteBoots.HayateRustSource.SwitchesSnarks
public import FormalProof4FHE.HasteBoots.HayateRustRegisterView

@[expose] public section
-- Generated from normal control flow by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource

set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

namespace v16
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end v16

namespace batch16
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end batch16

namespace wired
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end wired

namespace v17
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end v17

namespace general
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end general

namespace direct
def tags : HayateRustRegisterView.Views
  | 317 => .truth
  | 346 => .disc
  | 348 => .disc
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end direct

namespace fused
def tags : HayateRustRegisterView.Views
  | 15 => .truth
  | 19 => .truth
  | 23 => .truth
  | 27 => .truth
  | 31 => .truth
  | 35 => .truth
  | 189 => .truth
  | 193 => .truth
  | 207 => .truth
  | 461 => .disc
  | 463 => .disc
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end fused

namespace prefixed
def tags : HayateRustRegisterView.Views
  | 15 => .truth
  | 83 => .truth
  | 87 => .truth
  | 91 => .truth
  | 209 => .truth
  | 213 => .truth
  | 227 => .truth
  | 444 => .presence
  | 449 => .presence
  | 617 => .disc
  | 619 => .disc
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end prefixed

namespace hadamard
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end hadamard

namespace relation
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end relation

namespace accumulator
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end accumulator

namespace monomial
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end monomial

namespace prefixMono
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end prefixMono

namespace pair
def tags : HayateRustRegisterView.Views
  | 38 => .truth
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end pair

namespace batchPair
def tags : HayateRustRegisterView.Views
  | 9 => .truth
  | 13 => .truth
  | 28 => .truth
  | 31 => .truth
  | 218 => .truth
  | 241 => .truth
  | 242 => .truth
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end batchPair

namespace single
def tags : HayateRustRegisterView.Views
  | 28 => .truth
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end single

namespace batchSingle
def tags : HayateRustRegisterView.Views
  | 8 => .truth
  | 12 => .truth
  | 27 => .truth
  | 30 => .truth
  | 192 => .truth
  | 215 => .truth
  | 216 => .truth
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end batchSingle

namespace handoff
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end handoff

namespace handoffs
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end handoffs

namespace key
def tags : HayateRustRegisterView.Views
  | 317 => .truth
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end key

namespace keyBatch
def tags : HayateRustRegisterView.Views
  | _ => .separate

theorem compatible_tags :
    HayateRustRegisterView.valid tags registers producers blocks = true :=
  by decide +kernel

end keyBatch


end FormalProof4FHE.HasteBoots.HayateRustSource
