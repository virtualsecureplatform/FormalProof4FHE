module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcValidation
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceUllbcLayout
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceBlocksSurface

@[expose] public section
-- Generated from release ULLBC by scripts/check-hayate-joint-surface.py.
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

open HayateRustUllbc HayateRustUllbcProjection
set_option maxRecDepth 62000
set_option maxHeartbeats 38000000

namespace callDirect
def ullbc : Body :=
  ⟨0,4,[609,612,615,618,621,622,623,624,625],
  [⟨0,[.live 0,.live 5,.assign (.slot 5 622) (.ref .shared (.deref (.slot 1 612) 1) (.lit (.unit) 603)),.live 6,.assign (.slot 6 623) (.ref .shared (.deref (.slot 2 615) 394) (.lit (.unit) 603)),.live 7,.assign (.slot 7 624) (.ref .shared (.deref (.slot 3 618) 458) (.lit (.unit) 603)),.live 8,.assign (.slot 8 625) (.ref .shared (.deref (.slot 4 621) 584) (.lit (.unit) 603))],.call ⟨(.slot 0 609),(.direct 4 "snarks::packed_pbs::canonical::classical::verify_v16_with_hash"),[(.move (.slot 5 622)),(.move (.slot 6 623)),(.move (.slot 7 624)),(.move (.slot 8 625))]⟩ 2 1⟩,
   ⟨2,[.dead 8,.dead 7,.dead 6,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1],.ret⟩]⟩

def labels : Nat → Hook := fun
  | 0 => .call ⟨1,0,0⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end callDirect

namespace callBatch
def ullbc : Body :=
  ⟨1,4,[609,612,615,981,984,622,623,985,986],
  [⟨0,[.live 0,.live 5,.assign (.slot 5 622) (.ref .shared (.deref (.slot 1 612) 1) (.lit (.unit) 603)),.live 6,.assign (.slot 6 623) (.ref .shared (.deref (.slot 2 615) 394) (.lit (.unit) 603)),.live 7,.assign (.slot 7 985) (.ref .shared (.deref (.slot 3 981) 958) (.copy (.metadata (.slot 3 981) 533))),.live 8,.assign (.slot 8 986) (.ref .shared (.deref (.slot 4 984) 972) (.lit (.unit) 603))],.call ⟨(.slot 0 609),(.direct 5 "snarks::packed_pbs::canonical::classical::verify_batch_v16_with_hash"),[(.move (.slot 5 622)),(.move (.slot 6 623)),(.move (.slot 7 985)),(.move (.slot 8 986))]⟩ 2 1⟩,
   ⟨2,[.dead 8,.dead 7,.dead 6,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1],.ret⟩]⟩

def labels : Nat → Hook := fun
  | 0 => .call ⟨1,0,0⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end callBatch

namespace callPrefix
def ullbc : Body :=
  ⟨2,4,[609,612,615,981,1029,622,623,985,1030],
  [⟨0,[.live 0,.live 5,.assign (.slot 5 622) (.ref .shared (.deref (.slot 1 612) 1) (.lit (.unit) 603)),.live 6,.assign (.slot 6 623) (.ref .shared (.deref (.slot 2 615) 394) (.lit (.unit) 603)),.live 7,.assign (.slot 7 985) (.ref .shared (.deref (.slot 3 981) 958) (.copy (.metadata (.slot 3 981) 533))),.live 8,.assign (.slot 8 1030) (.ref .shared (.deref (.slot 4 1029) 1025) (.lit (.unit) 603))],.call ⟨(.slot 0 609),(.direct 6 "snarks::packed_pbs::canonical::classical::verify_v17_with_hash"),[(.move (.slot 5 622)),(.move (.slot 6 623)),(.move (.slot 7 985)),(.move (.slot 8 1030))]⟩ 2 1⟩,
   ⟨2,[.dead 8,.dead 7,.dead 6,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1],.ret⟩]⟩

def labels : Nat → Hook := fun
  | 0 => .call ⟨1,0,0⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end callPrefix

namespace callWired
def ullbc : Body :=
  ⟨3,4,[609,612,615,1112,1115,622,623,1116,1117],
  [⟨0,[.live 0,.live 5,.assign (.slot 5 622) (.ref .shared (.deref (.slot 1 612) 1) (.lit (.unit) 603)),.live 6,.assign (.slot 6 623) (.ref .shared (.deref (.slot 2 615) 394) (.lit (.unit) 603)),.live 7,.assign (.slot 7 1116) (.ref .shared (.deref (.slot 3 1112) 1097) (.lit (.unit) 603)),.live 8,.assign (.slot 8 1117) (.ref .shared (.deref (.slot 4 1115) 1108) (.lit (.unit) 603))],.call ⟨(.slot 0 609),(.direct 7 "snarks::packed_pbs::canonical::classical::verify_wired_v17_with_hash"),[(.move (.slot 5 622)),(.move (.slot 6 623)),(.move (.slot 7 1116)),(.move (.slot 8 1117))]⟩ 2 1⟩,
   ⟨2,[.dead 8,.dead 7,.dead 6,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1],.ret⟩]⟩

def labels : Nat → Hook := fun
  | 0 => .call ⟨1,0,0⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end callWired


end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
