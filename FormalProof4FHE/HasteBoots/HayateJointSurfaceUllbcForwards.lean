module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcValidation
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceUllbcLayout
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceBlocksForwards

@[expose] public section
-- Generated from release ULLBC by scripts/check-hayate-joint-surface.py.
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

open HayateRustUllbc HayateRustUllbcProjection
set_option maxRecDepth 62000
set_option maxHeartbeats 38000000

namespace plainEntry
def ullbc : Body :=
  ⟨140,5,[6828,18214,21247,21254,21256,21258,6494,19449,21261,21262,21268,21269],
  [⟨0,[.live 0,.live 6,.assign (.slot 6 6494) (.ref .shared (.deref (.slot 1 18214) 0) (.lit (.unit) 603)),.live 7,.assign (.slot 7 19449) (.ref .twoPhase (.deref (.slot 2 21247) 1954) (.lit (.unit) 603)),.live 8,.assign (.slot 8 21261) (.ref .shared (.deref (.slot 3 21254) 21271) (.copy (.metadata (.slot 3 21254) 533))),.live 9,.assign (.slot 9 21262) (.ref .shared (.deref (.slot 4 21256) 7923) (.copy (.metadata (.slot 4 21256) 533))),.live 10,.assign (.slot 10 21268) (.aggregate (.data 353 (some 0)) []),.live 11,.assign (.slot 11 21269) (.ref .shared (.deref (.slot 5 21258) 583) (.lit (.unit) 603))],.call ⟨(.slot 0 6828),(.direct 454 "pcs::matrix_weighted::whir::batchfold::projected::impl::verify_deferred"),[(.move (.slot 6 6494)),(.move (.slot 7 19449)),(.move (.slot 8 21261)),(.move (.slot 9 21262)),(.move (.slot 10 21268)),(.move (.slot 11 21269))]⟩ 2 1⟩,
   ⟨2,[.dead 11,.dead 10,.dead 9,.dead 8,.dead 7,.dead 6,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1],.ret⟩]⟩

def labels : Nat → Hook := fun
  | 0 => .call ⟨1,0,0⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end plainEntry

namespace liftEntry
def ullbc : Body :=
  ⟨148,6,[6828,18214,21247,21254,21256,21343,21489,6496,21490,21493,21494,21268,21495,21496],
  [⟨0,[.live 0,.live 7,.assign (.slot 7 6496) (.ref .shared (.deref (.slot 1 18214) 0) (.lit (.unit) 603)),.live 8,.assign (.slot 8 21490) (.ref .twoPhase (.deref (.slot 2 21247) 1954) (.lit (.unit) 603)),.live 9,.assign (.slot 9 21493) (.ref .shared (.deref (.slot 3 21254) 108842) (.copy (.metadata (.slot 3 21254) 533))),.live 10,.assign (.slot 10 21494) (.ref .shared (.deref (.slot 4 21256) 7923) (.copy (.metadata (.slot 4 21256) 533))),.live 11,.live 12,.assign (.slot 12 21495) (.ref .shared (.deref (.slot 5 21343) 7898) (.copy (.metadata (.slot 5 21343) 533))),.assign (.slot 11 21268) (.aggregate (.data 353 (some 1)) [(.move (.slot 12 21495))]),.dead 12,.live 13,.assign (.slot 13 21496) (.ref .shared (.deref (.slot 6 21489) 583) (.lit (.unit) 603))],.call ⟨(.slot 0 6828),(.direct 454 "pcs::matrix_weighted::whir::batchfold::projected::impl::verify_deferred"),[(.move (.slot 7 6496)),(.move (.slot 8 21490)),(.move (.slot 9 21493)),(.move (.slot 10 21494)),(.move (.slot 11 21268)),(.move (.slot 13 21496))]⟩ 2 1⟩,
   ⟨2,[.dead 13,.dead 11,.dead 10,.dead 9,.dead 8,.dead 7,.dead 6,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1],.ret⟩]⟩

def labels : Nat → Hook := fun
  | 0 => .call ⟨1,0,0⟩
  | _ => .off

theorem projected :
    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by
  rfl
theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by
  decide +kernel
end liftEntry


end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
