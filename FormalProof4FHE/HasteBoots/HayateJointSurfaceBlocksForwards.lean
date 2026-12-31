module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceForwards
public import FormalProof4FHE.HasteBoots.HayateRustMir

@[expose] public section
-- Generated from the normal ULLBC blocks by scripts/check-hayate-joint-surface.py.
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

set_option maxRecDepth 52000
set_option maxHeartbeats 18000000

namespace plainEntry
def blocks : HayateRustMir.Method :=
  ⟨true,0x1,
   [⟨0,4,0,[.live 0,.live 6,.other 6,.live 7,.other 7,.live 8,.other 8,.live 9,.other 9,.live 10,.other 10,.live 11,.other 11],.invoke 0 (.result ⟨1,0,0⟩) 2⟩,
    ⟨2,5,0,[],.ret none⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end plainEntry

namespace liftEntry
def blocks : HayateRustMir.Method :=
  ⟨true,0x1,
   [⟨0,4,0,[.live 0,.live 7,.other 7,.live 8,.other 8,.live 9,.other 9,.live 10,.other 10,.live 11,.live 12,.other 12,.other 11,.live 13,.other 13],.invoke 0 (.result ⟨1,0,0⟩) 2⟩,
    ⟨2,5,0,[],.ret none⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end liftEntry


end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
