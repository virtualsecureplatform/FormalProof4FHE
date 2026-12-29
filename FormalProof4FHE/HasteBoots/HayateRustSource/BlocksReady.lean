module
public import FormalProof4FHE.HasteBoots.HayateRustSource.Ready
public import FormalProof4FHE.HasteBoots.HayateRustMir

@[expose] public section
-- Generated from the normal ULLBC blocks by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource

set_option maxRecDepth 52000
set_option maxHeartbeats 18000000

namespace callReadyDirect
def blocks : HayateRustMir.Method :=
  ⟨true,0x1,
   [⟨0,4,0,[.live 0,.live 4,.other 4,.live 5,.other 5,.live 6,.other 6],.invoke 0 (.result ⟨1,0,0⟩) 2⟩,
    ⟨2,5,0,[],.ret none⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end callReadyDirect

namespace callReadyBatch
def blocks : HayateRustMir.Method :=
  ⟨true,0x1,
   [⟨0,4,0,[.live 0,.live 4,.other 4,.live 5,.other 5,.live 6,.other 6],.invoke 0 (.result ⟨1,0,0⟩) 2⟩,
    ⟨2,5,0,[],.ret none⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end callReadyBatch

namespace callReadyPrefix
def blocks : HayateRustMir.Method :=
  ⟨true,0x1,
   [⟨0,4,0,[.live 0,.live 4,.other 4,.live 5,.other 5,.live 6,.other 6],.invoke 0 (.result ⟨1,0,0⟩) 2⟩,
    ⟨2,5,0,[],.ret none⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end callReadyPrefix

namespace callReadyWired
def blocks : HayateRustMir.Method :=
  ⟨true,0x1,
   [⟨0,4,0,[.live 0,.live 4,.other 4,.live 5,.other 5,.live 6,.other 6],.invoke 0 (.result ⟨1,0,0⟩) 2⟩,
    ⟨2,5,0,[],.ret none⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end callReadyWired

namespace serveDirect
def blocks : HayateRustMir.Method :=
  ⟨true,0x1,
   [⟨0,4,0,[.live 0,.live 9,.live 4,.other 9,.other 4,.live 5,.live 6,.other 6,.other 5,.live 7,.other 7,.live 8,.other 8],.invoke 0 (.result ⟨1,0,0⟩) 2⟩,
    ⟨2,5,0,[],.ret none⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end serveDirect

namespace serveBatch
def blocks : HayateRustMir.Method :=
  ⟨true,0x11,
   [⟨0,12,0,[.live 0,.live 15,.live 4,.live 5,.live 6,.other 6],.invoke 5 .other 2⟩,
    ⟨2,13,0,[],.invoke 4 (.expectTrue ⟨1,0,4⟩) 4⟩,
    ⟨4,13,5,[],.bool 4 5 6 none⟩,
    ⟨5,13,0,[.live 10,.other 15,.other 10,.live 11,.live 12,.other 12,.other 11,.live 13,.other 13,.live 14,.other 14],.invoke 0 (.result ⟨2,0,10⟩) 8⟩,
    ⟨6,13,0,[.live 7,.live 8,.live 9,.other 9,.other 8],.invoke 7 .other 10⟩,
    ⟨8,13,0,[],.ret none⟩,
    ⟨10,13,0,[.result 0 1],.ret none⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end serveBatch

namespace servePrefix
def blocks : HayateRustMir.Method :=
  ⟨true,0x11,
   [⟨0,12,0,[.live 0,.live 15,.live 4,.live 5,.live 6,.other 6],.invoke 5 .other 2⟩,
    ⟨2,13,0,[],.invoke 4 (.expectTrue ⟨1,0,4⟩) 4⟩,
    ⟨4,13,5,[],.bool 4 5 6 none⟩,
    ⟨5,13,0,[.live 10,.other 15,.other 10,.live 11,.live 12,.other 12,.other 11,.live 13,.other 13,.live 14,.other 14],.invoke 0 (.result ⟨2,0,10⟩) 8⟩,
    ⟨6,13,0,[.live 7,.live 8,.live 9,.other 9,.other 8],.invoke 7 .other 10⟩,
    ⟨8,13,0,[],.ret none⟩,
    ⟨10,13,0,[.result 0 1],.ret none⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end servePrefix

namespace serveWired
def blocks : HayateRustMir.Method :=
  ⟨true,0x11,
   [⟨0,12,0,[.live 0,.live 15,.live 4,.live 5,.live 6,.other 6],.invoke 5 .other 2⟩,
    ⟨2,13,0,[],.invoke 4 (.expectTrue ⟨1,0,4⟩) 4⟩,
    ⟨4,13,5,[],.bool 4 5 6 none⟩,
    ⟨5,13,0,[.live 10,.other 15,.other 10,.live 11,.live 12,.other 12,.other 11,.live 13,.other 13,.live 14,.other 14],.invoke 0 (.result ⟨2,0,10⟩) 8⟩,
    ⟨6,13,0,[.live 7,.live 8,.live 9,.other 9,.other 8],.invoke 7 .other 10⟩,
    ⟨8,13,0,[],.ret none⟩,
    ⟨10,13,0,[.result 0 1],.ret none⟩],
    guards,sites⟩

theorem compiled : HayateRustMir.Compiles blocks method :=
  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩
end serveWired


end FormalProof4FHE.HasteBoots.HayateRustSource
