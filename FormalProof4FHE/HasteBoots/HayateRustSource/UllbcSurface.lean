module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcValidation
public import FormalProof4FHE.HasteBoots.HayateRustSource.UllbcLayout
public import FormalProof4FHE.HasteBoots.HayateRustSource.BlocksSurface

@[expose] public section
-- Generated from release ULLBC by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource

open HayateRustUllbc HayateRustUllbcProjection
set_option maxRecDepth 62000
set_option maxHeartbeats 38000000

namespace callDirect
def ullbc : Body :=
  ⟨0,4,[1357,1360,1363,1366,1369,1370,1371,1372,1373],
  [⟨0,[.live 0,.live 5,.assign (.slot 5 1370) (.ref .shared (.deref (.slot 1 1360) 830) (.lit (.unit) 1353)),.live 6,.assign (.slot 6 1371) (.ref .shared (.deref (.slot 2 1363) 1222) (.lit (.unit) 1353)),.live 7,.assign (.slot 7 1372) (.ref .shared (.deref (.slot 3 1366) 1238) (.lit (.unit) 1353)),.live 8,.assign (.slot 8 1373) (.ref .shared (.deref (.slot 4 1369) 1334) (.lit (.unit) 1353))],.call ⟨(.slot 0 1357),(.direct 8 "snarks::packed_pbs::canonical::classical::verify_v16_with_hash"),[(.move (.slot 5 1370)),(.move (.slot 6 1371)),(.move (.slot 7 1372)),(.move (.slot 8 1373))]⟩ 2 1⟩,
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
  ⟨2,4,[1357,1360,1363,1767,1770,1370,1371,1771,1772],
  [⟨0,[.live 0,.live 5,.assign (.slot 5 1370) (.ref .shared (.deref (.slot 1 1360) 830) (.lit (.unit) 1353)),.live 6,.assign (.slot 6 1371) (.ref .shared (.deref (.slot 2 1363) 1222) (.lit (.unit) 1353)),.live 7,.assign (.slot 7 1771) (.ref .shared (.deref (.slot 3 1767) 1745) (.copy (.metadata (.slot 3 1767) 827))),.live 8,.assign (.slot 8 1772) (.ref .shared (.deref (.slot 4 1770) 1759) (.lit (.unit) 1353))],.call ⟨(.slot 0 1357),(.direct 10 "snarks::packed_pbs::canonical::classical::verify_batch_v16_with_hash"),[(.move (.slot 5 1370)),(.move (.slot 6 1371)),(.move (.slot 7 1771)),(.move (.slot 8 1772))]⟩ 2 1⟩,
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
  ⟨4,4,[1357,1360,1363,1767,1839,1370,1371,1771,1840],
  [⟨0,[.live 0,.live 5,.assign (.slot 5 1370) (.ref .shared (.deref (.slot 1 1360) 830) (.lit (.unit) 1353)),.live 6,.assign (.slot 6 1371) (.ref .shared (.deref (.slot 2 1363) 1222) (.lit (.unit) 1353)),.live 7,.assign (.slot 7 1771) (.ref .shared (.deref (.slot 3 1767) 1745) (.copy (.metadata (.slot 3 1767) 827))),.live 8,.assign (.slot 8 1840) (.ref .shared (.deref (.slot 4 1839) 1835) (.lit (.unit) 1353))],.call ⟨(.slot 0 1357),(.direct 12 "snarks::packed_pbs::canonical::classical::verify_v17_with_hash"),[(.move (.slot 5 1370)),(.move (.slot 6 1371)),(.move (.slot 7 1771)),(.move (.slot 8 1840))]⟩ 2 1⟩,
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
  ⟨6,4,[1357,1360,1363,1939,1942,1370,1371,1943,1944],
  [⟨0,[.live 0,.live 5,.assign (.slot 5 1370) (.ref .shared (.deref (.slot 1 1360) 830) (.lit (.unit) 1353)),.live 6,.assign (.slot 6 1371) (.ref .shared (.deref (.slot 2 1363) 1222) (.lit (.unit) 1353)),.live 7,.assign (.slot 7 1943) (.ref .shared (.deref (.slot 3 1939) 1924) (.lit (.unit) 1353)),.live 8,.assign (.slot 8 1944) (.ref .shared (.deref (.slot 4 1942) 1935) (.lit (.unit) 1353))],.call ⟨(.slot 0 1357),(.direct 14 "snarks::packed_pbs::canonical::classical::verify_wired_v17_with_hash"),[(.move (.slot 5 1370)),(.move (.slot 6 1371)),(.move (.slot 7 1943)),(.move (.slot 8 1944))]⟩ 2 1⟩,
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


end FormalProof4FHE.HasteBoots.HayateRustSource
