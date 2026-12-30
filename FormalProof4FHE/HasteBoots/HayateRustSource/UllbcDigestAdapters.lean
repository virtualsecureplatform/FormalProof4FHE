module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcValidation

@[expose] public section
-- Generated from release ULLBC by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource

open HayateRustUllbc HayateRustUllbcProjection
set_option maxRecDepth 62000
set_option maxHeartbeats 38000000

def digestView : Body :=
  ⟨1486,1,[26572,58675,58677,58678],
  [⟨0,[.live 0,.live 2,.live 3,.assign (.slot 3 58678) (.ref .shared (.field (.deref (.slot 1 58675) 1221) (.adt 5 none) 0 2168) (.lit (.unit) 1353)),.assign (.slot 2 58677) (.ref .shared (.deref (.slot 3 58678) 2168) (.lit (.unit) 1353)),.assign (.slot 0 26572) (.cast (.unsize 58677 17049 64) (.move (.slot 2 58677))),.dead 3,.dead 2,.dead 1],.ret⟩]⟩
def digestEqual : Body :=
  ⟨1795,2,[2098,51104,58674,58676,58677],
  [⟨0,[.live 0,.live 3,.assign (.slot 3 58676) (.ref .shared (.field (.deref (.slot 1 51104) 1221) (.adt 5 none) 0 2168) (.lit (.unit) 1353)),.live 4,.assign (.slot 4 58677) (.ref .shared (.field (.deref (.slot 2 58674) 1221) (.adt 5 none) 0 2168) (.lit (.unit) 1353))],.call ⟨(.slot 0 2098),(.direct 2116 "core::array::equality::impl::eq"),[(.move (.slot 3 58676)),(.move (.slot 4 58677))]⟩ 2 1⟩,
   ⟨2,[.dead 4,.dead 3,.dead 2,.dead 1],.ret⟩]⟩

end FormalProof4FHE.HasteBoots.HayateRustSource
