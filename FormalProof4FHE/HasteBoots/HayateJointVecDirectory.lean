module
public import FormalProof4FHE.HasteBoots.HayateJointVecEntry
public import FormalProof4FHE.HasteBoots.HayateJointResolve

@[expose] public section
/-! The checked directory and the actual bincode bytes supplied
to the child transcript. Keep raw target limbs in the seed even when
the projected transcript later normalizes them. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Wire Wire.Replay PublicCoin HayateDesign NativeFields
open WhirMultiProof (Raw baseValue)
open NativeRootMessage (Digest)
open HayateGoldSix (K)
open Rust (Vec Round elems takeN)
set_option maxRecDepth 20000
set_option maxHeartbeats 1700000
set_option exponentiation.threshold 1024

namespace Vectors
variable {a : Setup} {i : Fin 6} {w : Fin 1024} {p q : Plan K}

open WhirTableSlots (Tables)
open HayatePayload (Stream)
open Verifier (P Sent)
variable {t cap dense : ℕ}

structure Pending (t : ℕ) (w : Fin 1024) where
  ctx : Digest
  commitments : Fin t → Digest
  counts : Fin t → ℕ
  total : ∑ j, counts j = w.val+1
  point : Vec Sextic
  pre : Stream

variable (d : Pending t w) (pf : Proof)

def tables : Tables t where
  ctx := d.ctx
  rows := d.counts
  commit := d.commitments
  desc j := ⟨takeN t 0 pf.directory.trees.val j,takeN t 0 pf.directory.slots.val j,
    takeN t 0 pf.directory.sizes.val j⟩

def payload : Seed.Payload :=
  (pf.directory.trees,pf.directory.slots,pf.directory.sizes,d.point,pf.targets)

structure Dimensions (cap : ℕ) : Prop where
  trees : pf.directory.trees.val.length = t
  slots : pf.directory.slots.val.length = t
  sizes : pf.directory.sizes.val.length = t
  targets : pf.targets.val.length = ∑ j, d.counts j
  checks : Directory.Checks (tables d pf) cap

variable {d pf}

namespace Dimensions
variable (h : Dimensions d pf cap)

include h in
theorem fit : t < 2^64 := h.trees ▸ pf.directory.trees.property

theorem serialized : Seed.pack (tables d pf) h.fit d.point pf.targets = payload d pf := by
  have list {X : Type} (x : X) (xs : Vec X) (len : xs.val.length = t) :
      Seed.listOf h.fit (takeN t x xs.val) = xs := Subtype.ext (Rust.takeN_order _ len)
  exact Prod.ext (list _ _ h.trees) (Prod.ext (list _ _ h.slots) (Prod.ext (list _ _ h.sizes) rfl))

include h in
theorem valid : WhirTableSlots.Valid (tables d pf) cap := Directory.valid _ h.checks

def layout : Layout (w.val+1) :=
  cast (congrArg Layout d.total) (Directory.layout (tables d pf) h.valid)

theorem assemble : Seed.result (tables d pf) h.valid = ⟨_,h.layout⟩ := by
  have transport {m n : ℕ} (e : m = n) (x : Layout m) :
      (⟨m,x⟩ : Seed.Output) = ⟨n,cast (congrArg Layout e) x⟩ := by
    subst n
    rfl
  exact transport d.total _

def claim : Claim w where
  layout := h.layout
  key := Seed.key d.pre (payload d pf)
  point := d.point.val
  targets := pf.targets.val
  size := h.targets.trans d.total

theorem sent {tail : Route q} (ok : preflight i tail h.claim pf.authentication)
    (ann : Verifier.announced dense d.pre (tables d pf) h.fit d.point)
    (valid : ∀ f ∈ Seed.stream d.pre (payload d pf), TranscriptFrame.Valid f) :
    Nonempty (Sent dense (packet i tail h.claim pf.authentication) (tables d pf) cap) := by
  obtain ⟨pt,tg,_⟩ := answers _ _ _ _ ok
  refine ⟨⟨d.pre,h.fit,d.point,pf.targets,pt.symm,tg.symm,h.checks,h.assemble,ann,?_,?_⟩⟩
  · rw [h.serialized]
    exact valid
  rw [h.serialized]
  rfl

end Dimensions
end Vectors

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
