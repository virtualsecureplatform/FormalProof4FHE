module
public import FormalProof4FHE.HasteBoots.HayateJointView

@[expose] public section
/-! Typed joint proof after the length checks in projected/joint.rs.
The first transition authenticates a group of base trees. The remaining
transitions and the terminal table use the common extension verifier.
The verifier operates on the supplied hash and tape, independently of
the recorded database. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Wire Wire.Replay HayateDesign PublicCoin NativeFields
open NativeRootMessage (Digest)
open HayateGoldSix (K)
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1024

namespace Verifier

structure Packet (i : Fin 6) {q : Plan K} (tail : Route q) where
  width : Fin 1024
  layout : Layout (width.val + 1)
  key : Bytes
  roots : ℕ → Digest
  point : Point i
  targets : Scales (width.val + 1) Ext
  answers : Answers i (width.val + 1)
  base : layout.Openings
  replies : q.Replies
  polys : Fin q.d → Poly2 K
  suffix : Body tail

namespace Packet
variable {i : Fin 6} {a : Setup} {q : Plan K} {tail : Route q}
    {l : Plan.Layout (P a i) q}
    (pf : Packet i tail) (src : Source Response (.step l tail))
    (enc : (Route.step l tail).Format Goldilocks) (api : Backend) (f : Feed)

def style (H : Hash) : Metadata :=
  ⟨.direct,fun j => match j with | 0 => H pf.key | k+1 => pf.roots k⟩

def baseCursor (H : Hash) (rest : SetupTail) (role : Bool) : Cursor :=
  let key := setupInput role (rest role)
  ⟨H key,[key,pf.key],[]⟩

def start (H : Hash) (rest : SetupTail) (role : Bool) :=
  Cursor.feed H (pf.baseCursor H rest role)
    (header (i := i) (H pf.key) pf.point pf.targets)

def inspect (mix : Scales (pf.width.val+1) Ext) (ids : Fin (stage i).draws → Col i) (s : Cursor)
    (k : (Col i → Ext) → Cursor → Outcome) : Outcome :=
  match pf.layout.authenticate (i := i) api pf.base ids with
  | none => .reject
  | some keys => k (pf.layout.observe (i := i) pf.base ids mix) (s.record keys)

def transition (z : Samples i Ext) (mix : Scales (pf.width.val+1) Ext) (s : Cursor) : Outcome :=
  let style := pf.style api.hash
  let v := firstView a i pf.point pf.targets z pf.answers mix
  let t := Cursor.feed api.hash s [⟨8,List.ofFn (style.roots 1)⟩]
  sample api.hash f t [request 3 (q.m*q.t)] (first (s := tail) src.steps.2).points.read fun u t' =>
    let a' := Cursor.feed api.hash t' [fieldFrame 6 (flatten pf.replies)]
    sample api.hash f a' [request 4 (P a i).count] src.steps.1.ids.read fun ids t'' =>
      pf.inspect api mix ids t'' fun y w =>
        sample api.hash f w (batchFrames (v.sparse y) ids) (src.steps.1.coeff ids).read fun β w' =>
          scalars api.hash f src.coin q.d w' (v.batch y ids β) pf.polys fun γ value =>
            verifyBody api f style src.coin tail enc.2 src.steps.2 pf.suffix (sexticFmt q) 1
              (v.advanceView enc.1.val enc.1.property y ids β u pf.replies γ value)

def run (s : Cursor) : Outcome :=
  sample api.hash f s [request 3 ((P a i).m*(P a i).t)] src.steps.1.points.read fun z t =>
    let u := Cursor.feed api.hash t [fieldFrame 6 (flat pf.answers)]
    sample api.hash f u [request 7 (pf.width.val+1)] ((standard a).draw pf.width).read
      (pf.transition src enc api f z)

def verify (rest : SetupTail) (role : Bool) :=
  pf.run src enc api f (pf.start api.hash rest role)

def points (s : Cursor) :=
  f.get src.steps.1.points.read
    (Cursor.feed api.hash s [request 3 ((P a i).m*(P a i).t)]).state

def claim (b : Registry) : Selected i 1024 :=
  ⟨pf.width,pf.layout.source i b.cache,pf.point,pf.targets⟩

def found (role : Bool) (b : Registry) :=
  ∃ z, points src api f (pf.start api.hash b.rest role) = some z ∧
    success liveRoots a i (pf.layout.source i b.cache) (weights i pf.point)
      pf.targets z pf.answers

end Packet
end Verifier

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
