module
public import FormalProof4FHE.HasteBoots.HayateSwitchAccumCalls

@[expose] public section
/-! One queried column starts with its unweighted orbit term.
The capture passed to FnMut still points to the same power vector. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Finset

namespace Accum
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open Model
variable {p : Plan K}
attribute [local irreducible] win append

namespace Input

variable (s : Input p) (i : s.Rank) (us : Powers)

def leading : Power Goldilocks K :=
  ⟨s.enc.g ^ (s.index i).val,s.weight i⟩

def requested := s.atLoop (i.val+1) us 11
  [(19,.present (.pair (.word (s.index i)) (ext (s.weight i))))]

def chosen := s.atLoop (i.val+1) us 15
  [(24,ext (s.weight i)),(28,window s.enc (s.index i))]

def seeded := s.atLoop (i.val+1) us 18
  [(24,ext (s.weight i)),(25,.word (s.index i)),
    (26,.vector s.enc.width (convert ∘ Orbit.cells (s.enc.a (s.index i))))]

def pairs (j : ℕ) : V p :=
  enumerate (convert ∘ Orbit.cells (s.enc.a (s.index i))) j

def inner (j : ℕ) (pc : ℕ := 22) (extra : Live (Data p) := []) :=
  s.atLoop (i.val+1) us pc ([(24,ext (s.weight i)),(25,.word (s.index i)),
    (41,.iter s.enc.width (s.pairs i) j)] ++ extra)

theorem more : Path (s.atLoop i us) 1 (s.requested i us) := by
  intro b
  let m := (s.atLoop i us).before (vm p) Code.powers b 0
  change Code.Entry.has _ (Code.resume 19 11 (if i.val < s.S.card then
    some (.present (s.zipped i),m.write 18 (.iter s.S.card s.zipped (i.val+1)))
    else some (.absent,m)))
  rw [ite_eq_left i.isLt,zipped_eq]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem lookupUsing (op : V p → ℕ → Option (V p))
    (h : op (view s.enc) (s.index i) = some (window s.enc (s.index i))) :
    Code.Path (withWindow op) Code.powers (s.requested i us) 2 (s.chosen i us) := by
  intro b
  let m := (s.requested i us).before (withWindow op) Code.powers b 1
  change Code.Entry.has _ (Code.resume 28 15
    ((op (view s.enc) (s.index i)).map (·,m)))
  rw [h]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem lookup (ok : Orbit.Fits s.enc) : Path (s.requested i us) 2 (s.chosen i us) :=
  s.lookupUsing i us win (win_eq ok _)

theorem seed : Path (s.chosen i us) 2 (s.seeded i (us ++ [s.leading i])) := by
  intro b
  let m := (s.chosen i us).before (vm p) Code.powers b 1
  change Code.Entry.has _ (Code.resume 32 18 (show Option (V p × State p) from do
    let vs ← append (cap s.enc) (s.index i) (s.weight i) us
    some (.empty,{m with state := vs})))
  rw [append_eq]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem start_inner (ok : Orbit.Fits s.enc) :
    Path (s.atLoop i us) 9 (s.inner i (us ++ [s.leading i]) 0) := by
  refine (((s.more i us).trans (s.lookup i us ok)).trans (s.seed i us)).trans (k := 4) ?_
  exact fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Input

end Accum

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
