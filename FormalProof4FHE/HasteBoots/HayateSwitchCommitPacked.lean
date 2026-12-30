module
public import FormalProof4FHE.HasteBoots.HayateSwitchCommitPairs

@[expose] public section
/-! Dispatch in the pinned release selects the eight-node routine. The
argument and result array conversions are executed on either side of
its call. The level and the base parent index pass unchanged. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

open InputIndexedOracle (Byte)
open NativeRootMessage (Digest)
open Wire
open Wire.Replay.Honest (root input)
open Source.Code (Entry Path Total)
namespace Commit

namespace Node
open WhirMultiProof (node)
open TranscriptFrame (littleEndian)

abbrev Tagged := ℕ → ℕ → V → Option V
abbrev Convert := V → Option V

def outputs (H : Hash) (l i : ℕ) (xs : Children) (j : ℕ) :=
  H (node l (i+j) (xs (2*j),xs (2*j+1)))

def Correct (t : Tagged) (H : Hash) :=
  ∀ l i, l < 256 → i+8 ≤ 2^32 → ∀ xs,
    t l i (paired rawDigest xs) = some (array 8 (rawDigest ∘ outputs H l i xs))

def packVM (u : Convert) (t : Tagged) (v : Convert) : VM :=
  Code.plain fun id args =>
    match id,args with
    | 835,[env] => u (env.field 0)
    | 836,[.word l,.word i,pairs] => t l i pairs
    | 837,[env] => v (env.field 0)
    | _,_ => none

def packed (t : Tagged) (l i : ℕ) (pairs : V) :=
  Code.evaluate (packVM unwrap t wrap) Code.treePacked 5 [.word l,.word i,pairs]

namespace Dispatch

abbrev p := Code.treePacked
def start (l i : ℕ) (pairs : V) : Frame :=
  ⟨4,[(1,.word l),(2,.word i),(6,pairs)],()⟩

def done (a : V) : Frame := ⟨8,[(9,a)],()⟩

variable (u : Convert) (t : Tagged) (v : Convert) {l i : ℕ} {a b : V}

theorem prepare (l i : ℕ) (ok : u a = some b) :
    (start l i b).has (Code.invoke (packVM u t v) p 2 [.word l,.word i,a] ()) := by
  let m := Code.before (packVM u t v) p 1 [.word l,.word i,a] ()
  change (start l i b).has (Code.resume 6 4 ((u a).map (·,m)))
  rw [ok]
  exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem dispatch (g : Store) (ok : t l i (.vector 8 g) = some b) :
    Path (packVM u t v) p (start l i (.vector 8 g)) 1 (done b) := by
  intro bank
  let m := (start l i (.vector 8 g)).before (packVM u t v) p bank 0
  change (done b).has (Code.resume 9 8 ((t l i (.vector 8 g)).map (·,m)))
  rw [ok]
  exact ⟨rfl,rfl,rfl,trivial⟩

theorem result (ok : v a = some b) :
    Total (packVM u t v) p (done a) 2 (fun r _ => r = b) := by
  intro bank
  let m := (done a).before (packVM u t v) p bank 0
  refine ⟨b,(),?_,rfl⟩
  rw [show 2 = 1+1 from rfl,Machine.run_add]
  change (packVM u t v).run p (Code.resume 0 11 ((v a).map (·,m))) 1 = _
  rw [ok]
  rfl

end Dispatch

theorem packed_eq {t : Tagged} {H : Hash} (ok : Correct t H)
    {l i : ℕ} (hl : l < 256) (hi : i+8 ≤ 2^32) (xs : Children) :
    packed t l i (paired digest xs) = some (array 8 (digest ∘ outputs H l i xs)) := by
  have a := Dispatch.prepare unwrap t wrap l i (unwrap_eq xs)
  have b := Dispatch.dispatch unwrap t wrap _ (ok l i hl hi xs)
  have c := Dispatch.result unwrap t wrap (wrap_eq (outputs H l i xs))
  obtain ⟨r,s,h,rfl⟩ := (c.after b (le_refl _)).use a
  unfold packed Code.evaluate Code.eval
  rw [show 5 = 2+(1+2) from rfl,Code.invoke_add,h]
  rfl

end Node

end Commit
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
