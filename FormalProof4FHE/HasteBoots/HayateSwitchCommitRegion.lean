module
public import FormalProof4FHE.HasteBoots.HayateSwitchCommitLayout
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeCommitLayers

@[expose] public section
/-! Mutable range indexing and split_at_mut for the layer loop.
Both slices come from the same flat buffer. The input is read by value
and the output writes only to its own range. -/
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

namespace Walk
open Layout

abbrev Writer := ℕ → Bool → V → V → Option V

def atRange (k : ℕ) (t : V) (start stop : ℕ) : Option V := do
  let .vector n _ := t | none
  if start ≤ stop ∧ stop ≤ n then some (.custom (.slice k start (stop-start))) else none

def splitAt (k : ℕ) (t : V) (start len i : ℕ) : Option V := do
  let .vector n f := t | none
  if start + len ≤ n ∧ i ≤ len then
    pure (.pair (slice f start i) (.custom (.slice k (start+i) (len-i))))
  else none

def update (w : Writer) (l : ℕ) (wide : Bool) (xs : V) (k start len : ℕ)
    (m : Locals Data Unit) : Option (V × Locals Data Unit) := do
  let .vector n f := m.slots k | none
  if start + len ≤ n then
    let out ← w l wide xs (slice f start len)
    storeSlice m k start len out
  else none

def calls (w : Writer) : Calls Data Unit := fun id xs m =>
  match id,xs with
  | 659,[.ptr k,r] => do
    let .word start := r.field 0 | none
    let .word stop := r.field 1 | none
    (atRange k (m.slots k) start stop).map (·,m)
  | 660,[.custom (.slice k start len),.word i] =>
    (splitAt k (m.slots k) start len i).map (·,m)
  | 661,[_,.word l,.flag wide,v,.custom (.slice k start len)] =>
    update w l wide v k start len m
  | _,_ => none

def vm (w : Writer) : VM := ⟨globals,calls w⟩
abbrev p := Code.treeLayers
abbrev slot := p.locals.length

def pair (d k : ℕ) (f : Store) : V :=
  .pair (slice f (Layout.base d (k+1)) (2^(k+1))) (.custom (.slice slot (Layout.base d k) (2^k)))

theorem borrow_eq {d k : ℕ} (le : k+1 ≤ d) (f : Store) :
    atRange slot (.vector (slots d) f) (Layout.base d (k+1)) (Layout.base d k + 2^k) =
      some (.custom (.slice slot (Layout.base d (k+1)) (2^(k+1)+2^k))) := by
  have pos : 0 < 2^k := Nat.pow_pos (by decide)
  have a := Layout.next le
  have b := within (show k ≤ d by omega)
  simp only [atRange,ite_eq_left (show Layout.base d (k+1) ≤ Layout.base d k + 2^k ∧
    Layout.base d k + 2^k ≤ slots d by omega)]
  rw [show Layout.base d k + 2^k - Layout.base d (k+1) = 2^(k+1)+2^k by omega]

theorem split_eq {d k : ℕ} (le : k+1 ≤ d) (f : Store) :
    splitAt slot (.vector (slots d) f) (Layout.base d (k+1)) (2^(k+1)+2^k) (2^(k+1)) =
      some (pair d k f) := by
  have pos : 0 < 2^k := Nat.pow_pos (by decide)
  have a := Layout.next le
  have b := within (show k ≤ d by omega)
  simp only [splitAt,ite_eq_left (show Layout.base d (k+1) + (2^(k+1)+2^k) ≤ slots d ∧
    2^(k+1) ≤ 2^(k+1)+2^k by omega),a,Nat.add_sub_cancel_left]
  rfl

def Correct (w : Writer) (H : Hash) :=
  ∀ l k, l < 256 → k < 31 → ∀ (xs : ℕ → Digest) (old : Store),
    w l (decide (2^k ≥ 8)) (array (2^(k+1)) (digest ∘ xs)) (.vector (2^k) old) =
      some (array (2^k) (digest ∘ Layout.parents H l xs))

end Walk

end Commit
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
