module
public import FormalProof4FHE.HasteBoots.HayateSwitchCommitMessage

@[expose] public section
/-! Collecting chunks uses the length obtained from the message and
the width read from the captured stage. The encoder runs once for
each full row. Its result is indexed by column for leaf construction. -/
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

namespace Rows
open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open PublicCoin Wire.Replay
open WhirMultiProof (Raw baseValue)

abbrev Encode := V → V → Option V

def rowVM (f : Encode) : VM := Code.plain fun id args =>
  match id,args with
  | 294,[p,v] => f p v
  | _,_ => none

def executeRow (f : Encode) (s v : V) :=
  Code.evaluate (rowVM f) Code.commitRow 2 [single s,single v]

theorem executeRow_eq (f : Encode) (a : Setup) (i : Fin 6) (k : ℕ) (g : Store)
    {v : V} (ok : f ((layer a i).field 0) (.vector k g) = some v) :
    executeRow f (layer a i) (.vector k g) = some v := by
  let xs := [single (layer a i),single (.vector k g)]
  let m := Code.before (rowVM f) Code.commitRow 0 xs ()
  have h : Code.invoke (rowVM f) Code.commitRow 1 xs () =
      Code.resume 0 2 ((f ((layer a i).field 0) (.vector k g)).map (·,m)) := rfl
  rw [ok] at h
  unfold executeRow Code.evaluate Code.eval
  rw [show 2 = 1+1 from rfl,Code.invoke_add,h]
  rfl

def lanes (a : Setup) (s : V) (n k : ℕ) (g : Store) :=
  if k = 0 then none else
    collect (n/k) fun r => executeRow (encode a) s (slice g (r*k) k)

theorem fit : ∀ i, width i * (stage i).K < 2^64 ∧
    (stage i).N.log2 < 32 ∧ 8 ∣ (stage i).N ∧ 24 + 8*width i < 2^63 := by
  decide +kernel

theorem crop_crop (n : ℕ) (f : Store) : crop n (crop n f) = crop n f := by
  funext i
  unfold crop
  split <;> rfl

theorem lanes_eq (a : Setup) (i : Fin 6) (msg : List Raw)
    (h : msg.length = width i * (stage i).K) :
    lanes a (layer a i) msg.length (stage i).K (original msg) =
      some (.vector (width i) (matrix (stage i).N (Honest.columns a i (Rust.source i msg)))) := by
  let c := Honest.columns a i (Rust.source i msg)
  let k := (stage i).K
  have pos := (params i).1
  have full : msg.length/k = width i := by
    rw [h]
    exact Nat.mul_div_cancel _ pos
  have eq : array (width i) (matrix (stage i).N c) =
      .vector (width i) (matrix (stage i).N c) := by
    unfold matrix array
    rw [crop_crop]
  rw [lanes,ite_eq_right (ne_of_gt pos),full,← eq]
  apply collect_eq
  intro r hr
  exact executeRow_eq _ _ _ _ _ (encode_eq a i msg ⟨r,hr⟩ h)

end Rows

end Commit
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
