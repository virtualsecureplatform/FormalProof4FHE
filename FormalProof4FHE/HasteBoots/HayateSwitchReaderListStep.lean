module
public import FormalProof4FHE.HasteBoots.HayateSwitchReaderListStart

@[expose] public section
/-! A successful child read appends exactly its returned value.
The failure path drops the accumulated vector before returning None. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

namespace Reader
open InputIndexedOracle (Byte)
open InputIndexedOracle renaming Input → Octets
open NativeUsizeMessage (Usize)
open NativeRootMessage (Digest)
open NativeFieldRepresentation (GoldWord)
open TranscriptFrame (fromLittleEndian)
open Wire (Sextic)
open Wire.Replay
open Source.Code (Entry Path Total)

namespace Lists
open NativePrefixCodec (usize Codec Vector readCount)
variable (k : Kind) (a : Item X)

def answer (xs : List X) (n : ℕ) (r : ReplyOf X) : Frame :=
  ⟨20,[(12,vec a.put xs),(16,iter (xs.length+1) n),(25,packed a.put r)],()⟩

theorem call {c : Codec X} (ok : Agrees a c) (xs : List X) (n : ℕ) (bs : Octets) :
    PathTo k a (ask a xs n bs) 1 (answer a xs n (c.read bs)) := by
  intro b
  let m := (ask a xs n bs).before (listVM a) k.body b 0
  have h : (listVM a).run k.body ((ask a xs n bs).start b) 1 =
      Code.resume 25 20 ((runOn a.run a.put bs).map (·,m)) := by
    cases k <;> rfl
  rw [h,runOn,ok.correct]
  cases k <;> exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

def ready (xs : List X) (n : ℕ) (x : X) (t : Octets) : Frame :=
  ⟨24,[(12,vec a.put xs),(16,iter (xs.length+1) n),(21,a.put x),(22,blob t)],()⟩

theorem prepare (xs : List X) (n : ℕ) (x : X) (t : Octets) :
    PathTo k a (answer a xs n (some (x,t))) 3 (ready a xs n x t) := by
  intro b
  cases k <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem save (xs : List X) (n : ℕ) (x : X) (t : Octets) :
    PathTo k a (ready a xs n x t) 2 (head a (xs ++ [x]) n t) := by
  intro b
  have len : iter (xs.length+1) n = iter (xs ++ [x]).length n := by
    rw [List.length_append]
    rfl
  cases k <;> exact ⟨rfl,rfl,rfl,grow a.put xs x,len,trivial⟩

theorem failed (xs : List X) (n : ℕ) :
    Done k a (answer a xs n none) 6 (post (readVec a.get) none) :=
  Total.returned (v := .absent) (s := ()) (fun _ => by cases k <;> rfl) rfl

def last (xs : List X) (t : Octets) : Frame := ⟨18,[(3,blob t),(12,vec a.put xs)],()⟩

theorem leave (xs : List X) (n : ℕ) (t : Octets) (len : xs.length = n) :
    PathTo k a (head a xs n t) 2 (last a xs t) := by
  intro b
  rw [show 2 = 1+1 from rfl,Machine.run_add,step]
  dsimp only
  rw [ite_eq_right (Nat.not_lt.mpr len.ge)]
  cases k <;> exact ⟨rfl,rfl,rfl,rfl,trivial⟩

def complete (xs : List X) (t : Octets) : ReplyOf (Vector X) :=
  (checked xs).map (·,t)

theorem result {c : Codec X} (ok : Agrees a c) (xs : List X) (t : Octets)
    (fits : xs.length < 2^64) :
    Done k a (last a xs t) 1 (post (readVec a.get) (complete xs t)) := by
  intro b
  have h : (readVec a.get (vec a.put xs)).bind (fun v => some (some (v,t))) =
      some (complete xs t) := by
    rw [read_vec ok.inverse,complete,checked,dite_eq_left fits]
    rfl
  cases k <;> exact ⟨_,(),rfl,h⟩

end Lists

end Reader
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
