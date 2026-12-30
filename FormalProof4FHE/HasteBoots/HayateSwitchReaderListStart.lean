module
public import FormalProof4FHE.HasteBoots.HayateSwitchReaderItem

@[expose] public section
/-! The length prefix is decoded once, before any allocation. The
loop receives a fresh empty vector and a half-open range starting at zero. -/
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

abbrev PathTo := Path (listVM a) k.body
abbrev Done := Total (listVM a) k.body

def head (xs : List X) (n : ℕ) (t : Octets) : Frame :=
  ⟨16,[(3,blob t),(12,vec a.put xs),(16,iter xs.length n)],()⟩

theorem count_call (bs : Octets) :
    Code.invoke (listVM a) k.body 1 [blob bs] () =
      Code.resume 6 2 (some (packed Cell.word
        ((usize.read bs).map fun r => (r.1.val,r.2)),
        Code.before (listVM a) k.body 0 [blob bs] ())) := by
  let m := Code.before (listVM a) k.body 0 [blob bs] ()
  have h : Code.invoke (listVM a) k.body 1 [blob bs] () =
      Code.resume 6 2 (((count bs).map (packed Cell.word)).map (·,m)) := by
    cases k <;> rfl
  rw [h,count_eq]
  rfl

theorem enter {bs t : Octets} {n : Usize} (h : usize.read bs = some (n,t)) :
    (Field.counted n.val t).has (Code.invoke (listVM a) k.body 1 [blob bs] ()) := by
  rw [count_call,h]
  exact ⟨rfl,rfl,rfl,trivial⟩

theorem miss {bs : Octets} (h : usize.read bs = none) :
    Field.missing.has (Code.invoke (listVM a) k.body 1 [blob bs] ()) := by
  rw [count_call,h]
  exact ⟨rfl,rfl,rfl,trivial⟩

theorem rejected : Done k a Field.missing 4 (post (readVec a.get) none) :=
  Total.returned (v := .absent) (s := ()) (fun _ => by cases k <;> rfl) rfl

theorem start (n : ℕ) (t : Octets) :
    PathTo k a (Field.counted n t) 5 (head a [] n t) := by
  intro b
  cases k <;> exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

def ask (xs : List X) (n : ℕ) (t : Octets) : Frame :=
  ⟨19,[(3,blob t),(12,vec a.put xs),(16,iter (xs.length+1) n)],()⟩

theorem step (xs : List X) (n : ℕ) (bs : Octets) (b : Bank Data) :
    (listVM a).run k.body ((head a xs n bs).start b) 1 =
      let m := (head a xs n bs).before (listVM a) k.body b 0
      Code.resume 17 17 (if xs.length < n then
        some (.present (.word xs.length),m.write 16 (iter (xs.length+1) n))
        else some (.absent,m)) := by
  cases k <;> rfl

theorem advance (xs : List X) (n : ℕ) (bs : Octets) (lt : xs.length < n) :
    PathTo k a (head a xs n bs) 2 (ask a xs n bs) := by
  intro b
  rw [show 2 = 1+1 from rfl,Machine.run_add,step]
  dsimp only
  rw [ite_eq_left lt]
  cases k <;> exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

end Lists

end Reader
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
