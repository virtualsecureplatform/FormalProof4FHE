module
public import FormalProof4FHE.HasteBoots.HayateSwitchReaderField

@[expose] public section
/-! The fixed loop advances its iterator and consumes exactly one
raw limb on each successful step. The first failed read returns None. -/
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

namespace Field

def reading (xs : List GoldWord) (bs : Octets) (pc : ℕ) (r : V) : Frame :=
  ⟨pc,[(3,blob bs),(14,buf xs),(18,iter (xs.length+1) 6),(19,r)],()⟩

def ask (xs : List GoldWord) (bs : Octets) :=
  reading xs bs 21 (.present (.word xs.length))

def answer (xs : List GoldWord) (v : V) : Frame :=
  ⟨25,[(14,buf xs),(18,iter (xs.length+1) 6),(23,.word xs.length),(28,v)],()⟩

def store (xs : List GoldWord) (x : GoldWord) (t : Octets) : Frame :=
  ⟨31,[(14,buf xs),(18,iter (xs.length+1) 6),(25,blob t),
    (34,limb x),(35,.word xs.length)],()⟩

theorem advance (xs : List GoldWord) (bs : Octets) (lt : xs.length < 6) :
    PathTo (head xs bs) 2 (ask xs bs) := by
  intro b
  let e := head xs bs
  let m := e.before fieldVM body b 0
  have h : fieldVM.run body (e.start b) 1 = Code.resume 19 19
      (if xs.length < 6 then some (.present (.word xs.length),m.write 18 (iter (xs.length+1) 6))
        else some (.absent,m)) := rfl
  rw [show 2 = 1+1 from rfl,Machine.run_add,h,ite_eq_left lt]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem call (xs : List GoldWord) (bs : Octets) :
    PathTo (ask xs bs) 1 (answer xs (packed limb (WhirProofBytes.word.read bs))) := by
  intro b
  let m := (ask xs bs).before fieldVM body b 0
  change Entry.has _ (Code.resume 28 25 (((word bs).map (packed limb)).map (·,m)))
  rw [word_eq]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem bounds (xs : List GoldWord) (x : GoldWord) (t : Octets) (lt : xs.length < 6) :
    PathTo (answer xs (packed limb (some (x,t)))) 3 (store xs x t) := by
  intro b
  let e := answer xs (packed limb (some (x,t)))
  let m := e.before fieldVM body b 2
  have h : fieldVM.run body (e.start b) 3 =
      if decide (xs.length < 6) = true then Progress.atBlock 31 m else .stopped := rfl
  rw [h,decide_eq_true lt,ite_eq_left rfl]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem save (xs : List GoldWord) (x : GoldWord) (t : Octets) (lt : xs.length < 6) :
    PathTo (store xs x t) 1 (head (xs ++ [x]) t) := by
  intro b
  refine ⟨rfl,rfl,rfl,?_,?_,trivial⟩
  · exact write xs x lt
  · change iter (xs.length+1) 6 = iter (xs ++ [x]).length 6
    rw [List.length_append]
    rfl

theorem failed (xs : List GoldWord) :
    Done (answer xs .absent) 5 (post readScalar none) :=
  Total.returned (v := .absent) (s := ()) (fun _ => rfl) rfl

def last (xs : List GoldWord) (bs : Octets) : Frame := ⟨20,[(3,blob bs),(14,buf xs)],()⟩

theorem leave (xs : List GoldWord) (bs : Octets) (len : xs.length = 6) :
    PathTo (head xs bs) 2 (last xs bs) := by
  intro b
  rw [head,len]
  exact ⟨rfl,rfl,rfl,rfl,trivial⟩

theorem result (xs : List GoldWord) (bs : Octets) (len : xs.length = 6) :
    Done (last xs bs) 2 (post readScalar (some (Arithmetic.Coeff.raw xs,bs))) := by
  intro b
  let m := (last xs bs).before fieldVM body b 0
  rw [show 2 = 1+1 from rfl,Machine.run_add]
  change ∃ v s, fieldVM.run body (Code.resume 39 23 ((finish (buf xs)).map (·,m))) 1 =
    .returned v s ∧ _
  rw [finish_eq xs len]
  refine ⟨_,(),rfl,?_⟩
  rfl

end Field

end Reader
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
