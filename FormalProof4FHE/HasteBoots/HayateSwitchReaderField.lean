module
public import FormalProof4FHE.HasteBoots.HayateSwitchReaderBuffer
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeReaderField

@[expose] public section
/-! The fixed-length field reader checks the degree before
requesting limbs. Its Rust try branches propagate ordinary errors,
including a truncated sequence. -/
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

def iter (i n : ℕ) : V := .iter n (fun _ => .empty) i

def range (v : V) : Option V :=
  match v.field 0,v.field 1 with
  | .word a,.word b => some (iter a b)
  | _,_ => none

def next (m : M) (p : ℕ) : Reply Data Unit :=
  match m.slots p with
  | .iter n _ i =>
    if i < n then some (.present (.word i),m.write p (iter (i+1) n))
    else some (.absent,m)
  | _ => none

def common (id : ℕ) (xs : List V) (m : M) : Reply Data Unit :=
  match id,xs with
  | 9,[.custom (.bytes bs)] => ((count bs).map (packed Cell.word)).map (·,m)
  | 10,[x] => (branch x).map (·,m)
  | 13,[x] => (range x).map (·,m)
  | 14,[.ptr p] => next m p
  | _,_ => none

def fieldVM : VM :=
  ⟨Code.sexticGlobal,fun id xs m =>
    match id,xs with
    | 62,[_] => some (.absent,m)
    | 63,[.word n] => some (.word (Words.make n),m)
    | 64,[v] => (finish v).map (·,m)
    | 65,[.custom (.bytes bs)] => ((word bs).map (packed limb)).map (·,m)
    | 66,[x] => (branch x).map (·,m)
    | _,_ => common id xs m⟩

def field : Run Sextic := execute fieldVM Code.readerField 53 readScalar

def post (get : Read X) (r : ReplyOf X) (v : V) (_ : Unit) := unpack get v = some r

theorem total {p : Body} {vm : VM} {n k : ℕ} {get : Read X} {r : ReplyOf X}
    {e : Frame} {bs : Octets} (init : e.has (Code.invoke vm p n [blob bs] ()))
    (done : Total vm p e k (post get r)) :
    execute vm p (n+k) get bs = some r := by
  obtain ⟨v,s,h,ok⟩ := done.use init
  rw [execute,Code.evaluate,Code.eval,Code.invoke_add,h]
  exact ok

namespace Field
open NativePrefixCodec (usize)

abbrev body := Code.readerField
abbrev PathTo := Path fieldVM body
abbrev Done := Total fieldVM body

def head (xs : List GoldWord) (bs : Octets) : Frame :=
  ⟨17,[(3,blob bs),(14,buf xs),(18,iter xs.length 6)],()⟩

def counted (n : ℕ) (t : Octets) : Frame :=
  ⟨2,[(6,packed Cell.word (some (n,t)))],()⟩

def missing : Frame := ⟨2,[(6,.absent)],()⟩

theorem count_call (bs : Octets) :
    Code.invoke fieldVM body 1 [blob bs] () =
      Code.resume 6 2 (some (packed Cell.word
        ((usize.read bs).map fun r => (r.1.val,r.2)),Code.before fieldVM body 0 [blob bs] ())) := by
  let m := Code.before fieldVM body 0 [blob bs] ()
  change Code.resume 6 2 (((count bs).map (packed Cell.word)).map (·,m)) = _
  rw [count_eq]
  rfl

theorem enter {bs t : Octets} {n : Usize} (h : usize.read bs = some (n,t)) :
    (counted n.val t).has (Code.invoke fieldVM body 1 [blob bs] ()) := by
  rw [count_call,h]
  exact ⟨rfl,rfl,rfl,trivial⟩

theorem miss {bs : Octets} (h : usize.read bs = none) :
    missing.has (Code.invoke fieldVM body 1 [blob bs] ()) := by
  rw [count_call,h]
  exact ⟨rfl,rfl,rfl,trivial⟩

theorem rejected : Done missing 4 (post readScalar none) :=
  Total.returned (v := .absent) (s := ()) (fun _ => rfl) rfl

theorem wrong (n : ℕ) (t : Octets) (ne : n ≠ 6) :
    Done (counted n t) 5 (post readScalar none) := by
  intro b
  let e := counted n t
  let m := e.before fieldVM body b 2
  have h : fieldVM.run body (e.start b) 3 =
      Progress.atBlock (if decide (n ≠ 6) then 8 else 9) m := rfl
  rw [show 5 = 3+2 from rfl,Machine.run_add,h,decide_eq_true ne,ite_eq_left rfl]
  exact ⟨.absent,(),rfl,rfl⟩

theorem start (t : Octets) : PathTo (counted 6 t) 6 (head [] t) := by
  intro b
  refine ⟨rfl,rfl,rfl,?_,rfl,trivial⟩
  change Cell.vector 6 (fun _ => .word (Words.make 0)) = buf []
  rw [Words.make_eq,blank]

end Field

end Reader
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
