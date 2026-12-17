module
public import FormalProof4FHE.HasteBoots.WhirHonestPhaseReplay
public import FormalProof4FHE.HasteBoots.WhirHonestNativeReplay

@[expose] public section
/-! A finite record of the answers used by a fixed adaptive program.
The program itself determines the lengths and reconstructs the query inputs.
Reading a record makes no further oracle calls. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeReplies
open InputIndexedOracle NativeTranscript
open OracleProgram (Program run)
open WhirHonestAdaptivePlan (value)
open WhirSharedMachine (shared)
noncomputable section

def bytesOf : Observation → Input
  | .start _ => []
  | .output _ _ b | .hash _ b => b

variable {A : Type}

def decode : Program A → Input → Option A
  | .pure a, bs => if bs = [] then some a else none
  | .start _ p, bs => decode p bs
  | .read _ _ n k, bs =>
    if n ≤ bs.length then decode (k (bs.take n)) (bs.drop n) else none
  | .hash _ k, bs =>
    (NativeByteCodec.digest.read bs).bind fun b => decode (k b.1) b.2

def replies (p : Program A) (w : World) :=
  (run p w).run.2.flatMap bytesOf

theorem recover (p : Program A) (w : World) :
    decode p (replies p w) = some (run p w).run.1 := by
  induction p with
  | pure a => rfl
  | start x p ih => exact ih
  | read x i n k ih =>
    let b := bytes w x i n
    have len : b.length = n := List.length_ofFn
    change decode (.read x i n k) (b ++ replies (k b) w) = some (run (k b) w).run.1
    have take (rest : Input) : (b ++ rest).take n = b := by
      rw [← len,List.take_left]
    have drop (rest : Input) : (b ++ rest).drop n = rest := by
      rw [← len,List.drop_left]
    rw [decode,ite_eq_left (by simp [len]),take,drop]
    exact ih b
  | hash x k ih =>
    let d := sha512 w x
    change decode (.hash x k) (List.ofFn d ++ replies (k d) w) = some (run (k d) w).run.1
    rw [decode,← NativeByteCodec.digest_encode,NativeByteCodec.digest.read_encode]
    exact ih d

def record (p : Program A) := WhirPreludeReplay.observe p (List.flatMap bytesOf)

theorem replay (p : Program A) (w : World) :
    decode p (value (record p) w) = some (value p w) ∧
    WhirHonestAdaptivePlan.cost (record p) w = WhirHonestAdaptivePlan.cost p w := by
  unfold record value WhirHonestAdaptivePlan.cost
  rw [WhirPreludeReplay.observed]
  exact ⟨recover p (shared w),rfl⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeReplies
