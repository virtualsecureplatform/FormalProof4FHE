module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeRecord

@[expose] public section
/-! Recover just the branch phase of a collector record so its output
can select the stage headers before the full, strict replay. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeLeading
open InputIndexedOracle NativeTranscript
open OracleProgram (Program run)
open WhirHonestNativeReplies (bytesOf replies)
open WhirHonestAdaptivePlan (value)
open WhirSharedMachine (shared)
open WhirHonestPhaseReplay (log collect)
open WhirHonestNativeRecord (codec pack unpack emit)
open WhirHonestFourRoots (Roots)
noncomputable section

variable {A B : Type}

def front : Program A → Input → Option (A × Input)
  | .pure a, bs => some (a,bs)
  | .start _ p, bs => front p bs
  | .read _ _ n k, bs =>
    if n ≤ bs.length then front (k (bs.take n)) (bs.drop n) else none
  | .hash _ k, bs =>
    (NativeByteCodec.digest.read bs).bind fun b => front (k b.1) b.2

theorem split (p : Program A) (w : World) (tail : Input) :
    front p (replies p w ++ tail) = some ((run p w).run.1,tail) := by
  induction p with
  | pure a => rfl
  | start x p ih => exact ih
  | read x i n k ih =>
    let b := bytes w x i n
    have len : b.length = n := List.length_ofFn
    change front (.read x i n k) ((b ++ replies (k b) w) ++ tail) = some ((run (k b) w).run.1,tail)
    have take (rest : Input) : (b ++ rest).take n = b := by rw [← len,List.take_left]
    have drop (rest : Input) : (b ++ rest).drop n = rest := by rw [← len,List.drop_left]
    rw [List.append_assoc,front,ite_eq_left (by simp [len]),take,drop]
    exact ih b
  | hash x k ih =>
    let d := sha512 w x
    change front (.hash x k) ((List.ofFn d ++ replies (k d) w) ++ tail) = some ((run (k d) w).run.1,tail)
    rw [List.append_assoc,front,← NativeByteCodec.digest_encode,NativeByteCodec.digest.read_encode]
    exact ih d

def select (p : Roots → Program A) (bs : Input) : Option (Roots × A) := do
  let (d,xs) ← codec.read bs
  let r := unpack d
  let (a,_) ← front (p r) xs
  pure (r,a)

theorem selected (a : Program Roots) (p : Roots → Program A) (f : Roots → A → Program B)
    (w : World) :
    select p (value (emit a (fun rs => collect (p rs) (f rs))) w) =
      some (value a w,value (p (value a w)) w) := by
  unfold emit
  rw [WhirHonestAdaptivePlan.result,WhirHonestAdaptivePlan.result]
  let rs := value a w
  change select p (codec.encode (pack rs) ++
    value (WhirHonestNativeReplies.record (collect (p rs) (f rs))) w) = _
  unfold select
  rw [codec.read_encode]
  simp only [Option.bind_eq_bind,Option.bind_some,WhirHonestNativeRecord.recover]
  have e : value (WhirHonestNativeReplies.record (collect (p rs) (f rs))) w =
      replies (p rs) (shared w) ++ replies (f rs (value (p rs) w)) (shared w) := by
    unfold value WhirHonestNativeReplies.record replies collect
    rw [WhirPreludeReplay.observed,OracleProgram.run_bind,ObservationReplay.run_bind,
      OracleProgram.run_bind,ObservationReplay.run_bind]
    change (_ ++ (_ ++ ([] : List Observation))).flatMap bytesOf = _
    rw [List.append_nil,List.flatMap_append]
  rw [e,split]
  rfl

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeLeading
