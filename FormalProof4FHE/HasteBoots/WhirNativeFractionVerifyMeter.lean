module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionAuthTraffic

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionVerifyMeter
open InputIndexedOracle (Input World bytes)
open NativeTranscript (Observation utf8)
open NativeRootMessage (Digest)
open NativeFields (goldilocksModulus)
open WhirHonestNativeReplies (bytesOf)
open WhirNativeFractionMeter (Log starts input absorbed rate blocks answers Allowed Valid Traffic)
open WhirNativeFractionWords (Words counts collected)
open WhirNativeFractionScalar (response closed keySize)
open WhirForkExecution (scalar)
open WhirGoldFour (K)
open NativeFieldVector (initial execute finishExecute)
open WhirRowSearch (streamKey source)
open WhirSharedMachine (shared)
noncomputable section

def sent : Observation → ℕ
  | .start req | .hash req _ => req.length
  | .output .. => 0

/-- Count each fresh absorption with the 42-byte online domain.
An output requested in one call can squeeze additional blocks.
Single-word scalar reads use at most 72 bytes per opened stream. -/
def padded : Observation → ℕ
  | .start req | .hash req _ => 1 + (42 + req.length)/136
  | .output _ _ data => (data.length-1)/136

def sentBytes (l : Log) := (l.map sent).sum
def rateBlocks (l : Log) := (l.map padded).sum

theorem short {l : Log} (valid : Valid l) : sentBytes l = absorbed l ∧ rateBlocks l = blocks l := by
  have one (o : Observation) (mem : o ∈ l) : sent o = input o ∧ padded o = rate o := by
    have h := valid o mem
    cases o with
    | start => exact ⟨rfl,rfl⟩
    | hash => exact False.elim h
    | output msg off bs =>
      rcases h with h|h <;> simp only [sent,padded,rate,input,h] <;> decide
  exact ⟨congrArg List.sum (List.map_congr_left (fun e h => (one e h).1)),
    congrArg List.sum (List.map_congr_left (fun e h => (one e h).2))⟩

structure ScalarCharge (l : Log) (len : ℕ) : Prop where
  valid : Valid l
  commands : l.length ≤ 12
  sent : sentBytes l ≤ len + 1305
  received : (answers l).length ≤ 136
  blocks : 136*rateBlocks l ≤ len + 1661

theorem full {l : Log} {n len : ℕ} (h : Traffic l 1 n (len + 1233)) :
    ScalarCharge l len := by
  obtain ⟨ok,low,high,calls,opened,read,hashed⟩ := h
  obtain ⟨a,b⟩ := short ok
  have cap := WhirNativeFractionMeter.blockBound l
  exact ⟨ok,by omega,by omega,by omega,by omega⟩

theorem partialCharge (s : Input) {ls : Log} (h : Words ls) (cap : ls.length ≤ 9)
    {len : ℕ} (size : s.length = len+1199) :
    ScalarCharge (.start s :: ls) len := by
  obtain ⟨ok,opened,used,read⟩ := counts _ h
  have valid : Valid (.start s :: ls) := by
    intro e mem
    rcases List.mem_cons.mp mem with rfl|m
    · trivial
    · exact ok e m
  obtain ⟨a,b⟩ := short valid
  have total : starts (.start s :: ls) = 1 := congrArg (1 + ·) opened
  have abs : absorbed (.start s :: ls) = s.length := congrArg (s.length + ·) used
  have charge := WhirNativeFractionMeter.blockBound (.start s :: ls)
  exact ⟨valid,by rw [List.length_cons];omega,by omega,
    show (answers ls).length ≤ _ by omega,by omega⟩

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionVerifyMeter
