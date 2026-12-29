module
public import FormalProof4FHE.HasteBoots.HayateDeferredOrder

@[expose] public section
/-!
# BatchFold sums in verifier order

The gamma powers restart for every term. The rho powers continue
across stages and tables. Padding shorter query lists with zero
does not change the target or the compressed weights.
-/
namespace FormalProof4FHE.HasteBoots.HayateDeferredSum

open InputIndexedOracle (Input Byte)
open NativeTranscript (utf8)
open TranscriptFrame (Frame decodeAll)
open NativePrefixCodec (Codec usize fixed product readCount)
open NativeUsizeMessage (Usize)
open NativeExactCodec (read)
open WhirMultiProof (Raw raw array baseValue)
open WhirProofBytes (word)
open HayateLeaves (Sextic decode)
open HayateGoldSix (K basis)
open HayateProfiles (Tape)
open HayateHistory (Page)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 20000


open HayateMessageBytes (tuple extension)
open HayatePayload (Stream child parent fields atSlot get found collect collected prefixed ordinal)
open HayateMessageRead (Supplied supplied both both_eq pair_eq whenReady ready mask masked slots)
open NativeByteCodec (digest)
open NativeRootMessage (Digest)
open WhirProofBytes (index Vec Index)
open NativePrefixCodec (vector)
open HayateOpeningScript (Replies)
open HayateBatchFold (Requests)
open HayateBatchScript (Batch bill)
open HayateBatchPrefix (visible)
open HayateStageMessages (published)
open HayateWhirMessages (atTime)
open HayateReadRows (Plan)
open HayateReadBatch (stage)
open HayateStagePrefix (Size)
open HayateOpeningMessages (lift plain)
open HayateAnnouncements (Body Lift Plain)
open HayateAuthenticated (Main Key)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open WhirEnvelope (optional)
open HayateBase (up)
open HayateAtomic (F)

open HayateDeferredBytes (Question Questions Tables Evaluations Transforms)
open HayateMatrix (Point Table)
open WhirSharedSumcheck (dot)
open WhirAuxLinear (combine)
open Finset
open HayateDeferredWeights (coefficient)
variable {r : ℕ}
open HayateReadOpening (Entry)

open HayateDeferredOrder (Column Stage Stages)
open HayateDeferredBytes (Layout)
open HayateDeferredWeights (point)
variable {p : Plan r}

variable {m n : ℕ}

theorem nested (lengths : Fin m → ℕ) (f : Fin (∑ i, lengths i) → K) :
    (∑ j, f j) = ∑ i, ∑ j, f (finSigmaFinEquiv (n := lengths) ⟨i,j⟩) :=
  ((finSigmaFinEquiv (n := lengths)).sum_comp f).symm.trans (Fintype.sum_sigma _)

theorem horner (v : Fin n → K) (γ : K) :
    (List.ofFn v).reverse.foldl (fun a b => a * γ + b) 0 = combine v γ := by
  rw [List.foldl_reverse]
  induction n with
  | zero => simp [combine]
  | succ n ih =>
    rw [List.ofFn_succ,List.foldr_cons,ih,combine,combine,Fin.sum_univ_succ]
    simp only [Fin.val_succ,Fin.val_zero,pow_zero,one_mul,Finset.sum_mul,pow_succ]
    rw [add_comm]
    congr 1
    exact sum_congr rfl (fun _ _ => by ring)

theorem powers (v : Fin n → K) (γ a b : K) :
    (List.ofFn v).foldl (fun state x => (state.1 + state.2*x,state.2*γ)) (a,b) =
      (a + b*combine v γ,b*γ^n) := by
  induction n generalizing a b with
  | zero => simp [combine]
  | succ n ih =>
    rw [List.ofFn_succ,List.foldl_cons,ih,combine,combine,Fin.sum_univ_succ]
    simp only [Fin.val_succ,Fin.val_zero,pow_zero,one_mul,pow_succ,mul_sum]
    apply Prod.ext
    · dsimp
      rw [mul_add,← add_assoc,mul_sum]
      congr 1
      exact sum_congr rfl (fun _ _ => by ring)
    · dsimp
      ring

def localValue (s : Stage p) (q : ℕ) (k : Fin s.numRows) (γ : K) :=
  combine (fun j : Fin (q*8) => s.value k j.val) γ

def group (s : Stage p) (q : ℕ) (γ ρ : K) (start : ℕ) :=
  ∑ j : Fin s.columns.length, ∑ l : Fin (s.physical j), ρ^(start + (WhirTableRows.offset s.physical j + l.val)) *
    localValue s q (s.slot j l) γ

theorem subgroup (s : Stage p) (q : ℕ) (γ ρ : K) (start : ℕ) :
    (∑ k : Fin s.numRows, ρ^(start+k.val) * localValue s q k γ) =
      group s q γ ρ start := by
  unfold group
  erw [nested s.physical]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro l _
  exact congrArg (fun x => ρ^(start+x) * localValue s q (s.slot j l) γ) (s.offset j l)

theorem target (v : Stages p) (d : ℕ) (γ ρ : K) :
    (v.request d).target γ ρ = ∑ s : Fin v.length, group v[s.val] v.qmax γ ρ (WhirTableRows.offset v.heights s) := by
  change (∑ i : Fin v.total, ρ^i.val * combine ((v.request d).claims i) γ) = _
  erw [nested v.heights]
  apply sum_congr rfl
  intro s _
  rw [← subgroup]
  apply sum_congr rfl
  intro k _
  change ρ^(v.slot s k).val * combine ((v.request d).claims (v.slot s k)) γ = _
  have eq : (v.request d).claims (v.slot s k) =
      (fun j : Fin (v.qmax*8) => v[s.val].value k j.val) := funext (v.claim d s k)
  rw [eq,v.offset]
  rfl

end
end FormalProof4FHE.HasteBoots.HayateDeferredSum
