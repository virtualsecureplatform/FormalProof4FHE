module
public import FormalProof4FHE.HasteBoots.HayateLayerTrace
public import FormalProof4FHE.HasteBoots.HayateKeyCommitments
public import Mathlib.Data.List.FinRange

@[expose] public section
/-!
# Parallel public-key trace

Workers can complete each layer and the slots in any order.
The statement concerns one shared world. Both views use its
digests to build the next layer and the binding inputs.
-/
namespace FormalProof4FHE.HasteBoots.HayateKeyLevels

open InputIndexedOracle (Input World)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open HayateHashProgram (value trace bind_trace)
open HayateLayerTrace (Order call tree)
open HayateHashList (many)
open HayateKeyCodewords (Rows)
open HayateKeyEvaluation (reference)
open HayateKeyGroup (names)
open HayatePreprocess (request)
open HayateStatementWords (Key)
open HayateOracleSetup (Answers compute)
open HayateEta (beta)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1650000
set_option maxRecDepth 21000

variable (w : World) {n r : ℕ}

theorem many_trace (xs : Fin r → Input) :
    trace w (many xs) = List.ofFn (fun i => call w (xs i)) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [many,bind_trace,bind_trace,ih,HayateLayerTrace.single,List.ofFn_succ]
    change _ ++ (_ ++ []) = _
    rw [List.append_nil]
    rfl

variable (o : Order) (slots : Equiv.Perm (Fin r)) (lift : Bool)
    (ctx : Digest) (size : r < 2^32) (b d : ℕ) (rows : Rows n)

def root :=
  WhirHonestTree.root w (HayateBlocks.base lift ctx n).encode (reference b d rows) b

def group :=
  tree w o (HayateBlocks.base lift ctx n).encode (reference b d rows) b ++
    List.ofFn (fun i => call w (names lift ctx size (root w lift ctx b d rows) (slots i)))

theorem ordered :
    (trace w (HayateKeyCommitments.group lift ctx size b d rows)).Perm
      (group w o slots lift ctx size b d rows) := by
  rw [HayateKeyCommitments.group,bind_trace,many_trace,group]
  have ht : value w (HayateKeyCommitments.root lift ctx b d rows) =
      root w lift ctx b d rows := (WhirHonestRootProgram.computed w _ _ _).1
  rw [ht]
  apply List.Perm.append (HayateLayerTrace.perm w o _ _ _)
  exact (slots.ofFn_comp_perm (fun i => call w (names lift ctx size
    (root w lift ctx b d rows) i))).symm

structure Schedule where
  main : Order
  key : Order
  rotation : Equiv.Perm (Fin 16)
  switching : Equiv.Perm (Fin 13)

def serial : Schedule := ⟨HayateLayerTrace.forward,
  HayateLayerTrace.forward, .refl _, .refl _⟩

variable (p : Protocol16BlowupProfile) (pk : Key) (s : Schedule)

def calls (a : Answers) :=
  group w s.main s.rotation true a.lifted (by decide) (18+beta p) 18
    (HayatePackedBlindKey.words pk.blind) ++
  group w s.key s.switching false a.plain (by decide) (11+beta p) 11
    (HayatePackedSwitching.words pk.switching)

theorem keys (a : Answers) :
    (trace w (HayateKeyPair.program p pk a)).Perm (calls w p pk s a) := by
  rw [← HayateKeyCommitments.groups,HayateKeyCommitments.keys,bind_trace,bind_trace,calls]
  change (_ ++ (_ ++ [])).Perm _
  rw [List.append_nil]
  exact (ordered ..).append (ordered ..)

theorem length (a : Answers) :
    (calls w p pk s a).length = HayateKeyPair.cost p :=
  (keys w p pk s a).length_eq.symm.trans (HayateKeyPair.count p pk a w)

def params := List.ofFn fun i => call w (request p i)

theorem setup :
    (trace w (HayatePreprocess.program p pk)).Perm
      (params w p ++ calls w p pk s (compute w p)) := by
  rw [HayatePreprocess.program,bind_trace,bind_trace,HayatePreprocess.parameters,many_trace]
  change (_ ++ (_ ++ [])).Perm _
  rw [List.append_nil]
  exact List.Perm.append_left _ (keys w p pk s _)

theorem recorded {S : Type} (m : ℕ) (d : HayatePreprocess.Setup → HayateCommands.Driver S)
    (u : S) (limit : 1830 ≤ m) :
    ((HayateArchive.book (HayatePublicStart.verifier m p d) w
      (HayatePublicStart.start p pk u) (HayatePreprocess.cost p)).map HayateSetupTrace.entry).Perm
        (params w p ++ calls w p pk s (compute w p)) := by
  rw [HayatePublicTrace.exact m p pk d w u limit]
  exact setup w p pk s

end
end FormalProof4FHE.HasteBoots.HayateKeyLevels
