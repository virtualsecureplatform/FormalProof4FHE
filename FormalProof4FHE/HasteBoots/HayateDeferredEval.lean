module
public import FormalProof4FHE.HasteBoots.HayateDeferredParser

@[expose] public section
/-!
# From a true sparse opening to the individual physical evaluations

This argument applies simultaneously to repeated table occurrences
and non-uniform numbers of queries. Each physical answer is determined
by the recovered row at the address from the table plan.
-/
namespace FormalProof4FHE.HasteBoots.HayateDeferredEval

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

open HayateDeferredLayout (Source QueryOK Fits Values sub item empty readSource)
open HayateDeferredStages (Valid stages bounded)
open HayateDeferredPadding (Sized shorter weight)
open HayateDeferredWeights (atWord view action)
open WhirBatchFold (Bank)
open HayateBundles (Code Tuple)
open HayateSparse (Trace)

variable {d : ℕ}

def embed (a : Bank F r) : Bank K r := fun i j => up (a i j)

def Correct (e : Entry r) (a : Bank F r) (d : ℕ) :=
  ∀ i j, e.2.claims i j = e.2.values (embed a) d i j

theorem recovered {n : ℕ} {c : Code n d} {ys : HayateBundles.Matrix n r}
    (base : HayateBase.overBase c ys) {u : Tuple r} (mem : u ∈ c.list ys)
    (e : Entry r) (ok : ∀ i j, e.2.claims i j = e.2.values (Trace.rows (d := d) u) d i j) :
    Correct e (HayateBase.rows d u) d := by
  have h : embed (HayateBase.rows d u) = Trace.rows (d := d) u :=
    funext fun _ => funext fun _ => HayateBase.recover base mem _ _
  unfold Correct
  rwa [h]

def low (d : ℕ) (x : Bool) (q : Question) (v : ℕ → F) :=
  (point q (d-3) 0).fold (view d (d-3) x (fun i => v i.val))

theorem evaluate (d : ℕ) (x : Bool) (q : Question) (l : Fin 8) (v : ℕ → F) :
    dot (2^d) (fun j => up (v j)) (coefficient d (d-3) x q l) = up (low d x q v l) := by
  refine Eq.trans ?_ (action (fun j : Fin (2^d) => v j.val) (d-3) x q l)
  apply Finset.sum_congr rfl
  intro j hj
  simp only [atWord,mem_range.mp hj,↓reduceDIte]

variable (a : Bank F r)

def Accurate (d : ℕ) (x : Bool) (qs : List Question) (c : Column p) :=
  ∀ (j : ℕ) (q : Question), qs[j]? = some q →
    ∀ (k : Fin (p.layout.rows c.table)) (l : Fin 8),
      baseValue (((c.values[j]?).bind fun v => v.val[8*k.val+l.val]?).getD 0) =
        low d x q (a (p.global c.table k)) l

theorem stage (v : Stages p) (ok : Correct (v.entry d) a d)
    (s : Fin v.length) (j : Fin v[s.val].columns.length) :
    Accurate a d v[s.val].transform v[s.val].queries v[s.val].columns[j.val] := by
  intro i q hq k l
  obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp hq
  have cap := HayateDeferredPadding.covered v s
  let idx : Fin (v.qmax*8) := ⟨i*8+l.val,by omega⟩
  let pos : Fin (v.heights s) := v[s.val].slot j k
  have hx := ok (v.slot s pos) idx
  change (v.request d).claims (v.slot s pos) idx =
    dot (2^d) (embed a ((v.request d).addr (v.slot s pos)))
      ((v.request d).weights idx ((v.request d).stage (v.slot s pos))) at hx
  erw [v.claim d s pos idx,(v.address d s pos).1,(v.address d s pos).2] at hx
  change v[s.val].value (v[s.val].slot j k) (i*8+l.val) =
    dot (2^d) (embed a (v[s.val].address (v[s.val].slot j k)))
      (v[s.val].weight d (i*8+l.val)) at hx
  erw [Stage.value_slot _ _ _ i l,Stage.address_slot,Stage.weight_slot _ _ _ _ q hq] at hx
  exact up.injective (hx.trans (evaluate d _ q l _))

theorem accurate (v : Stages p) (ok : Correct (v.entry d) a d)
    (s : Stage p) (hs : s ∈ v) (c : Column p) (hc : c ∈ s.columns) :
    Accurate a d s.transform s.queries c := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hs
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hc
  exact stage a v ok ⟨i,hi⟩ ⟨j,hj⟩

theorem reads {x : Bool} {qs : List Question} {c : Column p}
    (h : Accurate a d x qs c) (i : ℕ) (q : Question) (hq : qs[i]? = some q)
    (w : Vec Raw) (hw : c.values[i]? = some w) (k : Fin (p.layout.rows c.table)) (l : Fin 8) :
    baseValue (item w (8*k.val+l.val) 0) = low d x q (a (p.global c.table k)) l := by
  simpa only [hw,Option.bind_some,item] using h i q hq k l

end
end FormalProof4FHE.HasteBoots.HayateDeferredEval
