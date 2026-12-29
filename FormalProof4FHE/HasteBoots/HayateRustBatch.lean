module
public import FormalProof4FHE.HasteBoots.HayateRustChannel
public import FormalProof4FHE.HasteBoots.HayateReadBatch

@[expose] public section
/-!
# Sparse BatchFold replay from a successful source loop

The transcript determines a prefix of the submitted pairs before
each variable draw. Starting at the public target, replaying those
pairs and challenges gives the security proof's final state.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustBatch

open InputIndexedOracle (World)
open NativeTranscript (Transcript utf8)
open TranscriptFrame (decodeAll lengthLimit)
open HayateReadBatch (poly coeff Sent)
open HayateGoldSix (K)
open HayateQuantumFold (scalar)
open HayateSparse (Trace)
open HayateQuantumBatchFold (verifier mark step)
open Protocol16VirtualAndQromSecurity (batchFoldNext)
open HayateLeaves (Sextic decode)
open HayatePayload (fields Stream)
open HayateRustChannel (Reader)
open scoped Classical

noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 24000

abbrev Pair := Sextic × Sextic
abbrev post := "LiftWHIR sparse BatchFold polynomial v1"
abbrev alpha := "LiftWHIR sparse BatchFold variable v1"

def channel : HayateRustChannel.Channel Pair where
  post := post
  alpha := alpha
  payload i p := (poly i).encode p
  title := by decide +kernel
  label := by decide +kernel
  valid i p := by
    change (HayatePayload.ordinal i ++ (HayateMessageBytes.extension.encode p.1 ++
      HayateMessageBytes.extension.encode p.2)).length < lengthLimit
    rw [List.length_append,List.length_append,HayateMessageBytes.length,HayateMessageBytes.length]
    exact (Nat.add_le_add (NativeUsizeMessage.encode_length _) le_rfl).trans_lt (by decide)
  untouched := by decide +kernel

abbrev Batch (w : World) := HayateRustChannel.Batch w channel
abbrev draw := HayateRustChannel.draw channel

variable {w : World} {s t : Transcript} {as : List Sextic}
    {xs : List Reader} {d : ℕ}

theorem parsed {v : Fin d → Pair} (run : Batch w 0 s (List.ofFn v) as t xs)
    {ys : Stream} (init : decodeAll s.input = some ys)
    (fresh : fields post ys = []) (j : Fin d) (x : Reader)
    (whereAt : xs[j.val]? = some x) :
    HayateTypedInput.matchesDraw draw x.1 ∧
    ∃ fs, decodeAll x.1 = some fs ∧
      HayateReadBatch.steps fs d (j.val+2) =
        some (fun i => if i.val+2 ≤ j.val+2 then coeff (v i) else 0) := by
  obtain ⟨typed,fs,hf,h⟩ := run.slot init j x whereAt
  refine ⟨typed,fs,hf,(HayateReadBatch.parsed _ (coeff ∘ v) _).mpr ?_⟩
  intro i le
  refine ⟨v i,?_,rfl⟩
  have e : fields channel.post ys = [] := fresh
  have use := h i (by omega)
  rw [e,List.length_nil,Nat.zero_add] at use
  exact use

inductive Chain : K → List (K × K) → List K → K → Prop where
  | nil (x : K) : Chain x [] [] x
  | cons {x y a p ps as} (tail : Chain (batchFoldNext x p a) ps as y) :
      Chain x (p::ps) (a::as) y

variable {g m r q u : ℕ} (tr : Trace d g m r q u)

def gamma := scalar (tr.raw ⟨0,by omega⟩)
def rho := scalar (tr.raw ⟨1,by omega⟩)
def variableAt (j : Fin d) := scalar (tr.raw ⟨j.val + 2,by omega⟩)

def state (i : ℕ) := tr.read 0 (i+2)

theorem state_zero :
    state tr 0 = ⟨tr.packet 0,gamma tr,rho tr,[],tr.req.target (gamma tr) (rho tr)⟩ := by
  rfl

theorem state_next (i : Fin d) :
    state tr (i.val+1) =
      {state tr i.val with
        xs := (state tr i.val).xs ++ [variableAt tr i]
        claim := batchFoldNext (state tr i.val).claim (tr.sent i) (variableAt tr i)} := by
  have hp : (state tr i.val).toPacket = tr.packet 0 := (tr.shape 0 (i.val+2) (by omega)).1
  let k : Fin (d+2) := ⟨i.val+2,by omega⟩
  have hc : (state tr i.val).coeff k = tr.sent i := by
    simp only [HayateQuantumBatchFold.State.coeff,k,show 2 ≤ i.val+2 by omega,↓reduceDIte,hp]
    rfl
  change tr.read 0 (k.val+1) = _
  rw [Trace.read,(verifier mark).run_step]
  change step k (state tr i.val) (variableAt tr i) = _
  rw [step,ite_eq_right (show k.val ≠ 0 by dsimp [k]; omega),
    ite_eq_right (show k.val ≠ 1 by dsimp [k]; omega),hc]

theorem Chain.finish {x y : K} {ps : List (K × K)} {ch : List K}
    (run : Chain x ps ch y) {i : ℕ} (le : i ≤ d)
    (hs : ps = (List.ofFn tr.sent).drop i) (ha : ch = (List.ofFn (variableAt tr)).drop i)
    (hx : x = (state tr i).claim) :
    tr.finalState.gamma = (state tr i).gamma ∧ tr.finalState.rho = (state tr i).rho ∧
    tr.finalState.claim = y ∧ tr.finalState.xs = (state tr i).xs ++ ch := by
  induction run generalizing i with
  | nil =>
    have he := congrArg List.length hs
    rw [List.length_drop,List.length_ofFn,List.length_nil] at he
    obtain rfl : i = d := by omega
    exact ⟨rfl,rfl,hx.symm,(List.append_nil _).symm⟩
  | @cons x y a p ps zs _ ih =>
    have he := congrArg List.length hs
    rw [List.length_drop,List.length_ofFn,List.length_cons] at he
    have hi : i < d := by omega
    rw [List.drop_eq_getElem_cons (by rw [List.length_ofFn]; exact hi),
      List.getElem_ofFn,List.cons.injEq] at hs ha
    have nxt := state_next tr ⟨i,hi⟩
    obtain ⟨g,r,e,v⟩ := ih (i := i+1) hi hs.2 ha.2 (by
      rw [nxt,hx,hs.1,ha.1])
    dsimp only at nxt
    rw [nxt] at g r v
    exact ⟨g,r,e,by rw [v,ha.1]; simp only [List.append_assoc,List.singleton_append]⟩

theorem replay {y : K}
    (run : Chain (tr.req.target (gamma tr) (rho tr)) (List.ofFn tr.sent)
      (List.ofFn (variableAt tr)) y) :
    tr.finalState.gamma = gamma tr ∧ tr.finalState.rho = rho tr ∧
    tr.finalState.claim = y ∧ tr.finalState.xs = List.ofFn (variableAt tr) :=
  run.finish tr (i := 0) (Nat.zero_le _) rfl rfl rfl

theorem checked {y : K}
    (run : Chain (tr.req.target (gamma tr) (rho tr)) (List.ofFn tr.sent)
      (List.ofFn (variableAt tr)) y)
    (eq : tr.req.terminal (gamma tr) (rho tr) (List.ofFn (variableAt tr)) tr.opened = y) :
    tr.finalState.check := by
  obtain ⟨g,r,e,h⟩ := replay tr run
  rw [HayateQuantumBatchFold.State.check,g,r,e,h,tr.final_shape.1]
  exact eq.symm

end
end FormalProof4FHE.HasteBoots.HayateRustBatch
