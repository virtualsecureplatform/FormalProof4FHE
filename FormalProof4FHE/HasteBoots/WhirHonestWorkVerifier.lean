module
public import FormalProof4FHE.HasteBoots.WhirHonestWorkRange

@[expose] public section
/-! Separate the verifier's trial keys from arbitrary adversarial observations. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWorkVerifier
open InputIndexedOracle NativeTranscript MeasureTheory
open OracleProgram (Program run)
open WhirSharedMachine (shared history)
open WhirHonestQueryRank (inputs exposedKeys)
open WhirHonestWorkFocus (relevant count)
open WhirHonestAdaptivePlan (cost value result)
open WhirHonestStreamProfile (Profile)
open WhirHonestStreamDesign (Request)
open WhirHonestParentChecked (verify initial finish produce accepted decodeAccepted)
open WhirHonestParentRegistry (rule data matchAt)
open WhirHonestParentReplay (resume same)
open WhirHonestParentSubmission (read)
open WhirHonestParentPrice (bound)
open WhirHonestWorkChecked (Counted forged joint horizon)
open WhirHonestStreamPrice (cap)
open scoped Classical
noncomputable section

variable {X Y : Type}

def log (p : Program X) (w : World) := (run p (shared w)).run.2

theorem append (p : Program X) (f : X → Program Y) (w : World) :
    log (OracleProgram.bind p f) w = log p w ++ log (f (value p w)) w := by
  unfold log value
  rw [OracleProgram.run_bind,ObservationReplay.run_bind]

theorem add (t : ℕ) (l m : List Observation) :
    (inputs (relevant t) (l ++ m)).card ≤
      (inputs (relevant t) l).card + (inputs (relevant t) m).card := by
  simp only [inputs,WhirMerkleCache.keys,List.filterMap_append,List.toFinset_append,
    Finset.filter_union]
  exact Finset.card_union_le _ _

theorem separated (p : Program X) (w : World) (t : ℕ) (sep : WhirHonestNonceScope.Separated p) :
    inputs (relevant t) (log p w) = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro x hx
  simp only [inputs,Finset.mem_filter,List.mem_toFinset,WhirMerkleCache.keys,
    List.mem_filterMap] at hx
  obtain ⟨⟨o,mem,eq⟩,_,no⟩ := hx
  have good := sep (shared w) o mem
  cases o with
  | start => cases eq
  | output y i xs | hash y xs =>
    change (if 0 < xs.length then some y else none) = some x at eq
    split at eq
    · exact no ((Option.some.inj eq) ▸ (show WhirHonestNonceScope.outsideTrials y from good))
    · cases eq

theorem prepare (a : Request) (w : World) (t : ℕ) (f : Option WhirFixedAssignment.Fixed → Program Y) :
    inputs (relevant t) (log (OracleProgram.bind (WhirHonestStreamDesign.prepare a) f) w) =
      inputs (relevant t) (log (f (value (WhirHonestStreamDesign.prepare a) w)) w) := by
  have eq := separated _ w t (WhirHonestNonceScope.trials (WhirHonestStreamDesign.guarded a))
  rw [append]
  simp only [inputs,WhirMerkleCache.keys,List.filterMap_append,List.toFinset_append,
    Finset.filter_union] at eq ⊢
  rw [eq,Finset.empty_union]

theorem leading (t : ℕ) (l m : List Observation) (q : ℕ) :
    (inputs (relevant t) ((l ++ m).take q)).card ≤ l.length + (inputs (relevant t) m).card := by
  refine (Finset.card_le_card ?_).trans ((add t l m).trans (Nat.add_le_add_right ?_ _))
  · intro x hx
    simp only [inputs,Finset.mem_filter,List.mem_toFinset,WhirMerkleCache.keys,
      List.mem_filterMap] at hx ⊢
    obtain ⟨⟨o,mem,eq⟩,ok⟩ := hx
    exact ⟨⟨o,List.mem_of_mem_take mem,eq⟩,ok⟩
  · exact (Finset.card_filter_le _ _).trans ((List.toFinset_card_le _).trans
      (List.length_filterMap_le _ _))

variable (r : Profile) (parse : Input → Option WhirPbsCase.Request) (fuel : ℕ)
    (p : Program X) (route : X → Request) (w : World)

set_option maxHeartbeats 1000000 in
theorem replay (ok : accepted r parse fuel (route (value p w)) w)
    (fallback : WhirHonestParentRegistry.Entry r) (q : ℕ) :
    log (joint r parse fuel p route q fallback) w =
      log p w ++ log (verify r parse fuel (route (value p w))) w := by
  let _ := r.nz
  obtain ⟨a,v,d,first,hd,claim,_⟩ := decodeAccepted r parse fuel _ w ok
  let pub := rule (read r parse) fallback
  have matchPub := matchAt (read r parse) fallback a d hd
  unfold joint verify
  rw [WhirHonestParentReplay.split,produce,append,append,append,result,first,resume,
    finish,hd]
  simp only [ite_eq_left claim]
  rw [horizon r.pow18 r.d pub q bound fuel a v,
    same r.pow18 r.d pub (data d) bound fuel a v matchPub,List.append_assoc]

def Limited (a : Request) (b : ℕ) :=
  ∀ t ∈ [106,78,47,34], (inputs (relevant t) (log (verify r parse fuel a) w)).card ≤ b

theorem counts (Q b q : ℕ) (small : cost p w ≤ Q)
    (ok : accepted r parse fuel (route (value p w)) w)
    (lim : Limited r parse fuel w (route (value p w)) b) :
    ∀ fallback t, t ∈ [106,78,47,34] →
      count (WhirRepresentative.step r.k) (joint r parse fuel p route q fallback) q t w ≤ Q + b := by
  intro fallback t mem
  unfold count exposedKeys WhirRepresentative.step history
  rw [OracleProgramMachine.take_run,(WhirPrefixCongruence.prefix_data _ _ _).1]
  change (inputs _ ((log _ w).take q)).card ≤ _
  rw [replay r parse fuel p route w ok fallback q]
  exact (leading _ _ _ _).trans (Nat.add_le_add small (lim t mem))

theorem counted (Q b q : ℕ) (small : cost p w ≤ Q)
    (ok : accepted r parse fuel (route (value p w)) w)
    (lim : Limited r parse fuel w (route (value p w)) b) :
    Counted r parse fuel p route q (Q + b) w := by
  intro fallback
  have aux := counts r parse fuel p route w Q b q small ok lim fallback
  exact ⟨Or.inl (aux 106 (by decide)),Or.inl (aux 78 (by decide)),
    Or.inl (aux 47 (by decide)),Or.inl (aux 34 (by decide))⟩

theorem six (Q : ℕ) (lo : 2^18 ≤ Q) (hi : Q ≤ 2^45) :
    WhirHonestWorkScale.estimate (Q + cap) (Q + 5 * Q) ≤ (Q : ENNReal) / 2^128 := by
  apply WhirHonestWorkScale.fits
  have h := Nat.mul_le_mul (Nat.add_le_add_right hi cap) (Nat.add_le_add_right hi cap)
  unfold cap at *
  linarith only [h,lo]

theorem small (size : r.n ≤ 2^22) (Q : ℕ) (lo : 2^18 ≤ Q) (hi : Q ≤ 2^45) :
    law (forged r parse fuel p route Q ∩
      {u | Limited r parse fuel u (route (value p u)) (5 * Q)}) ≤ (Q : ENNReal) / 2^128 := by
  refine (measure_mono ?_).trans ((WhirHonestWorkRange.ranked r parse fuel p route size Q
    (Q + 5 * Q) (by unfold cap; omega)).trans (six Q lo hi))
  rintro u ⟨h,lim⟩
  exact ⟨h,counted r parse fuel p route u Q _ _ h.1 h.2.1 lim⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestWorkVerifier
