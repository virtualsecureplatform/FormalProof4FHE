module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningVolume
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalHadamardCost
import all Init.Data.String.Defs
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalZeroGrowth
open NativeTranscript (Transcript)
open NativeGoldSingleZeroVerifier
open NativeGoldPackedZeroVerifier (Request Control)
open NativeGoldPackedShape (Shape)
open NativeGoldPackedZeroWire (Instance)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

private def stage (n : ℕ) (m : Machine) : ℕ :=
  match m.inner.control with
  | .ready .equality => if m.inner.state.equalityIndex = 0 then 0 else 2
  | .ready .first => 3
  | .ready .round => if m.tailBound then 6 + 2 * min m.inner.state.round n else 5
  | .sampling req _ => match req.purpose with
    | .equality .. => 1
    | .first _ => 4
    | .round .. => 7 + 2 * min m.inner.state.round n
  | _ => 8 + 2*n

private theorem stage_le (n : ℕ) (m : Machine) : stage n m ≤ 8+2*n := by
  unfold stage
  split <;> first | split <;> omega | omega

private def Active (n : ℕ) (m : Machine) (r : Request) : Prop :=
  r.before = m.inner.state.transcript ∧ r.label.length ≤ 34 ∧
    match r.purpose with
    | .round .. => m.tailBound = true ∧ m.inner.state.round < n
    | _ => True

private def Bounded (base unit n : ℕ) (m : Machine) : Prop :=
  m.inner.state.transcript.input.length ≤ base + stage n m * unit ∧
    match m.inner.control with
    | .sampling r _ => Active n m r
    | _ => True

private structure Prices (shape : Shape) (proof : Instance) (u : ℕ) : Prop where
  receipt : 296 ≤ u
  shapeFrame : ∀ t, (NativeGoldSingleZeroWire.bindShape t shape).input.length ≤ t.input.length + u
  first : ∀ t, (NativeGoldSingleZeroWire.bindFirst t proof.first).input.length ≤ t.input.length + u
  tail : ∀ t exp next, NativeGoldSingleZeroWire.beginTail t shape proof exp = some next →
    next.input.length ≤ t.input.length + u
  row : ∀ t row, row ∈ proof.rest.val →
    (NativeGoldSingleZeroWire.bindRound t row).input.length ≤ t.input.length + u

private theorem step_budget {prev next base u i j : ℕ} (old : prev ≤ base+i*u)
    (grows : next ≤ prev+u) (advance : i+1 ≤ j) : next ≤ base+j*u := by
  have paid := Nat.mul_le_mul_right u advance
  rw [Nat.add_mul,one_mul] at paid
  omega

private theorem draw_growth (w : World) (r : Request) (s : NativeFieldVector.State) (next : Transcript)
    (valid : NativeGoldPackedZeroFieldInvariant.DrawValid w ⟨r,s,next⟩) :
    next.input.length = r.before.input.length + 228 + 2*r.label.length := by
  have pending := valid.1.2.2.1
  have label := valid.1.2.2.2.1
  change s.phase.pending = (NativePrimeRequest.phase NativeFields.goldilocksModulus r.before .vector r.label r.count).pending at pending
  change s.phase.label = r.label at label
  have finish := valid.2.2
  change next = _ at finish
  rw [finish]
  change (s.phase.pending.input ++ TranscriptFrame.encode ⟨5,s.phase.label,(NativeTranscript.receipt w s.phase.consumed).run.1⟩).length = _
  rw [List.length_append,TranscriptFrame.encode_length,NativeTranscript.receipt_length,pending,label,
    ConstructedGoldPbsExternalOpeningVolume.prime_key_size]
  change _ + (17+r.label.length+80) = _
  omega

private theorem sample_bound (shape : Shape) (proof : Instance) (w : World) (m : Machine) (r : Request)
    (field : NativeFieldVector.State) (control : m.inner.control = .sampling r field)
    (base u : ℕ) (price : Prices shape proof u) (old : Bounded base u (shape.numVariables.val-1) m)
    (valid : NativeGoldPackedZeroFieldInvariant.Valid w m.inner) :
    Bounded base u (shape.numVariables.val-1) (tickExecute shape proof m w).1 := by
  let n := shape.numVariables.val-1
  have active : Active n m r := by simpa only [control] using old.2
  have fieldOk : NativeGoldPackedZeroFieldInvariant.FieldValid w r field := by simpa only [control] using valid.2
  have result := NativeGoldPackedZeroFieldInvariant.drive_valid w r field fieldOk 1
  have prior := old.1
  simp only [tickExecute,control]
  cases status : (NativeFieldVector.driveExecute NativeFields.goldilocksModulus 1 field w).1 with
  | suspended s =>
    simp only [afterField,NativeGoldPackedZeroVerifier.afterField,Bounded,stage,control] at prior ⊢
    exact ⟨prior,active⟩
  | finished s next =>
    rw [status] at result
    have bytes := draw_growth w r s next result
    rw [active.1] at bytes
    have small := active.2.1
    have cost := price.receipt
    have growth : next.input.length ≤ m.inner.state.transcript.input.length + u := by omega
    obtain ⟨purpose,before,label,count⟩ := r
    cases purpose with
    | equality idx width vars =>
      simp only [stage,control] at prior
      simp only [afterField,NativeGoldPackedZeroVerifier.afterField]
      split
      · exact ⟨step_budget prior growth (by change 2 ≤ 8+2*(shape.numVariables.val-1); omega),trivial⟩
      · exact ⟨step_budget prior growth (by simp [stage]),trivial⟩
    | first width =>
      simp only [stage,control] at prior
      simp only [afterField,NativeGoldPackedZeroVerifier.afterField]
      repeat' split
      all_goals constructor <;> first | trivial | (apply step_budget prior growth; simp [stage,NativeGoldPackedZeroVerifier.fail]; first | omega | split <;> omega)
    | round width packet =>
      obtain ⟨tail,inside⟩ := active.2.2
      change m.inner.state.round < shape.numVariables.val-1 at inside
      simp only [stage,control] at prior
      simp only [afterField,NativeGoldPackedZeroVerifier.afterField]
      repeat' split
      all_goals constructor <;> first | trivial | (apply step_budget prior growth; simp [stage,NativeGoldPackedZeroVerifier.fail,tail]; omega)


private def Prep (base u n : ℕ) : Machine ⊕ (Machine × Request) → Prop
  | .inl m => Bounded base u n m
  | .inr (m,r) => ∀ s : NativeFieldVector.State, Bounded base u n {m with inner.control := .sampling r s}

private theorem ready_bound (shape : Shape) (proof : Instance) (w : World) (m : Machine)
    (phase : NativeGoldPackedZeroVerifier.Ready) (control : m.inner.control = .ready phase)
    (base u : ℕ) (price : Prices shape proof u) (old : Bounded base u (shape.numVariables.val-1) m) :
    Bounded base u (shape.numVariables.val-1) (tickExecute shape proof m w).1 := by
  let n := shape.numVariables.val-1
  have prior := old.1
  have cap := prior.trans (Nat.add_le_add_left (Nat.mul_le_mul_right u (stage_le (shape.numVariables.val-1) m)) base)
  have failed (err) : Bounded base u (shape.numVariables.val-1) (fail m err) := ⟨cap,trivial⟩
  suffices good : Prep base u (shape.numVariables.val-1) (prepare phase shape proof m) by
    cases res : prepare phase shape proof m with
    | inl stopped =>
      rw [res] at good
      simpa only [tickExecute,control,res] using (show Bounded base u _ stopped from good)
    | inr pair =>
      obtain ⟨bound,r⟩ := pair
      rw [res] at good
      simpa only [tickExecute,control,res] using good _
  cases phase with
  | equality =>
    simp only [prepare]
    split
    · rename_i zero
      split
      · intro s
        constructor
        · simp only [stage,control,zero,ite_true,Nat.zero_mul,add_zero] at prior
          change m.inner.state.transcript.input.length ≤ base+1*u
          omega
        · exact ⟨rfl,by dsimp only; decide +kernel,trivial⟩
      · apply failed
    · rename_i nz
      constructor
      · simp only [stage,control,nz,ite_false] at prior
        change m.inner.state.transcript.input.length ≤ base+3*u
        omega
      · trivial
  | first =>
    simp only [prepare]
    split
    · intro s
      constructor
      · simp only [stage,control] at prior
        exact step_budget prior (price.first _) (by decide : 3+1 ≤ 4)
      · exact ⟨rfl,by dsimp only; decide +kernel,trivial⟩
    · apply failed
  | round =>
    simp only [prepare]
    split
    · rename_i untied
      split
      · apply failed
      · split
        · apply failed
        · rename_i bound ok
          have unbound : m.tailBound = false := by simpa using untied
          simp only [stage,control,unbound,Bool.false_eq_true,ite_false] at prior
          constructor
          · apply step_budget prior (price.tail _ _ _ ok)
            change 5+1 ≤ 6+2*min _ _
            omega
          · trivial
    · rename_i tied
      have tail : m.tailBound = true := by simpa using tied
      split
      · rename_i inside
        split
        · split
          · apply failed
          · rename_i packet found
            split
            · apply failed
            · rename_i message selected
              split
              · have hit := NativeGoldSingleZeroFrameBounds.single_packet_member proof _ packet message found selected
                simp only [stage,control,tail,ite_true] at prior
                intro s
                constructor
                · apply step_budget prior (price.row _ _ hit)
                  change 6+2*min m.inner.state.round n+1 ≤ 7+2*min m.inner.state.round n
                  omega
                · exact ⟨rfl,by dsimp only; decide +kernel,tail,inside⟩
              · apply failed
        · apply failed
      · simp only [NativeGoldPackedZeroVerifier.finish]
        repeat' split
        all_goals exact ⟨cap,trivial⟩

/-- Every finite execution prefix satisfies the same transcript ceiling.
The stage advances on receipt completion and on binding a proof frame.
Suspended retries use the same stage. -/
private theorem initialized_bound (shape : Shape) (proof : Instance) (w : World) (t : Transcript) (fuel u : ℕ)
    (price : Prices shape proof u) :
    Bounded (t.input.length+u) u (shape.numVariables.val-1) (execute shape proof fuel (initial t shape proof) w).1 := by
  let n := shape.numVariables.val-1
  let base := t.input.length+u
  have start : Bounded base u n (initial t shape proof) := by
    unfold initial
    split
    · split
      · exact ⟨by change t.input.length ≤ t.input.length+u+_; omega,trivial⟩
      · exact ⟨(price.shapeFrame _).trans (Nat.le_add_right _ _),trivial⟩
    · rename_i result info ok
      have same := (NativeGoldSingleZeroWire.begin_spec _ _ _ _ _ ok).2.2
      subst result
      exact ⟨(price.shapeFrame _).trans (Nat.le_add_right _ _),trivial⟩
  have loop (f : ℕ) (m : Machine) (h : Bounded base u n m)
      (valid : NativeGoldPackedZeroFieldInvariant.Valid w m.inner) :
      Bounded base u n (execute shape proof f m w).1 := by
    induction f generalizing m with
    | zero => exact h
    | succ f ih =>
      apply ih _ _ (NativeGoldSingleZeroFieldInvariant.tick_valid w shape proof m valid)
      cases control : m.inner.control with
      | sampling r s => exact sample_bound shape proof w m r s control base u price h valid
      | ready phase => exact ready_bound shape proof w m phase control base u price h
      | finished _ => simpa only [tickExecute,control] using h
      | failed _ => simpa only [tickExecute,control] using h
  exact loop fuel _ start (NativeGoldSingleZeroFieldInvariant.initial_valid w t shape proof)


open ConstructedGoldPbsExternalPacketCodec (requestCodec)
open NativeGoldPbsHadamardContext (Runtime Built construct)
open ConstructedGoldPbsHadamardContext (input)
open NativeGoldRelationPreflight (Prepared)
open NativeGoldPackedShape (shapeCodec)
open NativePrefixCodec (Vector)
open NativeRootMessage (Digest)

private theorem frame_size (t : Transcript) (label bytes : InputIndexedOracle.Input) :
    (NativeTranscript.appendBytes t label bytes).input.length = t.input.length+17+label.length+bytes.length := by
  simp only [NativeTranscript.appendBytes,NativeTranscript.absorb,List.length_append,TranscriptFrame.encode_length]
  omega

private theorem member_bytes {α : Type} (enc : α → InputIndexedOracle.Input) (xs : List α) (a : α) (hit : a ∈ xs) :
    (enc a).length ≤ (xs.flatMap enc).length := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append]
    rcases List.mem_cons.mp hit with eq | rest
    · subst x; omega
    · exact (ih rest).trans (Nat.le_add_left _ _)

private theorem packet_parts (p : ConstructedGoldPbsExternalSetup.Packet Unit) :
    let rel := p.proof.payload.hadamard
    (NativeGoldPackedZeroWire.instanceCodec.encode rel.zero).length+
      (NativeGoldPackedZeroWire.firstCodec.encode rel.values).length ≤ (requestCodec.encode p).length := by
  simp only [requestCodec,ConstructedGoldPbsExternalPacketCodec.proofCodec,
    ConstructedGoldPbsExternalPacketCodec.headerCodec,ConstructedGoldPbsExternalPacketCodec.relationCodec,
    NativePrefixCodec.transport,NativePrefixCodec.product,Equiv.coe_fn_symm_mk,List.length_append]
  omega

private theorem prices_of_sizes (shape : Shape) (proof : Instance)
    (original : (shapeCodec.encode shape).length ≤ 79) (shapeWidth : shape.width.val = 4)
    (reducedBytes : ((NativeGoldPackedZeroPreflight.reducedShape shape).map (fun s => (shapeCodec.encode s).length)).getD 0 ≤ 160) (u : ℕ) (room : 296 ≤ u)
    (firstBytes : (NativeGoldPackedZeroWire.firstCodec.encode proof.first).length+42 ≤ u)
    (rowBytes : ∀ row ∈ proof.rest.val, (NativeLookupRequestWire.rowCodec.encode row).length+29 ≤ u) :
    Prices shape proof u := by
  refine ⟨room,?_,?_,?_,?_⟩
  · intro t
    rw [NativeGoldSingleZeroWire.bindShape,frame_size]
    have : (NativeTranscript.utf8 "packed zerocheck v1").length = 19 := by decide +kernel
    omega
  · intro t
    rw [NativeGoldSingleZeroWire.bindFirst,frame_size]
    have : (NativeTranscript.utf8 "packed zero first message").length = 25 := by decide +kernel
    omega
  · intro t exp next ok
    obtain ⟨reduced,_,fits,built,_,_,_,count,rfl⟩ := NativeGoldSingleZeroWire.beginTail_spec _ _ _ _ _ ok
    rw [built] at reducedBytes
    change (shapeCodec.encode reduced).length ≤ 160 at reducedBytes
    have width := (NativeGoldPackedZeroPreflight.reduced_spec shape reduced built).2.1
    rw [width,shapeWidth] at count
    have row := CheckedPcsMetadataSize.row_length ⟨exp,fits⟩
    change _ ≤ 9*(exp.length+1) at row
    rw [count] at row
    rw [frame_size,frame_size]
    have : (NativeTranscript.utf8 "packed sumcheck v1").length = 18 := by decide +kernel
    have : (NativeTranscript.utf8 "packed claimed sum").length = 18 := by decide +kernel
    omega
  · intro t row hit
    have size := rowBytes row hit
    rw [NativeGoldSingleZeroWire.bindRound,frame_size]
    have : (NativeTranscript.utf8 "packed round").length = 12 := by decide +kernel
    omega

private theorem hadamard_prices_of_sizes (shape : Shape) (proof : Instance)
    (fixed : NativeGoldPbsHadamardShape.build 19 4 16 = some shape) (u : ℕ) (room : 296 ≤ u)
    (firstBytes : (NativeGoldPackedZeroWire.firstCodec.encode proof.first).length+42 ≤ u)
    (rowBytes : ∀ row ∈ proof.rest.val, (NativeLookupRequestWire.rowCodec.encode row).length+29 ≤ u) :
    Prices shape proof u := by
  have original : ((NativeGoldPbsHadamardShape.build 19 4 16).map
      (fun s => (shapeCodec.encode s).length)).getD 0 = 79 := by decide +kernel
  rw [fixed] at original
  change (shapeCodec.encode shape).length = 79 at original
  have shapeWidth : ((NativeGoldPbsHadamardShape.build 19 4 16).map (fun s => s.width.val)).getD 0 = 4 := by decide +kernel
  rw [fixed] at shapeWidth
  change shape.width.val = 4 at shapeWidth
  have reducedBytes : (((NativeGoldPbsHadamardShape.build 19 4 16).bind NativeGoldPackedZeroPreflight.reducedShape).map
      (fun s => (shapeCodec.encode s).length)).getD 0 ≤ 160 := by decide +kernel
  rw [fixed,Option.bind_some] at reducedBytes
  exact prices_of_sizes shape proof original.le shapeWidth reducedBytes u room firstBytes rowBytes

private theorem prices_from_encoding (shape : Shape) (proof : Instance)
    (make : ∀ u, 296 ≤ u → (NativeGoldPackedZeroWire.firstCodec.encode proof.first).length+42 ≤ u →
      (∀ row ∈ proof.rest.val, (NativeLookupRequestWire.rowCodec.encode row).length+29 ≤ u) → Prices shape proof u) :
    Prices shape proof ((NativeGoldPackedZeroWire.instanceCodec.encode proof).length+296) := by
  apply make _ (by omega)
  · rw [NativeGoldPackedZeroWire.instance_encode,List.length_append]
    omega
  · intro row hit
    have sub := member_bytes NativeGoldPackedZeroWire.rowCodec.encode proof.rest.val row hit
    rw [NativeGoldPackedZeroWire.instance_encode,List.length_append]
    change _ ≤ (NativeGoldPackedZeroWire.firstCodec.encode proof.first).length+
      (_ ++ proof.rest.val.flatMap NativeGoldPackedZeroWire.rowCodec.encode).length+296
    rw [List.length_append]
    change (NativeLookupRequestWire.rowCodec.encode row).length ≤ _ at sub
    omega

private theorem hadamard_prices (shape : Shape) (proof : Instance)
    (fixed : NativeGoldPbsHadamardShape.build 19 4 16 = some shape) :
    Prices shape proof ((NativeGoldPackedZeroWire.instanceCodec.encode proof).length + 296) := by
  exact prices_from_encoding shape proof (hadamard_prices_of_sizes shape proof fixed)

private theorem growth_from_prices_le (shape : Shape) (proof : Instance)
    (vars : shape.numVariables.val ≤ 19)
    (prices : Prices shape proof ((NativeGoldPackedZeroWire.instanceCodec.encode proof).length+296))
    (t : Transcript) (fuel : ℕ) (w : World) :
    (execute shape proof fuel (initial t shape proof) w).1.inner.state.transcript.input.length ≤
      t.input.length + 45*((NativeGoldPackedZeroWire.instanceCodec.encode proof).length+296) := by
  have bound := initialized_bound shape proof w t fuel _ prices
  have rank := stage_le (shape.numVariables.val-1) (execute shape proof fuel (initial t shape proof) w).1
  have stages : stage (shape.numVariables.val-1) (execute shape proof fuel (initial t shape proof) w).1 ≤ 44 := by omega
  have cap := bound.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ stages) _)
  have arithmetic (P U : ℕ) : P+U+44*U = P+45*U := by omega
  exact cap.trans_eq (arithmetic _ _)

private theorem growth_from_prices (shape : Shape) (proof : Instance)
    (vars : shape.numVariables.val = 19)
    (prices : Prices shape proof ((NativeGoldPackedZeroWire.instanceCodec.encode proof).length+296))
    (t : Transcript) (fuel : ℕ) (w : World) :
    (execute shape proof fuel (initial t shape proof) w).1.inner.state.transcript.input.length ≤
      t.input.length + 45*((NativeGoldPackedZeroWire.instanceCodec.encode proof).length+296) := by
  exact growth_from_prices_le shape proof vars.le prices t fuel w

/-- Uniform in proof contents, oracle answers and driver fuel, including
partial and rejected executions. Only the single zerocheck's own bytes
occur in the growth term. -/
theorem hadamard_zero_growth (shape : Shape) (proof : Instance)
    (fixed : NativeGoldPbsHadamardShape.build 19 4 16 = some shape)
    (t : Transcript) (fuel : ℕ) (w : World) :
    (execute shape proof fuel (initial t shape proof) w).1.inner.state.transcript.input.length ≤
      t.input.length + 45*((NativeGoldPackedZeroWire.instanceCodec.encode proof).length+296) := by
  have vars : ((NativeGoldPbsHadamardShape.build 19 4 16).map (fun s => s.numVariables.val)).getD 0 = 19 := by decide +kernel
  rw [fixed] at vars
  change shape.numVariables.val = 19 at vars
  exact growth_from_prices shape proof vars (hadamard_prices shape proof fixed) t fuel w

/-- From authenticated binding through terminal-value binding, the first PCS
loop parent has an unconditional bound in transmitted bytes. -/
theorem opening_parent_bytes (bundle : ClassicalGoldRoleBundle.Bundle) (roots : ConstructedGoldPbsExternalSetup.Roots)
    (p : ConstructedGoldPbsExternalSetup.Packet Unit) (w : World) (binding : NativeGoldPbsInnerBinding.Output)
    (bound : (run (NativeGoldPbsInnerBinding.start (NativeGoldPbsParameters.retained bundle)
      (ConstructedGoldPbsExternalSetup.publicSetup roots) p.statement p.proof.payload.sources
      (NativeGoldProfileParent.parent (NativeGoldProfileConstruction.description bundle.specification) roots.id)) w).run.1 = some binding)
    (runtime : Runtime) (attached : runtime.parent = binding.parent) (payload : runtime.proof = p.proof.payload.hadamard)
    (built : Built) (ok : construct (input bundle 8 1 p.proof.payload.sources.evaluations
      (ConstructedGoldPbsExternalSetup.publicSetup roots).br.roots) runtime = some built)
    (t : Transcript) (prepared : Prepared)
    (ready : (run (NativeGoldRelationPreflight.begin NativeGoldBlockCode.description.row built.context.parent built.context.shape
      built.context.sources built.context.proof.values built.context.proof.openings.val.length) w).run.1 = (t,some prepared))
    (fuel : ℕ) (claim : NativeGoldPackedZeroVerifier.Subclaim) (parent : Transcript)
    (terminal : NativeGoldRelationTerminal.terminal (execute built.context.shape built.context.proof.zero fuel
      (initial t built.context.shape built.context.proof.zero) w).1.inner.state.transcript built.context.shape claim
      built.context.proof.values = some parent) :
    parent.input.length ≤ 46*(requestCodec.encode p).length+23665 := by
  have before := ConstructedGoldPbsExternalHadamardCost.first_challenge_parent_bytes bundle roots p w binding bound
    runtime attached built ok t prepared ready
  have zero := hadamard_zero_growth _ built.context.proof.zero
    (ConstructedGoldPbsExternalHadamardCost.fixed_shape _ _ _ _ _ _ ok).2 t fuel w
  have same := (NativeGoldRelationTerminal.terminal_spec _ _ _ _ _ terminal).2
  rw [same,NativeGoldRelationTerminal.bindValues,frame_size]
  have proofAt := (NativeGoldPbsHadamardContext.construct_spec _ _ _ ok).2.2.2.2.2.2.1.trans payload
  have sizes := packet_parts p
  change (NativeGoldPackedZeroWire.instanceCodec.encode p.proof.payload.hadamard.zero).length+
    (NativeGoldPackedZeroWire.firstCodec.encode p.proof.payload.hadamard.values).length ≤ _ at sizes
  rw [←proofAt] at sizes
  have : (NativeTranscript.utf8 "packed relation terminal values").length = 31 := by decide +kernel
  omega

/-- The entire actual continuation, including every rejection before and
inside the opening loop. No separately supplied transcript-size premise. -/
theorem hadamard_after_zero_volume {M : Type} (bundle : ClassicalGoldRoleBundle.Bundle)
    (roots : ConstructedGoldPbsExternalSetup.Roots) (p : ConstructedGoldPbsExternalSetup.Packet Unit) (w : World)
    (binding : NativeGoldPbsInnerBinding.Output)
    (bound : (run (NativeGoldPbsInnerBinding.start (NativeGoldPbsParameters.retained bundle)
      (ConstructedGoldPbsExternalSetup.publicSetup roots) p.statement p.proof.payload.sources
      (NativeGoldProfileParent.parent (NativeGoldProfileConstruction.description bundle.specification) roots.id)) w).run.1 = some binding)
    (runtime : Runtime) (attached : runtime.parent = binding.parent) (payload : runtime.proof = p.proof.payload.hadamard)
    (built : Built) (ok : construct (input bundle 8 1 p.proof.payload.sources.evaluations
      (ConstructedGoldPbsExternalSetup.publicSetup roots).br.roots) runtime = some built)
    (t : Transcript) (prepared : Prepared)
    (ready : (run (NativeGoldRelationPreflight.begin NativeGoldBlockCode.description.row built.context.parent built.context.shape
      built.context.sources built.context.proof.values built.context.proof.openings.val.length) w).run.1 = (t,some prepared))
    (fuel : ℕ) (choose : NativeGoldPcsProgram.Scheduler M) (quiet : ∀ q ws m v, (run (choose q ws m) v).run.2 = [])
    (mem : M) :
    let b := (requestCodec.encode p).length
    let q := (ClassicalGoldRoleBundle.parameters bundle .coefficients).queries.val
    let ctx := built.context
    let machine := (execute ctx.shape ctx.proof.zero fuel (initial t ctx.shape ctx.proof.zero) w).1
    let log := (run (NativeGoldRelationVerification.afterZero ctx prepared machine choose mem) w).run.2
    ¬ConstructedGoldPbsExternalRetryRisk.Slow log w →
      ConstructedGoldPbsExternalVerifier.observationWork log ≤ 324852*(47*b+23665+33*(6865+8*q))+5*b := by
  dsimp only
  unfold NativeGoldRelationVerification.afterZero
  split <;> try exact fun _ => Nat.zero_le _
  rename_i claim h
  generalize hterm : NativeGoldRelationTerminal.terminal _ _ _ _ = result
  cases result with
  | none => exact fun _ => Nat.zero_le _
  | some parent =>
    have sized := opening_parent_bytes bundle roots p w binding bound runtime attached payload built ok t prepared ready
      fuel claim parent hterm
    cases NativeGoldPcsWire.fromPairs claim.query with
    | none => exact fun _ => Nat.zero_le _
    | some query =>
      simp only [OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
      intro safe
      have paid := ConstructedGoldPbsExternalOpeningVolume.hadamard_opening_payload_volume bundle p _ runtime built ok payload
        query parent choose quiet mem w safe
      exact paid.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 324852 (by omega)) _)

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalZeroGrowth
