module
public import FormalProof4FHE.HasteBoots.NativeGoldSingleZeroReturned
@[expose] public section

/-! Successful single execution has passed the original late tail guards.
The invariant follows the actual tail-bound flag through preparation,
sampling, suspension and completion. It does not check the tail at entry. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldSingleTailGuards
open NativeGoldSingleZeroVerifier
open NativeGoldPackedShape (Shape)
open NativeGoldPackedZeroWire (Instance)
open NativeGoldPackedZeroVerifier (Ready Request Subclaim)
open NativeTranscript (Transcript)
open InputIndexedOracle (World)

def Checked (shape : Shape) (proof : Instance) : Prop :=
  ∃ before expected bound, NativeGoldSingleZeroWire.beginTail before shape proof expected = some bound

def Valid (shape : Shape) (proof : Instance) (machine : Machine) : Prop :=
  (machine.tailBound = true → Checked shape proof) ∧
    ∀ claims, machine.inner.control = .finished claims → machine.tailBound = true

private theorem ready_valid (shape : Shape) (proof : Instance) (machine : Machine) (phase : Ready)
    (checked : machine.tailBound = true → Checked shape proof) :
    Valid shape proof {machine with inner.control := .ready phase} :=
  ⟨checked,by intro claims finished; cases finished⟩

private theorem failed_valid (shape : Shape) (proof : Instance) (machine : Machine)
    (reason : NativeGoldPackedZeroVerifier.Error) (checked : machine.tailBound = true → Checked shape proof) :
    Valid shape proof (fail machine reason) :=
  ⟨checked,by intro claims finished; cases finished⟩

private theorem sampling_valid (shape : Shape) (proof : Instance) (machine : Machine)
    (request : Request) (field : NativeFieldVector.State)
    (checked : machine.tailBound = true → Checked shape proof) :
    Valid shape proof {machine with inner.control := .sampling request field} :=
  ⟨checked,by intro claims finished; cases finished⟩

theorem initial_valid (parent : Transcript) (shape : Shape) (proof : Instance) :
    Valid shape proof (initial parent shape proof) := by
  unfold initial
  split
  · constructor
    · intro impossible
      cases impossible
    · intro claims finished
      cases finished
  · constructor
    · intro impossible
      cases impossible
    · intro claims finished
      cases finished

def PreparedValid (shape : Shape) (proof : Instance) : Machine ⊕ (Machine × Request) → Prop
  | .inl stopped => Valid shape proof stopped
  | .inr (bound,_) => bound.tailBound = true → Checked shape proof

theorem prepare_valid (shape : Shape) (proof : Instance) (phase : Ready) (machine : Machine)
    (previous : Valid shape proof machine) : PreparedValid shape proof (prepare phase shape proof machine) := by
  cases phase with
  | equality =>
      simp only [prepare]
      split
      · split
        · exact previous.1
        · exact failed_valid shape proof machine _ previous.1
      · exact ready_valid shape proof machine _ previous.1
  | first =>
      simp only [prepare]
      split
      · exact previous.1
      · exact failed_valid shape proof machine _ previous.1
  | round =>
      simp only [prepare]
      split
      · split
        · exact failed_valid shape proof machine _ previous.1
        · rename_i expected expectedAt
          split
          · exact failed_valid shape proof machine _ previous.1
          · rename_i before computed
            exact ⟨fun _ => ⟨machine.inner.state.transcript,expected,before,computed⟩,
              by intro claims finished; cases finished⟩
      · rename_i bound
        have isBound : machine.tailBound = true := by cases flag : machine.tailBound <;> simp_all
        split
        · split
          · split
            · exact failed_valid shape proof machine _ previous.1
            · split
              · exact failed_valid shape proof machine _ previous.1
              · split
                · exact previous.1
                · exact failed_valid shape proof machine _ previous.1
          · exact failed_valid shape proof machine _ previous.1
        · exact ⟨previous.1,fun _ _ => isBound⟩

theorem after_valid (shape : Shape) (proof : Instance) (machine : Machine) (request : Request)
    (status : NativeFieldVector.Status) (previous : Valid shape proof machine) :
    Valid shape proof (afterField proof machine request status) := by
  cases status with
  | suspended field => exact sampling_valid shape proof machine request field previous.1
  | finished coefficients after =>
      simp only [afterField,NativeGoldPackedZeroVerifier.afterField]
      split
      · exact failed_valid shape proof _ _ previous.1
      · cases purpose : request.purpose with
        | equality index width tailVars =>
            simp only
            exact ready_valid shape proof _ _ previous.1
        | first width =>
            simp only
            split
            · exact failed_valid shape proof _ _ previous.1
            · split
              · exact failed_valid shape proof _ _ previous.1
              · exact ready_valid shape proof _ _ previous.1
        | round width packet =>
            simp only
            split
            · exact failed_valid shape proof _ _ previous.1
            · split
              · exact failed_valid shape proof _ _ previous.1
              · exact ready_valid shape proof _ _ previous.1

theorem tick_valid (shape : Shape) (proof : Instance) (machine : Machine) (world : World)
    (previous : Valid shape proof machine) : Valid shape proof (tickExecute shape proof machine world).1 := by
  cases control : machine.inner.control with
  | failed error => simpa only [tickExecute,control] using previous
  | finished claims => simpa only [tickExecute,control] using previous
  | ready phase =>
      have valid := prepare_valid shape proof phase machine previous
      cases prepared : prepare phase shape proof machine with
      | inl stopped =>
          rw [prepared] at valid
          simpa only [tickExecute,control,prepared,PreparedValid] using valid
      | inr pair =>
          rcases pair with ⟨bound,request⟩
          rw [prepared] at valid
          simp only [tickExecute,control,prepared]
          exact sampling_valid shape proof bound request _ valid
  | sampling request field =>
      simp only [tickExecute,control]
      exact after_valid shape proof machine request _ previous

theorem execute_valid (shape : Shape) (proof : Instance) (fuel : ℕ) (machine : Machine) (world : World)
    (previous : Valid shape proof machine) : Valid shape proof (execute shape proof fuel machine world).1 := by
  induction fuel generalizing machine with
  | zero => exact previous
  | succ fuel ih => exact ih _ (tick_valid shape proof machine world previous)

theorem initialized (parent : Transcript) (shape : Shape) (proof : Instance) (fuel : ℕ) (world : World)
    (claims : List Subclaim)
    (finished : (execute shape proof fuel (initial parent shape proof) world).1.inner.control = .finished claims) :
    Checked shape proof := by
  have valid := execute_valid shape proof fuel _ world (initial_valid parent shape proof)
  exact valid.1 (valid.2 claims finished)

theorem guards (parent : Transcript) (shape : Shape) (proof : Instance) (fuel : ℕ) (world : World)
    (claims : List Subclaim)
    (finished : (execute shape proof fuel (initial parent shape proof) world).1.inner.control = .finished claims) :
    ∃ info, NativeGoldPackedZeroPreflight.metadata shape = some info ∧
      proof.rest.val.length = info.reduced.numVariables.val ∧
      ∀ message ∈ proof.rest.val, message.val.length = info.tailDegree+1 := by
  obtain ⟨bound,info,begun,_⟩ := NativeGoldSingleZeroReturned.returned parent shape proof fuel world claims finished
  have metadata := (NativeGoldSingleZeroWire.begin_spec parent bound shape proof info begun).1
  have actual := NativeGoldPackedZeroPreflight.metadata_spec shape info metadata
  obtain ⟨before,expected,after,checked⟩ := initialized parent shape proof fuel world claims finished
  obtain ⟨reduced,degree,_,reducedAt,degreeAt,count,widths,_⟩ :=
    NativeGoldSingleZeroWire.beginTail_spec before after shape proof expected checked
  have same := Option.some.inj (actual.2.2.1.symm.trans reducedAt)
  subst reduced
  have sameDegree := Option.some.inj (actual.2.2.2.symm.trans degreeAt)
  subst degree
  exact ⟨info,metadata,count,widths⟩

end FormalProof4FHE.HasteBoots.NativeGoldSingleTailGuards
