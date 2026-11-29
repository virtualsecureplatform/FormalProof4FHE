module
public import FormalProof4FHE.HasteBoots.NativeGoldSingleZeroVerifier
public import FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned
@[expose] public section

/-! The shared arithmetic/shape invariant is proved for the actual single
driver. Its proof uses the single preparation and execution, never a batch
execution or a fictitious batch framing. Singleton arrays are only the
internal representation of one original native equation. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldSingleZeroProgress
open NativeGoldSingleZeroVerifier
open NativeGoldPackedShape (Shape)
open NativeGoldPackedZeroWire (Instance)
open NativeGoldPackedZeroDimensions (Geometry)
open NativeGoldPackedZeroProgress (Valid ReadyValid RequestValid Before After)
open NativeGoldPackedZeroVerifier (Ready Request)
open NativeTranscript (Transcript)
open InputIndexedOracle (World)

theorem begin_geometry (parent bound : Transcript) (shape : Shape) (proof : Instance) (info : NativeGoldPackedZeroPreflight.Info)
    (computed : NativeGoldSingleZeroWire.begin parent shape proof = .ok (bound,info)) :
    Nonempty (Geometry (statement shape) (certificate proof)) := by
  have original := (NativeGoldSingleZeroWire.begin_spec parent bound shape proof info computed).1
  have positive := (NativeGoldPackedZeroPreflight.metadata_spec shape info original).2.1
  refine ⟨⟨shape,rfl,positive,rfl,?_⟩⟩
  intro entry member
  have same := List.mem_singleton.mp member
  subst entry
  exact ⟨rfl,rfl⟩

theorem initial_valid (parent bound : Transcript) (shape : Shape) (proof : Instance) (info : NativeGoldPackedZeroPreflight.Info)
    (computed : NativeGoldSingleZeroWire.begin parent shape proof = .ok (bound,info))
    (geometry : Geometry (statement shape) (certificate proof)) : Valid geometry (initial parent shape proof).inner := by
  simp only [initial,computed]
  exact ⟨⟨rfl,Nat.zero_le _,by simp only [List.not_mem_nil,false_implies,implies_true]⟩,rfl,rfl,rfl,rfl⟩

def PreparedValid {shape : Shape} {proof : Instance} (geometry : Geometry (statement shape) (certificate proof)) :
    Machine ⊕ (Machine × Request) → Prop
  | .inl stopped => Valid geometry stopped.inner
  | .inr (bound,request) => RequestValid geometry request bound.inner

theorem prepare_valid (shape : Shape) (proof : Instance) (geometry : Geometry (statement shape) (certificate proof))
    (phase : Ready) (machine : Machine) (previous : ReadyValid geometry phase machine.inner) :
    PreparedValid geometry (prepare phase shape proof machine) := by
  have firstAt : geometry.first = shape := Option.some.inj geometry.head.symm
  have widthAt : shape.width.val = geometry.first.width.val := by rw [firstAt]
  have tailAt : shape.numVariables.val-1 = geometry.first.numVariables.val-1 := by rw [firstAt]
  cases phase with
  | equality =>
      change Before geometry machine.inner at previous
      simp only [prepare]
      split
      · rename_i zero
        split
        · refine ⟨previous,zero.symm,?_,widthAt,tailAt,rfl⟩
          change machine.inner.state.equalityIndex < 1
          rw [zero]; decide
        · trivial
      · rename_i nonzero
        refine ⟨previous,?_⟩
        have bounded : machine.inner.state.equalityIndex ≤ 1 := previous.equalities.bound
        change machine.inner.state.equalityIndex = 1
        omega
  | first =>
      rcases previous with ⟨previous,done⟩
      simp only [prepare]
      split
      · exact ⟨previous,done,widthAt,rfl⟩
      · trivial
  | round =>
      change After geometry machine.inner at previous
      simp only [prepare]
      split
      · split
        · trivial
        · split
          · trivial
          · exact previous
      · split
        · rename_i inside
          split
          · split
            · trivial
            · rename_i packet found
              split
              · trivial
              · split
                · rename_i checked
                  have ordinal : packet.round.val = machine.inner.state.round := by
                    unfold NativeGoldPackedBatchRoundPacket.packet at found
                    obtain ⟨messages,_,rest⟩ := Option.bind_eq_some_iff.mp found
                    split at rest
                    · have same := congrArg (fun packet : NativeGoldPackedZeroWire.RoundPacket => packet.round.val) (Option.some.inj rest)
                      exact same.symm
                    · contradiction
                  exact ⟨previous,widthAt,rfl,ordinal,by simpa only [←ordinal] using found,checked,by simpa only [firstAt] using inside⟩
                · trivial
          · trivial
        · rename_i outside
          exact NativeGoldPackedZeroProgress.finish_valid geometry machine.inner previous
            (Nat.le_antisymm previous.bound (by rw [firstAt]; exact Nat.le_of_not_gt outside))

theorem tick_valid (shape : Shape) (proof : Instance) (geometry : Geometry (statement shape) (certificate proof))
    (machine : Machine) (world : World) (previous : Valid geometry machine.inner) :
    Valid geometry (tickExecute shape proof machine world).1.inner := by
  cases control : machine.inner.control with
  | failed error => simpa only [tickExecute,control] using previous
  | finished output => simpa only [tickExecute,control] using previous
  | ready phase =>
      have active : ReadyValid geometry phase machine.inner := by simpa only [Valid,control] using previous
      have valid := prepare_valid shape proof geometry phase machine active
      cases result : prepare phase shape proof machine with
      | inl stopped =>
          rw [result] at valid
          simpa only [tickExecute,control,result,PreparedValid] using valid
      | inr pair =>
          rcases pair with ⟨bound,request⟩
          rw [result] at valid
          change RequestValid geometry request bound.inner at valid
          simp only [tickExecute,control,result,Valid]
          exact valid
  | sampling request field =>
      have active : RequestValid geometry request machine.inner := by simpa only [Valid,control] using previous
      simp only [tickExecute,control,afterField]
      exact NativeGoldPackedZeroProgress.after_valid geometry machine.inner request active _

theorem execute_valid (shape : Shape) (proof : Instance) (geometry : Geometry (statement shape) (certificate proof))
    (fuel : ℕ) (machine : Machine) (world : World) (previous : Valid geometry machine.inner) :
    Valid geometry (execute shape proof fuel machine world).1.inner := by
  induction fuel generalizing machine with
  | zero => exact previous
  | succ fuel ih => exact ih _ (tick_valid shape proof geometry machine world previous)

end FormalProof4FHE.HasteBoots.NativeGoldSingleZeroProgress
