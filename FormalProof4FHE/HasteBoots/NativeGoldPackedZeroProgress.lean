module
public import FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions
@[expose] public section

/-! Phase-sensitive native packed execution invariant. Round entries retain
the original packet, individual recurrence check, actual interpolation and
matrix construction, and their completed field draw. The chain connects
each prior claim to the preceding original update. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldPackedZeroProgress
open NativeGoldPackedZeroVerifier
open NativeGoldPackedZeroDimensions
open NativeGoldPackedZeroWire (Statement Proof)
open NativeGoldCoefficientsQuery (Pair)
open NativeFieldRepresentation (GoldWord)
open NativeTranscript (Transcript)
open InputIndexedOracle (World)

structure RoundValid (proof : Proof) (width index : ℕ) (entry : CompletedRound) : Prop where
  ordinal : entry.packet.round.val = index
  packet : NativeGoldPackedBatchRoundPacket.packet entry.packet.round proof = some entry.packet
  checked : check width entry.packet.messages.val entry.priorExpected = true
  updated : NativeGoldPackedBatchUpdate.update entry.priorExpected entry.packet.messages.val entry.challenges = some entry.expected
  pair : NativeGoldPackedChallengePair.challengePair entry.challenges = some entry.pair
  values : entry.challenges = entry.draw.coefficients.values.map NativePrimeRequest.goldWord
  purpose : entry.draw.request.purpose = .round width entry.packet
  count : entry.draw.request.count.val = width

def Chain (proof : Proof) (width : ℕ) : ℕ → List (List GoldWord) → List CompletedRound → List (List GoldWord) → Prop
  | _,prior,[],expected => expected = prior
  | index,prior,entry::rest,expected => entry.priorExpected = prior ∧ RoundValid proof width index entry ∧
      Chain proof width (index+1) entry.expected rest expected

theorem chain_append (proof : Proof) (width index : ℕ) (prior expected : List (List GoldWord))
    (entries : List CompletedRound) (chain : Chain proof width index prior entries expected) (entry : CompletedRound)
    (next : RoundValid proof width (index+entries.length) entry) (linked : entry.priorExpected = expected) :
    Chain proof width index prior (entries++[entry]) entry.expected := by
  induction entries generalizing index prior with
  | nil =>
      change expected = prior at chain
      exact ⟨linked.trans chain,by simpa only [List.length_nil,Nat.add_zero] using next,rfl⟩
  | cons head rest ih =>
      rcases chain with ⟨first,valid,later⟩
      refine ⟨first,valid,ih (index+1) head.expected later ?_⟩
      simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm 1] using next

structure Snapshot where
  equalityIndex : ℕ
  equalities : List (List (List GoldWord))
  mixing : List GoldWord
  firstPair : Option Pair
  round : ℕ
  expected : List (List GoldWord)
  tail : List Pair
  draws : List Draw
  rounds : List CompletedRound

theorem chain_at (proof : Proof) (width index : ℕ) (prior expected : List (List GoldWord))
    (entries : List CompletedRound) (chain : Chain proof width index prior entries expected)
    (position : ℕ) (entry : CompletedRound) (found : entries[position]? = some entry) :
    RoundValid proof width (index+position) entry := by
  induction entries generalizing index prior position with
  | nil => simp only [List.getElem?_nil] at found; cases found
  | cons head rest ih =>
      rcases chain with ⟨_,valid,later⟩
      cases position with
      | zero =>
          have same := Option.some.inj found
          subst entry
          simpa only [Nat.add_zero] using valid
      | succ position =>
          have next := ih (index+1) head.expected later position found
          simpa only [Nat.add_assoc,Nat.add_comm 1] using next

theorem chain_counts_at (proof : Proof) (width index : ℕ) (prior expected : List (List GoldWord))
    (entries : List CompletedRound) (chain : Chain proof width index prior entries expected)
    (position : ℕ) (entry : CompletedRound) (found : entries[position]? = some entry) :
    entry.priorExpected.length = prior.length ∧ entry.expected.length = prior.length := by
  induction entries generalizing index prior position with
  | nil => simp only [List.getElem?_nil] at found; cases found
  | cons head rest ih =>
      rcases chain with ⟨linked,valid,later⟩
      have count := (NativeGoldPackedBatchUpdate.update_length _ _ _ _ valid.updated).trans (congrArg List.length linked)
      cases position with
      | zero =>
          have same := Option.some.inj found
          subst entry
          exact ⟨congrArg List.length linked,count⟩
      | succ position =>
          have next := ih (index+1) head.expected later position found
          exact ⟨next.1.trans count,next.2.trans count⟩

/-- Only projections are used; this view never constructs an execution. -/
abbrev snapshot (machine : Machine) : Snapshot :=
  ⟨machine.state.equalityIndex,machine.state.equalities,machine.state.mixing,machine.state.firstPair,
    machine.state.round,machine.state.expected,machine.state.tail,machine.draws,machine.rounds⟩

def FirstHistory (proof : Proof) (width : ℕ) (machine : Snapshot) : Prop :=
  ∃ draw first initialExpected, draw ∈ machine.draws ∧ draw.request.purpose = .first width ∧
    draw.request.count.val = width*width+width ∧
    machine.mixing = (draw.coefficients.values.map NativePrimeRequest.goldWord).take (width*width) ∧
    machine.firstPair = some first ∧
    NativeGoldPackedChallengePair.challengePair
      ((draw.coefficients.values.map NativePrimeRequest.goldWord).drop (width*width)) = some first ∧
    NativeGoldPackedFirstReduction.initialBatch width proof machine.mixing
      ((draw.coefficients.values.map NativePrimeRequest.goldWord).drop (width*width)) = some initialExpected ∧
    Chain proof width 0 initialExpected machine.rounds machine.expected

abbrev FirstRun (proof : Proof) (width : ℕ) (machine : Machine) := FirstHistory proof width (snapshot machine)

structure EqualityFacts {statement : Statement} {proof : Proof} (geometry : Geometry statement proof) (machine : Snapshot) : Prop where
  count : machine.equalities.length = machine.equalityIndex
  bound : machine.equalityIndex ≤ statement.val.length
  widths : ∀ points ∈ machine.equalities, points.length = geometry.first.width.val ∧
    ∀ point ∈ points, point.length = geometry.first.numVariables.val-1

abbrev EqualityData {statement : Statement} {proof : Proof} (geometry : Geometry statement proof) (machine : Machine) :=
  EqualityFacts geometry (snapshot machine)

structure BeforeFacts {statement : Statement} {proof : Proof} (geometry : Geometry statement proof) (machine : Snapshot) : Prop where
  equalities : EqualityFacts geometry machine
  first : machine.firstPair = none
  round : machine.round = 0
  tail : machine.tail = []
  rounds : machine.rounds = []

abbrev Before {statement : Statement} {proof : Proof} (geometry : Geometry statement proof) (machine : Machine) :=
  BeforeFacts geometry (snapshot machine)

structure AfterFacts {statement : Statement} {proof : Proof} (geometry : Geometry statement proof) (machine : Snapshot) : Prop where
  equalities : EqualityFacts geometry machine
  done : machine.equalityIndex = statement.val.length
  mixing : machine.mixing.length = geometry.first.width.val*geometry.first.width.val
  expectedCount : machine.expected.length = proof.val.length
  expectedWidths : ∀ row ∈ machine.expected, row.length = geometry.first.width.val
  round : machine.round = machine.rounds.length
  tail : machine.tail = machine.rounds.map CompletedRound.pair
  bound : machine.round ≤ geometry.first.numVariables.val-1
  origin : FirstHistory proof geometry.first.width.val machine
  draws : ∀ entry ∈ machine.rounds, entry.draw ∈ machine.draws
  drawSuffix : ∃ initialDraws firstDraw,
    machine.draws = (initialDraws ++ [firstDraw]) ++ machine.rounds.map CompletedRound.draw ∧
    firstDraw.request.purpose = .first geometry.first.width.val ∧
    machine.mixing = (firstDraw.coefficients.values.map NativePrimeRequest.goldWord).take
      (geometry.first.width.val * geometry.first.width.val) ∧
    NativeGoldPackedChallengePair.challengePair
      ((firstDraw.coefficients.values.map NativePrimeRequest.goldWord).drop
        (geometry.first.width.val * geometry.first.width.val)) = machine.firstPair

abbrev After {statement : Statement} {proof : Proof} (geometry : Geometry statement proof) (machine : Machine) :=
  AfterFacts geometry (snapshot machine)

/-- Native tail-round draws occupy consecutive positions at the end of
the draw log, so their relative indices agree with the round positions. -/
theorem round_draw_at {statement : Statement} {proof : Proof} {geometry : Geometry statement proof}
    {machine : Machine} (after : After geometry machine) (position : ℕ) (entry : CompletedRound)
    (found : machine.rounds[position]? = some entry) :
    machine.draws[machine.draws.length - machine.rounds.length + position]? = some entry.draw := by
  obtain ⟨initialDraws, firstDraw, suffix, _⟩ := after.drawSuffix
  change machine.draws = (initialDraws ++ [firstDraw]) ++ machine.rounds.map CompletedRound.draw at suffix
  rw [suffix, List.length_append, List.length_map, Nat.add_sub_cancel,
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_map, found]
  rfl

theorem draw_offset_positive {statement : Statement} {proof : Proof} {geometry : Geometry statement proof}
    {machine : Machine} (after : After geometry machine) :
    0 < machine.draws.length - machine.rounds.length := by
  obtain ⟨initialDraws, firstDraw, suffix, _⟩ := after.drawSuffix
  change machine.draws = (initialDraws ++ [firstDraw]) ++ machine.rounds.map CompletedRound.draw at suffix
  simp [suffix]
  omega

/-- The draw immediately before the tail is the first reduction draw,
including its actual split between mixing words and interpolation points. -/
theorem first_draw_at {statement : Statement} {proof : Proof} {geometry : Geometry statement proof}
    {machine : Machine} (after : After geometry machine) :
    ∃ firstDraw,
      machine.draws[machine.draws.length - machine.rounds.length - 1]? = some firstDraw ∧
      firstDraw.request.purpose = .first geometry.first.width.val ∧
      machine.state.mixing = (firstDraw.coefficients.values.map NativePrimeRequest.goldWord).take
        (geometry.first.width.val * geometry.first.width.val) ∧
      NativeGoldPackedChallengePair.challengePair
        ((firstDraw.coefficients.values.map NativePrimeRequest.goldWord).drop
          (geometry.first.width.val * geometry.first.width.val)) = machine.state.firstPair := by
  obtain ⟨initialDraws, firstDraw, suffix, purpose, mixing, pair⟩ := after.drawSuffix
  refine ⟨firstDraw, ?_, purpose, mixing, pair⟩
  change machine.draws = (initialDraws ++ [firstDraw]) ++ machine.rounds.map CompletedRound.draw at suffix
  rw [suffix, List.length_append, List.length_map, Nat.add_sub_cancel,
    List.length_append, List.length_singleton, Nat.add_sub_cancel, List.append_assoc,
    List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

def ReadyValid {statement : Statement} {proof : Proof} (geometry : Geometry statement proof) (phase : Ready) (machine : Machine) : Prop :=
  match phase with
  | .equality => Before geometry machine
  | .first => Before geometry machine ∧ machine.state.equalityIndex = statement.val.length
  | .round => After geometry machine

def RequestValid {statement : Statement} {proof : Proof} (geometry : Geometry statement proof) (request : Request) (machine : Machine) : Prop :=
  match request.purpose with
  | .equality index width tailVars => Before geometry machine ∧ index.val = machine.state.equalityIndex ∧
      machine.state.equalityIndex < statement.val.length ∧ width = geometry.first.width.val ∧
      tailVars = geometry.first.numVariables.val-1 ∧ request.count.val = width*tailVars
  | .first width => Before geometry machine ∧ machine.state.equalityIndex = statement.val.length ∧
      width = geometry.first.width.val ∧ request.count.val = width*width+width
  | .round width packet => After geometry machine ∧ width = geometry.first.width.val ∧ request.count.val = width ∧
      packet.round.val = machine.state.round ∧
      NativeGoldPackedBatchRoundPacket.packet packet.round proof = some packet ∧
      check width packet.messages.val machine.state.expected = true ∧
      machine.state.round < geometry.first.numVariables.val-1

def Valid {statement : Statement} {proof : Proof} (geometry : Geometry statement proof) (machine : Machine) : Prop :=
  match machine.control with
  | .failed _ => True
  | .ready phase => ReadyValid geometry phase machine
  | .sampling request _ => RequestValid geometry request machine
  | .finished output => After geometry machine ∧ machine.state.round = geometry.first.numVariables.val-1 ∧
      ∃ first, machine.state.firstPair = some first ∧ claims statement machine first = some output

theorem initial_valid (transcript bound : Transcript) (statement : Statement) (proof : Proof)
    (infos : List NativeGoldPackedZeroPreflight.Info)
    (accepted : NativeGoldPackedZeroPreflight.beginVerify transcript statement proof = .ok (bound,infos))
    (geometry : Geometry statement proof) : Valid geometry (initial transcript statement proof) := by
  simp only [initial,accepted]
  exact ⟨⟨rfl,Nat.zero_le _,by simp only [List.not_mem_nil,false_implies,implies_true]⟩,rfl,rfl,rfl,rfl⟩

theorem finish_valid {statement : Statement} {proof : Proof} (geometry : Geometry statement proof) (machine : Machine)
    (previous : After geometry machine) (complete : machine.state.round = geometry.first.numVariables.val-1) :
    Valid geometry (finish statement machine) := by
  unfold finish
  split
  · trivial
  · rename_i first found
    split
    · trivial
    · rename_i output computed
      exact ⟨previous,complete,first,found,computed⟩

def PreparedValid {statement : Statement} {proof : Proof} (geometry : Geometry statement proof) : Machine ⊕ (Machine × Request) → Prop
  | .inl stopped => Valid geometry stopped
  | .inr (bound,request) => RequestValid geometry request bound

theorem prepare_valid {statement : Statement} {proof : Proof} (geometry : Geometry statement proof)
    (phase : Ready) (machine : Machine) (previous : ReadyValid geometry phase machine) :
    PreparedValid geometry (prepare phase statement proof machine) := by
  cases phase with
  | equality =>
      change Before geometry machine at previous
      simp only [prepare]
      split
      · rename_i missing
        have outside := List.getElem?_eq_none_iff.mp missing
        exact ⟨previous,Nat.le_antisymm previous.equalities.bound outside⟩
      · rename_i shape found
        have inside := List.getElem?_eq_some_iff.mp found
        have same := geometry.common shape (List.mem_of_getElem? found)
        split
        · split
          · exact ⟨previous,rfl,inside.1,congrArg (fun n : NativeUsizeMessage.Usize => n.val) same.2,
              congrArg (fun n : NativeUsizeMessage.Usize => n.val-1) same.1,rfl⟩
          · trivial
        · trivial
  | first =>
      rcases previous with ⟨previous,done⟩
      simp only [prepare,geometry.head]
      split
      · exact ⟨previous,done,rfl,rfl⟩
      · trivial
  | round =>
      change After geometry machine at previous
      simp only [prepare,geometry.head]
      split
      · rename_i inside
        split
        · split
          · trivial
          · rename_i packet found
            split
            · rename_i checked
              have ordinal : packet.round.val = machine.state.round := by
                unfold NativeGoldPackedBatchRoundPacket.packet at found
                obtain ⟨messages,_,rest⟩ := Option.bind_eq_some_iff.mp found
                split at rest
                · cases Option.some.inj rest; rfl
                · contradiction
              exact ⟨previous,rfl,rfl,ordinal,by simpa only [←ordinal] using found,checked,inside⟩
            · trivial
        · trivial
      · rename_i outside
        exact finish_valid geometry machine previous (Nat.le_antisymm previous.bound (Nat.le_of_not_gt outside))

theorem after_valid {statement : Statement} {proof : Proof} (geometry : Geometry statement proof)
    (machine : Machine) (request : Request) (previous : RequestValid geometry request machine)
    (status : NativeFieldVector.Status) : Valid geometry (afterField proof machine request status) := by
  cases status with
  | suspended field => exact previous
  | finished coefficients after =>
      simp only [afterField]
      split
      · trivial
      · rename_i size
        have count : (coefficients.values.map NativePrimeRequest.goldWord).length = request.count.val := by
          simpa only [ne_eq,not_not] using size
        cases purpose : request.purpose with
        | equality index width tailVars =>
            simp only [RequestValid,purpose] at previous ⊢
            rcases previous with ⟨previous,indexAt,inside,widthAt,tailAt,requested⟩
            subst width
            subst tailVars
            have dimensions := equalityPoints_dimensions geometry.first.width.val (geometry.first.numVariables.val-1)
              (coefficients.values.map NativePrimeRequest.goldWord) (count.trans requested)
            refine ⟨⟨?_,?_,?_⟩,previous.first,previous.round,previous.tail,previous.rounds⟩
            · simp only [List.length_append,List.length_singleton,previous.equalities.count,indexAt]
            · change index.val+1 ≤ statement.val.length
              rw [indexAt]
              exact Nat.succ_le_of_lt inside
            · intro points member
              rcases List.mem_append.mp member with old | current
              · exact previous.equalities.widths points old
              · cases List.mem_singleton.mp current
                exact dimensions
        | first width =>
            simp only [RequestValid,purpose] at previous ⊢
            rcases previous with ⟨previous,done,widthAt,requested⟩
            subst width
            cases paired : NativeGoldPackedChallengePair.challengePair
                ((coefficients.values.map NativePrimeRequest.goldWord).drop (geometry.first.width.val*geometry.first.width.val)) with
            | none => trivial
            | some pair =>
                cases initialized : NativeGoldPackedFirstReduction.initialBatch geometry.first.width.val proof
                    ((coefficients.values.map NativePrimeRequest.goldWord).take (geometry.first.width.val*geometry.first.width.val))
                    ((coefficients.values.map NativePrimeRequest.goldWord).drop (geometry.first.width.val*geometry.first.width.val)) with
                | none => trivial
                | some expected =>
                    have dimensions := initialBatch_dimensions geometry.first.width.val proof _ _ expected initialized
                    have noRounds : machine.rounds = [] := previous.rounds
                    refine ⟨⟨previous.equalities.count,previous.equalities.bound,previous.equalities.widths⟩,done,?_,dimensions.1,dimensions.2,?_,?_,Nat.zero_le _,?_,?_,?_⟩
                    · change ((coefficients.values.map NativePrimeRequest.goldWord).take
                        (geometry.first.width.val*geometry.first.width.val)).length = _
                      rw [List.length_take,count,requested]
                      omega
                    · change 0 = machine.rounds.length
                      rw [noRounds]; rfl
                    · change [] = machine.rounds.map CompletedRound.pair
                      rw [noRounds]; rfl
                    · refine ⟨⟨request,coefficients,after⟩,pair,expected,?_,purpose,requested,rfl,rfl,paired,initialized,?_⟩
                      · exact List.mem_append_right _ List.mem_cons_self
                      · change Chain proof geometry.first.width.val 0 expected machine.rounds expected
                        rw [noRounds]; rfl
                    · change ∀ entry ∈ machine.rounds, entry.draw ∈ _
                      rw [noRounds]
                      simp only [List.not_mem_nil,false_implies,implies_true]
                    · refine ⟨machine.draws, ⟨request, coefficients, after⟩, ?_, purpose, rfl, paired⟩
                      change machine.draws ++ [⟨request, coefficients, after⟩] =
                        (machine.draws ++ [⟨request, coefficients, after⟩]) ++ machine.rounds.map CompletedRound.draw
                      simp [noRounds]
        | round width packet =>
            simp only [RequestValid,purpose] at previous ⊢
            rcases previous with ⟨previous,widthAt,requested,ordinal,packetRead,checked,inside⟩
            subst width
            cases updated : NativeGoldPackedBatchUpdate.update machine.state.expected packet.messages.val
                (coefficients.values.map NativePrimeRequest.goldWord) with
            | none => trivial
            | some expected =>
                cases paired : NativeGoldPackedChallengePair.challengePair
                    (coefficients.values.map NativePrimeRequest.goldWord) with
                | none => trivial
                | some pair =>
                    let draw : Draw := ⟨request,coefficients,after⟩
                    let entry : CompletedRound := ⟨packet,coefficients.values.map NativePrimeRequest.goldWord,pair,
                      machine.state.expected,expected,draw⟩
                    have dimensions := update_dimensions geometry.first.width.val machine.state.expected packet.messages.val
                      (coefficients.values.map NativePrimeRequest.goldWord) expected previous.expectedWidths (count.trans requested) updated
                    have current : RoundValid proof geometry.first.width.val machine.rounds.length entry :=
                      ⟨ordinal.trans previous.round,packetRead,checked,updated,paired,rfl,purpose,requested⟩
                    have oldRound : machine.state.round = machine.rounds.length := previous.round
                    have oldTail : machine.state.tail = machine.rounds.map CompletedRound.pair := previous.tail
                    refine ⟨⟨previous.equalities.count,previous.equalities.bound,previous.equalities.widths⟩,previous.done,previous.mixing,
                      dimensions.1.trans previous.expectedCount,dimensions.2,?_,?_,Nat.succ_le_of_lt inside,?_,?_,?_⟩
                    · change machine.state.round+1 = (machine.rounds++[entry]).length
                      simp only [List.length_append,List.length_singleton,oldRound]
                    · change machine.state.tail++[pair] = (machine.rounds++[entry]).map CompletedRound.pair
                      simp only [List.map_append,List.map_cons,List.map_nil,oldTail]
                      rfl
                    · obtain ⟨firstDraw,first,initialExpected,member,firstPurpose,firstCount,mixing,firstAt,firstPair,initialized,chain⟩ := previous.origin
                      refine ⟨firstDraw,first,initialExpected,List.mem_append_left _ member,firstPurpose,firstCount,
                        mixing,firstAt,firstPair,initialized,?_⟩
                      exact chain_append proof geometry.first.width.val 0 initialExpected machine.state.expected machine.rounds chain entry
                        (by simpa only [Nat.zero_add] using current) rfl
                    · change ∀ next ∈ machine.rounds++[entry], next.draw ∈ machine.draws++[draw]
                      intro next member
                      rcases List.mem_append.mp member with old | current
                      · exact List.mem_append_left _ (previous.draws next old)
                      · cases List.mem_singleton.mp current
                        exact List.mem_append_right _ List.mem_cons_self
                    · obtain ⟨initialDraws, firstDraw, original, purpose, mixing, pairedFirst⟩ := previous.drawSuffix
                      refine ⟨initialDraws, firstDraw, ?_, purpose, mixing, pairedFirst⟩
                      change machine.draws ++ [draw] =
                        (initialDraws ++ [firstDraw]) ++ (machine.rounds ++ [entry]).map CompletedRound.draw
                      change machine.draws = (initialDraws ++ [firstDraw]) ++ machine.rounds.map CompletedRound.draw at original
                      rw [original, List.map_append, List.append_assoc]
                      rfl

theorem tick_valid {statement : Statement} {proof : Proof} (geometry : Geometry statement proof)
    (machine : Machine) (world : World) (previous : Valid geometry machine) :
    Valid geometry (tickExecute statement proof machine world).1 := by
  cases control : machine.control with
  | failed error => simpa only [tickExecute,control] using previous
  | finished output => simpa only [tickExecute,control] using previous
  | ready phase =>
      have active : ReadyValid geometry phase machine := by simpa only [Valid,control] using previous
      have valid := prepare_valid geometry phase machine active
      cases result : prepare phase statement proof machine with
      | inl stopped =>
          rw [result] at valid
          simpa only [tickExecute,control,result,PreparedValid] using valid
      | inr pair =>
          rcases pair with ⟨bound,request⟩
          rw [result] at valid
          change RequestValid geometry request bound at valid
          simp only [tickExecute,control,result,Valid]
          exact valid
  | sampling request field =>
      have active : RequestValid geometry request machine := by simpa only [Valid,control] using previous
      simp only [tickExecute,control]
      exact after_valid geometry machine request active _

theorem execute_valid {statement : Statement} {proof : Proof} (geometry : Geometry statement proof)
    (fuel : ℕ) (machine : Machine) (world : World) (previous : Valid geometry machine) :
    Valid geometry (execute statement proof fuel machine world).1 := by
  induction fuel generalizing machine with
  | zero => exact previous
  | succ fuel ih => exact ih _ (tick_valid geometry machine world previous)

end FormalProof4FHE.HasteBoots.NativeGoldPackedZeroProgress
