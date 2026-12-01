module
public import FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight
@[expose] public section

/-! Ordered original packed tail messages, with no default on an invalid
unchecked access. Initialized native preflight derives availability at every
original round. The packet is exactly the tuple bound before its challenge. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldPackedBatchRoundPacket
open NativeGoldPackedZeroWire (Statement Proof Instance Row RoundPacket)
open NativeGoldPackedZeroPreflight (Info)
open NativeGoldPackedShape (Shape)
open NativeUsizeMessage (Usize)
open NativeTranscript (Transcript)

def collect (round : ℕ) : List Instance → Option (List Row)
  | [] => some []
  | certificate::tail => (certificate.rest.val[round]?).bind (fun message =>
      (collect round tail).map (fun rest => message::rest))

def packet (round : Usize) (proof : Proof) : Option RoundPacket :=
  (collect round.val proof.val).bind (fun messages =>
    if fits : messages.length < 2^64 then some ⟨round,⟨messages,fits⟩⟩ else none)

theorem collect_related (round : ℕ) (instances : List Instance) (messages : List Row)
    (computed : collect round instances = some messages) :
    List.Forall₂ (fun certificate message => certificate.rest.val[round]? = some message) instances messages := by
  induction instances generalizing messages with
  | nil => have same := Option.some.inj computed; subst messages; exact .nil
  | cons certificate tail ih =>
      obtain ⟨message,found,mapped⟩ := Option.bind_eq_some_iff.mp computed
      obtain ⟨rest,read,same⟩ := Option.map_eq_some_iff.mp mapped
      cases same
      exact .cons found (ih rest read)

theorem collect_complete (round rounds : ℕ) (instances : List Instance)
    (uniform : ∀ certificate ∈ instances, certificate.rest.val.length = rounds) (inside : round < rounds) :
    ∃ messages, collect round instances = some messages := by
  induction instances with
  | nil => exact ⟨[],rfl⟩
  | cons certificate tail ih =>
      have bound : round < certificate.rest.val.length := by rw [uniform certificate List.mem_cons_self]; exact inside
      obtain ⟨rest,read⟩ := ih (fun entry member => uniform entry (List.mem_cons_of_mem certificate member))
      exact ⟨certificate.rest.val[round]::rest,by
        simp only [collect,List.getElem?_eq_getElem bound,Option.bind_some,read,Option.map_some]⟩

/-- Common dimensions and the original checked instance slots derive the
native tail length. No independent uniform-round or message-shape input. -/
theorem uniform_rounds (transcript bound : Transcript) (statement : Statement) (proof : Proof) (infos : List Info)
    (first : Shape) (accepted : NativeGoldPackedZeroPreflight.beginVerify transcript statement proof = .ok (bound,infos))
    (head : statement.val.head? = some first) :
    ∀ certificate ∈ proof.val, certificate.rest.val.length = first.numVariables.val-1 := by
  have ready := NativeGoldPackedZeroPreflight.beginVerify_spec transcript bound statement proof infos accepted
  obtain ⟨nativeFirst,nativeHead,collected⟩ := ready.2.1
  have same := Option.some.inj (head.symm.trans nativeHead)
  subst nativeFirst
  have related := NativeGoldPackedZeroPreflight.collect_spec first statement.val infos collected
  have counts := NativeGoldPackedZeroPreflight.checkInstances_spec statement.val infos proof.val ready.2.2
  intro certificate member
  obtain ⟨index,atIndex⟩ := List.mem_iff_get.mp member
  let original : Fin statement.val.length := ⟨index.val,by rw [counts.2.1]; exact index.isLt⟩
  obtain ⟨info,actual,infoAt,actualAt,_,_,length,_⟩ :=
    NativeGoldPackedZeroPreflight.initialized_at transcript bound statement proof infos accepted original
  have getter : proof.val[original.val]? = some certificate := by
    rw [List.getElem?_eq_getElem index.isLt]
    exact congrArg some (by simpa only [List.get_eq_getElem] using atIndex)
  have sameCertificate := Option.some.inj (actualAt.symm.trans getter)
  subst actual
  have infoInside : original.val < infos.length := by rw [←counts.1]; exact original.isLt
  have common := (List.forall₂_iff_get.mp related).2 original.val original.isLt infoInside
  exact length.trans (congrArg (fun size : Usize => size.val-1) common.1)

theorem packet_success (transcript bound : Transcript) (statement : Statement) (proof : Proof) (infos : List Info)
    (first : Shape) (accepted : NativeGoldPackedZeroPreflight.beginVerify transcript statement proof = .ok (bound,infos))
    (head : statement.val.head? = some first) (round : Usize) (inside : round.val < first.numVariables.val-1) :
    ∃ result, packet round proof = some result ∧ result.round = round ∧ result.messages.val.length = proof.val.length ∧
      List.Forall₂ (fun certificate message => certificate.rest.val[round.val]? = some message) proof.val result.messages.val := by
  obtain ⟨messages,computed⟩ := collect_complete round.val (first.numVariables.val-1) proof.val
    (uniform_rounds transcript bound statement proof infos first accepted head) inside
  have related := collect_related round.val proof.val messages computed
  have fits : messages.length < 2^64 := by rw [←related.length_eq]; exact proof.property
  refine ⟨⟨round,⟨messages,fits⟩⟩,?_,rfl,related.length_eq.symm,related⟩
  simp only [packet,computed,Option.bind_some,dite_eq_left fits]

end FormalProof4FHE.HasteBoots.NativeGoldPackedBatchRoundPacket
