module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceMessagesOffsets

@[expose] public section
/-! Track the two first header slots over the deferred parent announcement. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 26000
set_option exponentiation.threshold 1024

open Wire (Bytes)
open NativeTranscript (utf8)
open HayateRustTokens (Token)
open HayatePayload (Stream fields)
open HayatePackedMessages (Offset)
open HayateRustPrime (firstTag roundTag)
open HayateRustGkr (multiplicities)
namespace Caller.Messages
open Accounting (spent spent_append queries)
variable {key : String} {ts us vs pre post body : List Token} {t : Token}
    {d m r e n s slot h : ℕ} {root page : Stream} {a b data : Bytes}
    {state : Buffer} {o : Offset}
open HayateRustGkr (sourceName expanded)
variable {flat sources : Bytes} {inner : Stream}
open HayateReadProducts renaming start → zeroOffset
variable {rest tail : List Token} {x y : ℕ} {idx : Offset}
open HayateLocations (Version)
open HayateParentBytes (name secondary)
open NativeBatch (parentLabel)
variable {v : Version} {k : ℕ} {op : Opening n}
/-- The first header starts in an empty parent and consumes no draw. -/
theorem Position.rotation (eq : ts = .append (utf8 (name v k)) data :: rest) :
    Before (.top []) ts (name v k) 0 data 0 ∧
    Position (secondary v k) (.top []) ts rest 0 zeroOffset 0 0 := by
  subst ts
  refine ⟨Before.emit (us := []) (tail := rest) rfl rfl rfl (le_refl 0),?_⟩
  exact (Position.beginning (secondary v k)
    ([.append (utf8 (name v k)) data] ++ rest)).skip (name_quiet v k data)

theorem Position.transfer {gaps : ℕ} (pos : Position key (.top []) ts [] d o slot h gaps)
    (ok : KeyTag key) (us : List Token) (op : Opening n) :
    Position key (beginKey op ts) us us 0 o slot h := by
  obtain ⟨root,buf,idx,count,fresh⟩ := pos.done.2.2
  let next := Messages.transfer root op.request.stages
  refine ⟨[],next,rfl,?_,rfl,?_,?_,?_,Nat.zero_le _⟩
  · change beginKey op ts = _
    rw [beginKey,buf]
    rfl
  · rw [←idx]
    have a : utf8 parentLabel ≠ utf8 firstTag := by decide +kernel
    have b : utf8 parentLabel ≠ utf8 roundTag := by decide +kernel
    simp [next,Messages.transfer,HayatePayload.message,Buffer.offset,Buffer.outer,fields_snoc,a,b]
  · have a : utf8 parentLabel ≠ utf8 multiplicities := by decide +kernel
    simp [next,Messages.transfer,HayatePayload.message,fields_snoc,a,count]
  simp [next,Messages.transfer,HayatePayload.message,fields_snoc,ok.receipt.symm,fresh]

theorem Position.switch (pos : Position key state ts ts 0 o slot 0)
    (ok : KeyTag key) (eq : ts = .append (utf8 key) data :: rest) :
    Before state ts key 0 data 0 ∧ Position key state ts rest 0 o slot 1 := by
  obtain ⟨pre,root,cut,buf,time,idx,number,fresh,paid⟩ := pos
  have empty : pre = [] := by
    have len := congrArg List.length cut
    rw [List.length_append] at len
    exact List.length_eq_zero_iff.mp (by omega)
  subst pre
  change state = .top root at buf
  subst state
  refine ⟨Before.emit (us := []) (tail := rest) eq rfl fresh (le_refl 0),?_⟩
  refine ⟨[.append (utf8 key) data],root ++ [⟨1,utf8 key,data⟩],eq,rfl,rfl,?_,?_,?_,Nat.zero_le _⟩
  · rw [←idx]
    simp [Buffer.offset,Buffer.outer,fields_snoc,ok.first,ok.round]
  · simp [fields_snoc,ok.table,number]
  simp [fields_snoc,fresh]
end Caller.Messages

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
