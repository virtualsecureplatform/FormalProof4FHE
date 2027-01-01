module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceMessagesMiddle

@[expose] public section
/-! Permit profile and hash suite bindings before the first header at draw zero. -/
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
variable {title : String} {block : List Token}

/-- A role header is the first entry with its label. Earlier ordinary
bindings consume no draws and leave all reserved slots untouched. -/
def HeaderBlock (title key : String) (data : Bytes) (block : List Token) :=
  ∃ pre, block = pre ++ [.append (utf8 title) data] ∧
    marks title pre = [] ∧ marks key pre = []

def StartsWithHeader (title key : String) (data : Bytes) (ts rest : List Token) :=
  ∃ block, HeaderBlock title key data block ∧ ts = block ++ rest

theorem HeaderBlock.single (title key : String) (data : Bytes) :
    HeaderBlock title key data [.append (utf8 title) data] :=
  ⟨[],rfl,rfl,rfl⟩

theorem StartsWithHeader.rotation
    (eq : StartsWithHeader (name v k) (secondary v k) data ts rest) :
    Before (.top []) ts (name v k) 0 data 0 ∧
    Position (secondary v k) (.top []) ts rest 0 zeroOffset 0 0 := by
  obtain ⟨block,⟨pre,rfl,early,quiet⟩,rfl⟩ := eq
  rw [List.append_assoc]
  have line := (draws_only 0).line early
  obtain ⟨r,buf,_,_,_,fresh⟩ := line.parent []
  refine ⟨Before.emit (us := pre) (tail := rest) rfl buf fresh line.draws.le,?_⟩
  have start := Position.beginning (secondary v k)
    (pre ++ ([.append (utf8 (name v k)) data] ++ rest))
  exact (start.skip quiet).skip (name_quiet v k data)

theorem StartsWithHeader.switch (pos : Position key state ts ts 0 o slot 0)
    (ok : KeyTag key) (eq : StartsWithHeader key key data ts rest) :
    Before state ts key 0 data 0 ∧ Position key state ts rest 0 o slot 1 := by
  obtain ⟨block,⟨pre,rfl,_,quiet⟩,rfl⟩ := eq
  rw [List.append_assoc] at pos ⊢
  obtain ⟨front,root,cut,buf,time,idx,number,fresh,paid⟩ := pos.skip quiet
  refine ⟨Before.emit (tail := rest) cut buf fresh time.le,?_⟩
  refine ⟨front ++ [.append (utf8 key) data],root ++ [⟨1,utf8 key,data⟩],?_,?_,?_,?_,?_,?_,?_⟩
  · rw [List.append_assoc,←cut]
  · rw [Buffer.final_append,buf];rfl
  · rw [count_append,time];rfl
  · rw [←idx]
    simp [Buffer.offset,Buffer.outer,fields_snoc,ok.first,ok.round]
  · simp [fields_snoc,ok.table,number]
  · simp [fields_snoc,fresh]
  rw [spent_append]
  exact paid

end Caller.Messages

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
