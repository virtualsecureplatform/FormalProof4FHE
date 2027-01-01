module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceMessagesPosition

@[expose] public section
/-! Advance the parent across a linked child and recover the multiplicity-vector slot. -/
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
/-- The second session header has its own slot, including for a
one-gate prefix proof. Its tag differs from every shared counter tag. -/
structure KeyTag (key : String) : Prop where
  first : utf8 key ≠ utf8 firstTag
  round : utf8 key ≠ utf8 roundTag
  table : utf8 key ≠ utf8 multiplicities
  flat : utf8 key ≠ utf8 expanded
  receipt : utf8 key ≠ utf8 parentLabel

theorem secondary_distinct (v : Version) (k : ℕ) : KeyTag (secondary v k) := by
  unfold secondary
  split <;> constructor <;> decide +kernel

theorem name_quiet (v : Version) (k : ℕ) (data : Bytes) :
    marks (secondary v k) [.append (utf8 (name v k)) data] = [] := by
  have eq : mark (secondary v k) (.append (utf8 (name v k)) []) = none := by
    unfold secondary name
    split <;> first | decide +kernel | split <;> decide +kernel
  have ok : mark (secondary v k) (.append (utf8 (name v k)) data) = none := eq
  simp [marks,ok]

theorem announced_slots (ok : KeyTag key) (root : Stream) (data flat : Bytes) :
    (Buffer.top (announced root data flat)).offset = (Buffer.top root).offset ∧
    (fields multiplicities (announced root data flat)).length =
      (fields multiplicities root).length + 1 ∧
    (fields key (announced root data flat)).length = (fields key root).length := by
  have a : utf8 multiplicities ≠ utf8 firstTag := by decide +kernel
  have b : utf8 multiplicities ≠ utf8 roundTag := by decide +kernel
  have c : utf8 expanded ≠ utf8 firstTag := by decide +kernel
  have d : utf8 expanded ≠ utf8 roundTag := by decide +kernel
  have e : utf8 expanded ≠ utf8 multiplicities := by decide +kernel
  simp only [announced,Buffer.offset,Buffer.outer,fields_snoc]
  simp [a,b,c,d,e,ok.table.symm,ok.flat.symm]

theorem Position.link {gaps : ℕ} (pos : Position key state ts (linked data flat body sources ++ rest)
    d o slot h gaps) (ok : KeyTag key) (clean : ∀ t ∈ body, interior t) :
    AtLookup state ts body d slot data ∧
    Position key state ts rest (d+Draws.count body) o (slot+1) h gaps := by
  obtain ⟨pre,root,eq,buf,rfl,rfl,rfl,rfl,paid⟩ := pos
  refine ⟨⟨pre,flat,closing sources ++ rest,root,?_,rfl,buf,rfl⟩,?_⟩
  · simpa only [linked,List.append_assoc] using eq
  obtain ⟨idx,table,next⟩ := announced_slots ok root data flat
  refine ⟨pre ++ linked data flat body sources,announced root data flat,
    eq.trans (List.append_assoc ..).symm,?_,?_,idx,table,next,?_⟩
  · rw [Buffer.final_append,buf,linked_parent clean]
  · rw [count_append,linked_count]
  rw [spent_append]
  have le := linked_spent (data := data) (flat := flat) (sources := sources) clean
  omega
end Caller.Messages

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
