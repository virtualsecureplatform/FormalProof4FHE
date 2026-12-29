module
public import FormalProof4FHE.HasteBoots.HayateRustOuter
public import FormalProof4FHE.HasteBoots.HayateRustOpeningBytes

@[expose] public section
/-!
# Exact availability of the WHIR instance

Use the child history at the current call. The first WHIR draw
follows the two initial sparse draws and one draw per variable.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustInstanceRead

open InputIndexedOracle (Input)
open NativeRootMessage (Digest)
open NativeTranscript (Transcript)
open HayatePayload (child atSlot fields)
open HayateHistory (Page)
open HayateRustOuter (reading which instanceAt)
open HayateRustMessages (Exposed printed printed_append)
open HayateRustFrames (values)
open HayateReadRows (Plan)
open HayateRustVisibility (Script Tag notes initial count Seen write sparse_count)
open HayateRustBatch (Pair)
open HayateGoldSix (K)
open HayateStatementReader (context)
open scoped Classical
noncomputable section

variable {r d i : ℕ} {z : Page} {b : Bool} {p : Plan r} {s : Transcript}
    {polys : Fin d → Pair} {ms : Script} {t : Tag} {a : Input}
def Earlier (z : Page) (i : ℕ) (ps : Fin d → Pair) :=
  i < (initial ps).length → ∀ t : Tag, Tag.sparse ≠ t → atSlot (child z) t.label 0 = none

theorem not_yet (h : Exposed s (notes (initial polys ++ ms)) z i)
    (empty : ∀ t : Tag, values t.label s = []) : Earlier z i polys := by
  intro lt t other
  have ok := h _ t.clean
  rw [empty,List.nil_append] at ok
  have sz : i+1 ≤ (notes (initial polys)).length := by simp only [notes,List.length_map];omega
  have clear := sparse_count polys t other
  rw [List.nil_append,count,← List.take_append_drop (i+1) (notes (initial polys)),
    printed_append,List.length_append] at clear
  have no := List.length_eq_zero_iff.mp (Nat.eq_zero_of_add_eq_zero_right clear)
  have eq : notes (initial polys ++ ms) = notes (initial polys) ++ notes ms := List.map_append
  rw [atSlot,ok,eq,List.take_append_of_le_length sz,no]
  rfl

def ContextAt (z : Page) (b : Bool) (ct : Digest) :=
  instanceAt z b = none ∨ ∃ rest,
    instanceAt z b = some (NativeByteCodec.digest.encode ct ++ rest)

theorem ContextAt.read (ok : ContextAt z b p.layout.ctx) :
    context (child z) (which b) = some (reading p b z).layout.ctx := by
  rw [HayateStatementReader.context_iff]
  rcases ok with hit | ⟨rest,hit⟩
  · exact .inl ⟨hit,by rw [reading,ite_eq_left hit];rfl⟩
  have present : instanceAt z b ≠ none := by rw [hit];simp
  rw [reading,ite_eq_right present]
  exact .inr ⟨rest,hit⟩

theorem first (early : Earlier z i polys)
    (sent : Seen (child z) [] i (initial polys ++ write t a :: ms))
    (other : Tag.sparse ≠ t) (eq : t.label = which b)
    {ct : Digest} {rest : Input} (header : a = NativeByteCodec.digest.encode ct ++ rest) :
    ContextAt z b ct := by
  unfold ContextAt instanceAt
  rw [← eq]
  by_cases lt : i < (initial polys).length
  · exact .inl (early lt t other)
  have msg := (sent.right (Nat.le_of_not_lt lt)).head
  rw [sparse_count polys t other,header] at msg
  exact .inr ⟨rest,msg⟩
theorem main {a : Fin r → K} {replies : HayateOpeningScript.Replies r}
    {y : K} {tail : HayateSuffix.Main}
    (early : Earlier z i polys)
    (sent : Seen (child z) [] i (initial polys ++ ms))
    (body : HayateRustVisibility.LiftBody ms p a replies y tail) :
    ContextAt z true p.layout.ctx := by
  obtain ⟨head,last,rfl,⟨tags,x,u,v,hx,hu,hv,rfl,_⟩,_⟩ := body
  apply first (t := .lift) early sent (by decide) rfl
  simp only [Plan.instanceCodec,HayatePayload.prefixed,HayateFixedBytes.prefixed,List.append_assoc]
  rfl

theorem key {a : Fin r → K} {size : p.count = r} {y : K} {tail : HayateSuffix.Key}
    (early : Earlier z i polys)
    (sent : Seen (child z) [] i (initial polys ++ ms))
    (body : HayateRustVisibility.KeyBody ms p size a y tail) :
    ContextAt z false p.layout.ctx := by
  obtain ⟨head,last,rfl,⟨tags,x,rfl,_⟩,_⟩ := body
  apply first (t := .plain) early sent (by decide) rfl
  simp only [Plan.instanceCodec,HayatePayload.prefixed,HayateFixedBytes.prefixed,List.append_assoc]
  rfl
end
end FormalProof4FHE.HasteBoots.HayateRustInstanceRead
