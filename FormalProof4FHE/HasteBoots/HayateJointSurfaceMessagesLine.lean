module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceMessagesPartition

@[expose] public section
/-! Effects of ordinary parent operations on the saved buffer and its query charge. -/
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
/-- Effect of a parent-only method. The two reserved messages are
the lookup count vector and the header of the second opening. -/
structure Line (key : String) (ts : List Token) (d m r : ℕ) : Prop where
  draws : Draws.count ts = d
  charge : spent ts ≤ 2*d
  parent : ∀ root, ∃ page, (Buffer.top root).final ts = .top page ∧
    (fields firstTag page).length = (fields firstTag root).length + m ∧
    (fields roundTag page).length = (fields roundTag root).length + r ∧
    (fields multiplicities page).length = (fields multiplicities root).length ∧
    (fields key page).length = (fields key root).length

theorem Line.nil (key : String) : Line key [] 0 0 0 :=
  ⟨rfl,by decide,fun root => ⟨root,rfl,rfl,rfl,rfl,rfl⟩⟩

theorem Line.join (one : Line key ts d m r) (two : Line key us e n s) :
    Line key (ts ++ us) (d+e) (m+n) (r+s) := by
  refine ⟨by rw [count_append,one.draws,two.draws],?_,?_⟩
  · rw [spent_append]
    have left := one.charge
    have right := two.charge
    omega
  intro root
  obtain ⟨y,eq,f,g,l,k⟩ := one.parent root
  obtain ⟨z,eq',f',g',l',k'⟩ := two.parent y
  exact ⟨z,by rw [Buffer.final_append,eq,eq'],by rw [f',f,Nat.add_assoc],
    by rw [g',g,Nat.add_assoc],l'.trans l,k'.trans k⟩

theorem Line.tell (label data : Bytes) (count : label ≠ utf8 multiplicities)
    (fresh : label ≠ utf8 key) :
    Line key [.append label data] 0 (if label = utf8 firstTag then 1 else 0)
      (if label = utf8 roundTag then 1 else 0) := by
  refine ⟨rfl,le_refl _,fun root => ⟨root ++ [⟨1,label,data⟩],rfl,?_⟩⟩
  simp only [fields_snoc,List.length_append,ite_eq_right count,ite_eq_right fresh,List.length_nil,
    Nat.add_zero]
  split_ifs <;> simp

theorem Line.field (live : a ≠ HayateFlow.identity) (k : ℕ) (zs : List ℕ) :
    Line key [.field a k zs] 1 0 0 := by
  exact ⟨by simp [Draws.count,Draws.cost,live],le_refl _,
    fun root => ⟨root,rfl,rfl,rfl,rfl,rfl⟩⟩

theorem Line.bytes (a b : Bytes) (k : ℕ) :
    Line key [.bytes a k b] 1 0 0 :=
  ⟨rfl,by change 1 ≤ 2;decide,fun root => ⟨root,rfl,rfl,rfl,rfl,rfl⟩⟩
end Caller.Messages

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
