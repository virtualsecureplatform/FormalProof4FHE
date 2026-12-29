module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcWords

@[expose] public section
/-!
# The operands and success condition of the original assertion
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcConditions

open HayateRustUllbc HayateRustSource
open HayateRustUllbcProjection (Hook Layout statements)
open HayateRustUllbcAlignment (Aligned)
open HayateRustUllbcWords (kept steps guardSite)
open HayateRustMir (Block Statement)
open HayateRustWordEval (expected)
open HayateRustAssertSites (lookup)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {i j k d : Nat} {bb : BasicBlock} {b : Block} {st : Step}
    {e : Words.Expr} {t : Assertions.Test} {abi : Layout} {hook : Hook}
open HayateRustUllbcWords (formula write scalar expression_at checked)
open HayateRustWordSites (expression)

theorem assignment {st : Step} (h : write st = some (d,e)) :
    ∃ ty v, st = .assign (.slot d ty) v ∧ scalar ty v = some e := by
  unfold write at h
  split at h
  · obtain ⟨x,hx,eq⟩ := Option.map_eq_some_iff.mp h
    cases eq
    exact ⟨_,_,rfl,hx⟩
  · contradiction

theorem operands (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (found : expression i bb.number k = some e) :
    ∃ d ty v, (steps bb)[k]? = some (.assign (.slot d ty) v) ∧ scalar ty v = some e := by
  obtain ⟨d,row⟩ := expression_at top hit found
  obtain ⟨st,h,ok⟩ := Option.bind_eq_some_iff.mp row
  obtain ⟨ty,v,rfl,read⟩ := assignment ok
  exact ⟨d,ty,v,h,read⟩

/-- Successful normal execution reads the moved condition and checks
    exactly the expected Boolean encoded in the terminator. -/
def passes (r : HayateRustMir.Register) : End → Prop
  | .check (.move (.slot d _)) expect _ _ _ => r d = expect.toNat
  | .check .. => False
  | _ => True

theorem guard_iff (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (r : HayateRustMir.Register) :
    passes r bb.exit ↔
      ∀ test, lookup i bb.number = some test → r test.slot = expected test := by
  have h := (Bool.and_eq_true_iff.mp (checked top hit)).2
  unfold guardSite at h
  split at h
  · rename_i d ty expect why dest unw test ending site
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [ending,site]
    simp only [passes,Option.some.injEq,forall_eq',h.1.1,h.1.2.2.1]
  · contradiction
  · contradiction
  · rename_i endOp site other
    rw [site]
    cases eq : bb.exit <;> try simp [passes]
    exact (other _ _ _ _ _ eq).elim
def source (i j : Nat) := (sourceBody i).blocks.find? (fun x => x.number == j)

def control (i j : Nat) := (methods i).blocks.find? (fun x => x.number == j)

theorem first (i j : Nat) :
    (source i j).map (HayateRustUllbcProjection.compile releaseLayout (siteHooks i)) =
    (control i j).map HayateRustUllbcProjection.view := by
  have h := congrArg (List.find? (fun x : HayateRustUllbcProjection.Code => x.number == j))
    (projected i)
  rw [List.find?_map, List.find?_map] at h
  exact h

theorem find_control (hit : source i j = some bb) :
    ∃ b, control i j = some b ∧ Aligned i bb b := by
  have h := first i j
  rw [hit,Option.map_some] at h
  obtain ⟨b,mem,eq⟩ := Option.map_eq_some_iff.mp h.symm
  exact ⟨b,mem,eq.symm⟩

theorem find_source (hit : control i j = some b) :
    ∃ bb, source i j = some bb ∧ Aligned i bb b := by
  have h := first i j
  rw [hit,Option.map_some] at h
  exact Option.map_eq_some_iff.mp h

theorem absent (hit : source i j = none) : control i j = none := by
  have h := first i j
  rw [hit,Option.map_none] at h
  exact Option.map_eq_none_iff.mp h.symm

theorem source_number (hit : source i j = some bb) : bb.number = j := by
  have h := List.find?_some hit
  exact beq_iff_eq.mp h

theorem source_mem (hit : source i j = some bb) : bb ∈ (sourceBody i).blocks :=
  List.mem_of_find?_eq_some hit

theorem control_mem (hit : control i j = some b) : b ∈ (methods i).blocks :=
  List.mem_of_find?_eq_some hit
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcConditions
