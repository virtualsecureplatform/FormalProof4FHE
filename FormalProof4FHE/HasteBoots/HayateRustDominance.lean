module
public import FormalProof4FHE.HasteBoots.HayateRustPaths

@[expose] public section
/-!
# Check local call dominance on release control graphs
-/
namespace FormalProof4FHE.HasteBoots.HayateRustDominance

open HayateRustSource
open HayateRustPaths (marks letters)
open HayateRustFlow
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {i j l mask : Nat}
/-- A cut at a producing call separates the entry point from the consuming
    call. The checked mask may include any extra blocks on the entry side. -/
def valid (i j l mask : Nat) : Bool :=
  mask.testBit 1 && (library i).code.all fun e =>
    !mask.testBit e.src || (decide (l ∉ marks e.act) &&
      (decide (j ∈ marks e.act) || mask.testBit e.dst))

def Dominates (i j l : Nat) : Prop :=
  ∀ {D : Type} {es : List (Event D)}, Accepts (library i).code es →
    l ∈ es.map Event.letter → j ∈ es.map Event.letter

set_option maxHeartbeats 9000000 in
theorem verify (ok : valid i j l mask = true) : Dominates i j l := by
  simp only [valid, Bool.and_eq_true, List.all_eq_true] at ok
  intro D es accepts
  obtain ⟨st,path⟩ := accepts
  suffices aux : ∀ {pc s} {xs : List (Event D)}, Path (library i).code pc s xs →
      mask.testBit pc = true → l ∈ xs.map Event.letter → j ∈ xs.map Event.letter from
    aux path ok.1
  intro pc s xs h
  induction h with
  | halt => simp
  | @step e s t b v mem _ _ ih =>
    intro src used
    have edge := ok.2 _ mem
    simp only [src, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq] at edge
    rw [List.map_append, letters, List.mem_append] at used ⊢
    exact edge.2.imp_right (fun dest => ih dest (used.resolve_left edge.1))

set_option maxHeartbeats 45000000
theorem direct_at_13 : Dominates direct.id 25 13 :=
  verify (mask := 0xc00000000000fffffffffffffffffffffffffff00000000000000000000000000000000000000000000005db35fb7fabcc6bebfff7fbfeff7fdfdf66f) (by decide +kernel)

theorem key_at_9 : Dominates key.id 19 9 :=
  verify (mask := 0x1fffffffffffffffffffffffffc00000000000000000000000000000000000000000aed9af6fbf6d7fbfdbfffffffefefffd666beb) (by decide +kernel)

theorem key_at_11 : Dominates key.id 20 11 :=
  verify (mask := 0x1fffffffffffffffffffffffffffc0000000000000000000000000000024dafdb6dbf5aed9af6fbf6d7fbfdbfffffffefefffd666beb) (by decide +kernel)

theorem monomial_at_3 : Dominates monomial.id 7 3 :=
  verify (mask := 0x2a3fffffffe00000000229a48aed55afd7555debd6beb) (by decide +kernel)

theorem prefixMono_at_4 : Dominates prefixMono.id 9 4 :=
  verify (mask := 0x31ffffffffffe000000000094e7ebbf6bdaf57f5d7b57d7775bf57b55555775f) (by decide +kernel)

theorem relation_at_1 : Dominates relation.id 7 1 :=
  verify (mask := 0x7fffffc0000000000000000000000000497eabb) (by decide +kernel)

theorem fused_at_9 : Dominates fused.id 8 9 :=
  verify (mask := 0xc00000000021432cfffffffffffffffffffffffffffc00000000000000000000000000000000000000000004519444632ddccdffffffffffb79dbffffef5fce6fffdfeffbfdfdffffffee6f) (by decide +kernel)

theorem prefixed_at_10 : Dominates prefixed.id 9 10 :=
  verify (mask := 0x6000000000000228659ffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000004519444632ddccdffffffffff66bffeaf98eb7f6dffffffffffdffdfeffbfdfdffee6f) (by decide +kernel)

theorem keyBatch_at_10 : Dominates keyBatch.id 9 10 :=
  verify (mask := 0x5432cffffffffffffffffffffffffffffc0000000000000000000000228ca223196ee66fffffeeffffffffffeefbfff7bddfebbcedffff6bed7db5fd7ebebbbbbbd7b) (by decide +kernel)

theorem keyBatch_at_14 : Dominates keyBatch.id 13 14 :=
  verify (mask := 0x7ffffffffffffffffffffffffffffffffc000000000000000000002232dffbbbbf7ff77fffffeeffffffffffeefbfff7bddfebbcedffff6bed7db5fd7ebebbbbbbd7b) (by decide +kernel)

theorem v16_at_12 : Dominates v16.id 11 12 :=
  verify (mask := 0x1fffff86bf5debd6beab) (by decide +kernel)

theorem batch16_at_12 : Dominates batch16.id 11 12 :=
  verify (mask := 0x1fffff86bf5debd6beab) (by decide +kernel)

theorem general_at_12 : Dominates general.id 11 12 :=
  verify (mask := 0x1fffff86bf5debd6beab) (by decide +kernel)

theorem v17_at_2 : Dominates v17.id 1 2 :=
  verify (mask := 0xfc0002) (by decide +kernel)

theorem wired_at_2 : Dominates wired.id 1 2 :=
  verify (mask := 0x1f0000a) (by decide +kernel)

theorem servePrefix_at_2 : Dominates servePrefix.id 1 2 :=
  verify (mask := 0x100a) (by decide +kernel)

theorem serveWired_at_2 : Dominates serveWired.id 1 2 :=
  verify (mask := 0x100a) (by decide +kernel)
end
end FormalProof4FHE.HasteBoots.HayateRustDominance
