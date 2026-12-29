module
public import FormalProof4FHE.HasteBoots.HayateRustLoopOrder

@[expose] public section
/-!
# Restrict a release trace by propagating the Ok return test
-/
namespace FormalProof4FHE.HasteBoots.HayateRustNormalPaths

open HayateRustFlow HayateRustSource
open HayateRustLoopOrder (slot runs)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α : Type} {g : Graph} {xs : List (Event α)} {pc : Nat} {s : Store} {n : Need}
/-- A program counter may be unreachable on a successful return, may
    require the current return slot to be Ok, or may be unrestricted. -/
structure Cut where
  dead : List Nat
  returned : List Nat

def Cut.need (c : Cut) (i : Nat) : Need :=
  if i ∈ c.dead then .never else if i ∈ c.returned then .bit 0 true else .any

def Cut.step (c : Cut) (e : Edge) (b : Bool) : Bool :=
  (back b (c.need e.dst) e.act).weaker (c.need e.src)

def Cut.checked (c : Cut) (g : Graph) :=
  c.need 0 == .any && c.need 1 == .any &&
    g.all fun e => c.step e true && c.step e false

def Cut.keep (c : Cut) (g : Graph) :=
  g.filter fun e => c.need e.src != .never && c.need e.dst != .never

variable {c : Cut}

theorem possible (h : n.holds s) : (n != Need.never) = true := by
  cases n <;> first | contradiction | rfl

theorem restrict_path (ok : c.checked g = true) (path : Path g pc s xs) :
    (c.need pc).holds s ∧ Path (c.keep g) pc s xs := by
  simp only [Cut.checked,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at ok
  induction path with
  | halt =>
    rw [ok.1.1]
    exact ⟨trivial,.halt _⟩
  | @step e s t b x mem enable _ ih =>
    have weaken : c.step e b = true := by
      cases b
      · exact (ok.2 _ mem).2
      exact (ok.2 _ mem).1
    have src := Need.implies weaken (backward enable ih.1)
    have keep : e ∈ c.keep g := List.mem_filter.mpr
      ⟨mem,Bool.and_eq_true_iff.mpr ⟨possible src,possible ih.1⟩⟩
    exact ⟨src,.step b x keep enable ih.2⟩

theorem restrict (ok : c.checked g = true) (run : Accepts g xs) :
    Accepts (c.keep g) xs := by
  obtain ⟨s,path⟩ := run
  exact ⟨s,(restrict_path ok path).2⟩
def zeroBind : Cut := ⟨[7,8,12,16,25],[11,14,19,28,30,33,34,35,36]⟩
def packedBind : Cut := ⟨[4,7],[12,13,14,15]⟩

theorem zero_start (run : Accepts (library helper38.id).code xs) :
    xs.map Event.letter = [1,2] := by
  apply List.mem_singleton.mp
  exact HayateRustPaths.accepts (restrict (c := zeroBind) (by decide +kernel) run)
    (by decide +kernel)

theorem packed_start (run : Accepts (library helper55.id).code xs) :
    xs.map Event.letter = [1,2,3] := by
  apply List.mem_singleton.mp
  exact HayateRustPaths.accepts (restrict (c := packedBind) (by decide +kernel) run)
    (by decide +kernel)

theorem reduction (run : Accepts (library helper40.id).code xs) :
    xs.map Event.letter = [1,2,3] :=
  List.mem_singleton.mp (HayateRustPaths.accepts run (by decide +kernel))

def layer : Cut := ⟨[4,6,10,16,34,35,56],[9,38,41,44,46,58,67,71,75,76]⟩

theorem product_layer (run : Accepts (library productLayer.id).code xs) :
    xs.map Event.letter = [1,2,3,4,5] := by
  obtain ⟨_,path⟩ := restrict (c := layer) (by decide +kernel) run
  apply List.mem_singleton.mp
  exact HayateRustPaths.member path (fuel := 70) (by decide +kernel)
def visits : Cut := ⟨[22,23,45,57],
  [26,28,30,33,36,48,51,54,58,61,63,65,66,76,81,82,83]⟩

def visitPhase (pc : Nat) :=
  if pc ∈ [0,82,83] then 0
  else if pc ∈ [19,20,74,21,75,24] then 2
  else if pc = 27 then 3
  else if pc ∈ [29,32,35] then 4
  else if pc ∈ [37,38,77,78,40] then 5
  else 1

theorem packed_rounds (run : Accepts (library packedVisits.id).code xs) :
    HayateRustLoopOrder.Groups (xs.map Event.letter) := by
  have checked : HayateRustLoopOrder.check (visits.keep (library packedVisits.id).code)
      slot visitPhase = true := by decide +kernel
  obtain ⟨_,path⟩ := restrict (c := visits) (by decide +kernel) run
  rcases HayateRustLoopOrder.follow (HayateRustLoopOrder.valid checked path) with
    ⟨h,_⟩|⟨_,ok⟩|⟨_,_,⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩⟩
  · contradiction
  · exact ok
  all_goals contradiction

def folded : Cut := ⟨[17,18,41],[21,24,28,33,44,46,48,60,61,64,66,69]⟩

def foldPhase (pc : Nat) :=
  if pc ∈ [0,61,66] then 0 else if pc ∈ [14,15,62,16,63,19,23,27,32,65,36] then 2 else 1

def alternate : HayateRustLoopOrder.Step := fun q l =>
  if q = 1 ∧ l = 1 then some 2 else
  if q = 2 ∧ l = 2 then some 1 else
  if q = 1 ∧ l = 3 then some 0 else none

theorem shared (run : Accepts (library checks.id).code xs) :
    runs alternate 1 (xs.map Event.letter) = some 0 := by
  have checked : HayateRustLoopOrder.check (folded.keep (library checks.id).code)
      alternate foldPhase = true := by decide +kernel
  obtain ⟨_,path⟩ := restrict (c := folded) (by decide +kernel) run
  exact HayateRustLoopOrder.valid checked path
end
end FormalProof4FHE.HasteBoots.HayateRustNormalPaths
