module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionFork
public import FormalProof4FHE.HasteBoots.WhirHonestNativeReplies

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionMeter
open InputIndexedOracle (Input World bytes)
open NativeTranscript (Observation)
open NativeRootMessage (Digest)
open NativeFields (goldilocksModulus)
open WhirHonestNativeReplies (bytesOf)
noncomputable section

/-- The registered comparison recorder sees starts, fixed-width word
reads and 64-byte digest reads. No standalone hash query occurs. -/
def Allowed : Observation → Prop
  | .start _ => True
  | .output _ _ bs => bs.length = 8 ∨ bs.length = 64
  | .hash .. => False

abbrev Log := List Observation
def Valid (l : Log) := ∀ e ∈ l, Allowed e
def start : Observation → ℕ
  | .start _ => 1
  | _ => 0
def input : Observation → ℕ
  | .start msg => msg.length
  | _ => 0

/-- Total rate blocks to absorb the online domain and message, including
the final padded block. Scalar and fork outputs fit in one rate block. -/
def rate : Observation → ℕ
  | .start msg => 1 + (42 + msg.length) / 136
  | _ => 0

def starts (l : Log) := (l.map start).sum
def absorbed (l : Log) := (l.map input).sum
def blocks (l : Log) := (l.map rate).sum
def answers (l : Log) := l.flatMap bytesOf

theorem union {l r : Log} (a : Valid l) (b : Valid r) : Valid (l ++ r) := by
  intro e mem
  exact (List.mem_append.mp mem).elim (a e) (b e)

theorem startBound (l : Log) : starts l ≤ l.length := by
  induction l with
  | nil => exact le_rfl
  | cons x xs ih =>
    have h : start x ≤ 1 := by cases x <;> simp [start]
    change start x + starts xs ≤ xs.length + 1
    omega

theorem blockBound (l : Log) :
    136 * blocks l ≤ 178 * starts l + absorbed l := by
  induction l with
  | nil => exact le_rfl
  | cons x xs ih =>
    have h : 136 * rate x ≤ 178 * start x + input x := by
      cases x <;> simp only [rate,start,input] <;> omega
    change 136 * (rate x + blocks xs) ≤ 178 * (start x + starts xs) + (input x + absorbed xs)
    omega

structure Traffic (l : Log) (draws trials fixed : ℕ) : Prop where
  valid : Valid l
  low : 4*draws ≤ trials
  high : trials ≤ 9*draws
  commands : l.length = trials + 3*draws
  opened : starts l = 2*draws
  received : (answers l).length = 8*trials + 64*draws
  hashed : absorbed l = fixed + 8*trials

theorem empty : Traffic [] 0 0 0 := ⟨by simp [Valid],le_rfl,le_rfl,rfl,rfl,rfl,rfl⟩

theorem append {l r : Log} {a b c d e f : ℕ}
    (x : Traffic l a b c) (y : Traffic r d e f) :
    Traffic (l ++ r) (a+d) (b+e) (c+f) := by
  refine ⟨union x.valid y.valid,?_,?_,?_,?_,?_,?_⟩
  · rw [Nat.mul_add]
    exact Nat.add_le_add x.low y.low
  · rw [Nat.mul_add]
    exact Nat.add_le_add x.high y.high
  · rw [List.length_append,x.commands,y.commands]
    omega
  · simp only [starts,List.map_append,List.sum_append]
    change starts l + starts r = _
    rw [x.opened,y.opened,Nat.mul_add]
  · simp only [answers,List.flatMap_append,List.length_append]
    change (answers l).length + (answers r).length = _
    rw [x.received,y.received]
    omega
  · simp only [absorbed,List.map_append,List.sum_append]
    change absorbed l + absorbed r = _
    rw [x.hashed,y.hashed]
    omega

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionMeter
