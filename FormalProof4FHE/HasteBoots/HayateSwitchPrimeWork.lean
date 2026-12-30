module
public import FormalProof4FHE.HasteBoots.HayateSwitchPrimeAddress

@[expose] public section
/-! Connect the three operations on the current lanes to the
pair equations for the target row. The output addresses remain live
until both operations have finished reading the old row. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

namespace Prime
open NativeFields (goldilocksModulus)
open NativeFieldRepresentation (GoldWord)
open NativeGoldSolinas (Word)
open Source.Code (Entry Path Total)

namespace Loop
variable (l : Loop) (q : Pass) (j i : ℕ)

def opcode (s v : ℕ) (x y : V) :=
  match l with
  | .scalar | .single .. => operations s [unit,x,y]
  | .packed | .four .. => operations v [unit,token,x,y]

def a := l.read q.x (l.low q j i)
def b := l.read q.x (l.high q j i)
def t := l.weighted q.x (l.high q j i) (q.factor j)
def u := l.read q.y (l.low q j i)
def v := l.read q.y (l.high q j i)

theorem product :
    l.opcode 711 857 (l.b q j i) (l.scalarOrSplat (q.factor j)) = some (l.t q j i) := by
  cases l <;> first
    | exact single_times unit (q.x _) (q.factor j)
    | exact packed_times unit token (chunk q.x _) (fun _ => q.factor j)

theorem pair_eq (h : l.Valid q) (hj : j < q.m) (hi : i < l.count q) :
    l.opcode 712 858 (l.a q j i) (l.t q j i) = some (l.u q j i) ∧
    l.opcode 713 859 (l.a q j i) (l.t q j i) = some (l.v q j i) := by
  have step := (l.bounds q j i h hj hi).inside
  have eq (k : ℕ) (hk : k < l.width) :
      let z := NativeGoldSolinas.mul (q.x (l.high q j i+k)) (q.factor j)
      q.y (l.low q j i+k) = NativeGoldSolinas.add (q.x (l.low q j i+k)) z ∧
      q.y (l.high q j i+k) = NativeGoldSolinas.sub (q.x (l.low q j i+k)) z := by
    unfold low high
    simp only [Nat.add_assoc]
    have e := h.pairs j hj (l.ix i+k) (by omega)
    simpa only [Pass.pairAt,Nat.add_assoc] using e
  let x := q.x (l.low q j i)
  let w := NativeGoldSolinas.mul (q.x (l.high q j i)) (q.factor j)
  let X := chunk q.x (l.low q j i)
  let W := mul (chunk q.x (l.high q j i)) (fun _ => q.factor j)
  cases l
  all_goals first
    | have e := eq 0 Nat.zero_lt_one
      exact ⟨(single_plus unit x w).trans (congrArg (some ∘ Scalar.item) e.1.symm),
        (single_minus unit x w).trans (congrArg (some ∘ Scalar.item) e.2.symm)⟩
    | exact ⟨(packed_plus unit token X W).trans
        (congrArg (some ∘ Prime.packed) (funext fun k => (eq k.val k.isLt).1.symm)),
        (packed_minus unit token X W).trans
          (congrArg (some ∘ Prime.packed) (funext fun k => (eq k.val k.isLt).2.symm))⟩

def pointers := [(l.loc 59 65 74 79,pointer l.slot l.width (l.low q j i)),
  (l.loc 60 66 75 80,pointer l.slot l.width (l.high q j i))]

def multiplied := l.stage q j i (l.loc 42 49 108 61)
  (l.pointers q j i ++ [(l.loc 61 67 80 85,l.t q j i)] ++
    (if l.width = 1 then [] else [(l.loc 0 0 76 81,l.a q j i)]))

def added := l.stage q j i (l.loc 44 51 112 63)
  (l.pointers q j i ++ [(l.loc 61 67 80 85,l.t q j i),(l.loc 68 74 88 93,l.u q j i)] ++
    (if l.width = 1 then [] else [(l.loc 0 0 76 81,l.a q j i)]))

def combined := l.stage q j i (l.loc 46 53 116 65)
  (l.pointers q j i ++ [(l.loc 68 74 88 93,l.u q j i),(l.loc 72 78 93 98,l.v q j i)])

end Loop

end Prime
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
