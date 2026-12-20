module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionSaltPrefix

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionSaltShuffle
open InputIndexedOracle MeasureTheory
open WhirDynamicScript (Salt Slot Reply coins)
open WhirDynamicFiber (iid)
open WhirDynamicSecurity (experiment)
open WhirConcreteV13ClassicalDomain (Raw session)
open WhirMultiObserve (Seen)
open WhirNativeFractionActivationGame (Schedule)
open scoped Classical
noncomputable section

variable {n : ℕ} (fit : n ≤ 2^64) (x : Raw n)
    (free : Fin n → Prop) (g : Schedule n)

open WhirNativeFractionSaltOrder (order complete permutation available)
open WhirNativeFractionSaltPrefix (matched)
variable (w : World) (a : Fin n → Salt)

def route := complete (order fit x (fun _ => True) g)

theorem all : (route fit x g).Perm (List.finRange n) :=
  permutation _ (available fit x (fun _ => True) g).1

def sequence := (route fit x g).map x.1

theorem length : (sequence fit x g).length = n := by
  rw [sequence,List.length_map,(all fit x g).length_eq,List.length_finRange]

def stream (i : Fin n) := (sequence fit (a,w) g).get (i.cast (length fit (a,w) g).symm)

theorem streamEq : List.ofFn (stream fit g w a) = sequence fit (a,w) g :=
  (List.ofFn_congr (length fit (a,w) g) _).symm.trans (List.ofFn_get _)

theorem injective : Function.Injective (stream fit g w) := by
  intro p q eq
  have serial : sequence fit (p,w) g = sequence fit (q,w) g := by
    rw [← streamEq,← streamEq,eq]
  have align := serial
  simp only [sequence,route,complete,List.map_append] at align
  have same := matched fit (fun _ => True) g p q w (fun _ bad => (bad trivial).elim) _ _ align
  have via : route fit (p,w) g = route fit (q,w) g := congrArg complete same
  unfold sequence at serial
  rw [via] at serial
  funext i
  exact List.map_inj_left.mp serial i ((all fit (q,w) g).mem_iff.mpr (List.mem_finRange i))

def reorder : Equiv.Perm (Fin n → Salt) :=
  Equiv.ofBijective _ ⟨injective fit g w,Finite.surjective_of_injective (injective fit g w)⟩

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionSaltShuffle
