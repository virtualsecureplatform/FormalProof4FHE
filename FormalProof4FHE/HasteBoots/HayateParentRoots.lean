module
public import FormalProof4FHE.HasteBoots.HayateParentBytes

@[expose] public section
/-!
# Commitment order in the two public headers

The public keys occupy internal positions on the direct path and
a suffix on the batch path. The fixed sizes in the byte codecs and
the gate indices determine the complete table order.
-/
namespace FormalProof4FHE.HasteBoots.HayateParentRoots

open NativeRootMessage (Digest)
open HayateParentBytes (Primary Secondary direct carryCount initialCount)
open HayateSetupBytes (Roots)
open HayateLocations (Version keyCount)
open HayateGeometry (stride tables)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000

variable {v : Version} {k n : ℕ}

/-- Concatenate consecutive gate blocks in gate order. -/
def flatten (f : Fin k → List Digest) := (List.ofFn f).flatten

theorem length (f : Fin k → List Digest) (n : ℕ) (h : ∀ i, (f i).length = n) :
    (flatten f).length = n*k := by
  induction k with
  | zero => simp [flatten]
  | succ k ih =>
    have e := ih (fun i => f i.succ) (fun i => h _)
    rw [flatten,List.ofFn_succ,List.flatten_cons,List.length_append,h]
    simp only [flatten] at e
    rw [e,Nat.mul_succ,add_comm]

def block (x : Primary v k) (i : Fin k) :=
  List.ofFn (x.2.2.2.1 i) ++
    (if h : i.val < initialCount v k then [x.2.2.2.2.1 ⟨i.val,h⟩] else []) ++
    (if h : i.val < carryCount v k then List.ofFn (x.2.2.2.2.2.1 ⟨i.val,h⟩) else [])

def switchBlock (y : Secondary v k) (i : Fin k) :=
  List.ofFn (y.2.2.2.2.2.1 i) ++
    (if h : i.val < carryCount v k then List.ofFn (y.2.2.2.2.2.2 ⟨i.val,h⟩) else [])

def rotation (x : Primary v k) (delayed : Roots 2) :=
  flatten (block x) ++ List.ofFn x.1.1 ++ (if direct v k then List.ofFn delayed else [])

def switching (y : Secondary v k) (delayed : Roots 12) :=
  flatten (switchBlock y) ++ List.ofFn y.1.2 ++ (if direct v k then List.ofFn delayed else [])

theorem block_length (x : Primary v k) (i : Fin k) :
    (block x i).length = if direct v k then 18 else stride v := by
  cases v
  · by_cases d : direct .fused k <;>
      simp [block,initialCount,carryCount,d,i.isLt,stride]
  simp [block,initialCount,carryCount,direct,i.isLt,stride]

theorem switch_length (y : Secondary v k) (i : Fin k) :
    (switchBlock y i).length = if direct v k then 14 else 26 := by
  by_cases d : direct v k <;> simp [switchBlock,carryCount,d,i.isLt]

theorem size (x : Primary v k) (d : Roots 2) : (rotation x d).length = tables v k := by
  rw [rotation,List.length_append,List.length_append,length _ _ (block_length x),List.length_ofFn]
  by_cases solo : direct v k
  · obtain ⟨rfl,rfl⟩ := solo
    simp [direct,tables,stride]
  simp [solo,tables]

theorem key_size (y : Secondary v k) (d : Roots 12) : (switching y d).length = keyCount k := by
  rw [switching,List.length_append,List.length_append,length _ _ (switch_length y),List.length_ofFn]
  by_cases solo : direct v k
  · obtain ⟨rfl,rfl⟩ := solo
    simp [direct,keyCount]
  simp [solo,keyCount]

def array (xs : List Digest) (h : xs.length = n) : Roots n :=
  fun i => xs.get (i.cast h.symm)

theorem values (xs : List Digest) (h : xs.length = n) : List.ofFn (array xs h) = xs := by
  subst n
  exact List.ofFn_get xs

def mainRoots (x : Primary v k) (d : Roots 2) := array _ (size x d)
def keyRoots (y : Secondary v k) (d : Roots 12) := array _ (key_size y d)

theorem main_order (x : Primary v k) (d : Roots 2) (c : Roots (tables v k)) :
    mainRoots x d = c ↔ rotation x d = List.ofFn c := by
  rw [← (show List.ofFn (mainRoots x d) = _ from values _ (size x d))]
  exact ⟨congrArg List.ofFn,fun h => List.ofFn_injective h⟩

theorem key_order (y : Secondary v k) (d : Roots 12) (c : Roots (keyCount k)) :
    keyRoots y d = c ↔ switching y d = List.ofFn c := by
  rw [← (show List.ofFn (keyRoots y d) = _ from values _ (key_size y d))]
  exact ⟨congrArg List.ofFn,fun h => List.ofFn_injective h⟩

theorem prior {pre xs ys : List Digest} (a : (pre ++ xs).length = n)
    (b : (pre ++ ys).length = n) (i : Fin n) (lt : i.val < pre.length) :
    array _ a i = array _ b i := by
  simp [array,List.get_eq_getElem,List.getElem_append_left,lt]

theorem early_main (x : Primary .fused 1) (d d' : Roots 2) (i : Fin 36) (lt : i.val < 34) :
    mainRoots x d i = mainRoots x d' i := by
  refine prior (size x d) (size x d') i ?_
  rw [List.length_append,List.length_ofFn,length _ _ (block_length x)]
  exact lt

theorem early_key (y : Secondary .fused 1) (d d' : Roots 12) (i : Fin 39) (lt : i.val < 27) :
    keyRoots y d i = keyRoots y d' i := by
  refine prior (key_size y d) (key_size y d') i ?_
  rw [List.length_append,List.length_ofFn,length _ _ (switch_length y)]
  exact lt

end
end FormalProof4FHE.HasteBoots.HayateParentRoots
