module
public import FormalProof4FHE.HasteBoots.HayateRouting
public import FormalProof4FHE.HasteBoots.HayateTable

@[expose] public section
/-!
# Native digit slots and comparison columns

The public checks below compare affine coefficients and enumerate
public table rows. The comparison jobs for a gate use exactly the
same physical digit slots as the polynomial product. The folded
lookup pad does not change the scalar index of any active gate.
-/
namespace FormalProof4FHE.HasteBoots.HayateMapping

open HayateLocations
open HayateRouting (Form literal wire registered baseCell native)
open HayateComparison (loTable hiTable guardTable firstTable middleTable lastTable)
open HayateBase (rows up)
open HayateBundles (Tuple)
open HayateRadix (F)
open HayateTransform (Coeff Digits Index MainDigits KeyDigits)
open HayateGate (Round slot)
open HayateRegistry (Registry)
open HayateStack (roundOuter switching)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000

variable {k g e : ℕ} (v : Version) (gate : Fin k)

def digits (u : Tuple (count v k)) (j : Round) : Coeff :=
  fun b h i => rows 18 u (digit v gate b h (chunk j)) (inner (slot j) i).val

def switchingDigits (u : Tuple (keyCount k)) (b : Bool) : Digits :=
  fun h i => rows 11 u (keyDigit gate h) (coordinate b i).val

def low (b : Bool) (h : Fin 4) : Fin 18 :=
  ⟨9*(finTwoEquiv.symm b).val+h.val,by omega⟩
def high (b : Bool) (h : Fin 4) : Fin 18 :=
  ⟨9*(finTwoEquiv.symm b).val+4+h.val,by omega⟩
def last (b : Bool) : Fin 18 :=
  ⟨9*(finTwoEquiv.symm b).val+8,by omega⟩

def guard (b : Bool) (a : Fin 3) : Form (count v k) :=
  literal 1020 - wire (digit v gate b 4 a) - wire (digit v gate b 5 a) -
    wire (digit v gate b 6 a) - wire (digit v gate b 7 a) + wire (flag v gate b a)

structure Main (s : Registry (count v k) 18 g 17 (20+e)) : Prop where
  lo : ∀ b (h : Fin 4) (a : Fin 3), registered s (low b h) gate.val a.val
    [wire (digit v gate b ⟨h.val,by omega⟩ a),wire (flag v gate b a)] loTable
  hi : ∀ b (h : Fin 4) (a : Fin 3), registered s (high b h) gate.val a.val
    [wire (digit v gate b ⟨4+h.val,by omega⟩ a)] hiTable
  top : ∀ b (a : Fin 3), registered s (last b) gate.val a.val [guard v gate b a] guardTable

structure SwitchAt (s : Registry (keyCount k) 11 g 12 (10+e)) : Prop where
  first : registered s 0 gate.val 0 [wire (keyDigit gate 0),wire (borrow v gate 0)] firstTable
  middle : ∀ j : Fin 11, registered s j.succ.castSucc gate.val 0
    [wire (keyDigit gate j.succ.castSucc),wire (borrow v gate j.castSucc),wire (borrow v gate j.succ)]
    (middleTable (j.val+1))
  last : registered s (Fin.last 12) gate.val 0
    [wire (keyDigit gate (Fin.last 12)),wire (borrow v gate (Fin.last 11))] lastTable

-- The two single-gate programs use different wire orders. The declared
-- borrow wires must agree throughout all thirteen comparisons.
def Switch (s : Registry (keyCount k) 11 g 12 (10+e)) :=
  ∃ order : Version, SwitchAt order gate s

variable {v gate}

theorem Main.read {s : Registry (count v k) 18 g 17 (20+e)}
    (reg : Main v gate s) (layout : s.layout = roundOuter e) (size : k ≤ 2^e)
    {u : Tuple (count v k)} (base : native 18 u) (j : Round) :
    MainDigits s.data u (digits v gate u j) := by
  intro b i
  let l := (inner (slot j) i).val
  let z := mainIndex gate false size (slot j) i
  have pos : Located s.layout 18 z.val gate.val (chunk j).val l := by
    rw [layout]
    have here : (block false (slot j)).val = (chunk j).val := by
      simp [block,side,slot,chunk]
    exact here ▸ main gate false size (slot j) i
  refine ⟨z,up (rows 18 u (flag v gate b (chunk j)) l),?_⟩
  constructor
  · intro h
    simpa only [low,List.map_cons,List.map_nil,HayateRouting.eval_wire,digits] using
      baseCell s pos (reg.lo b h (chunk j)) base
  · intro h
    simpa only [high,List.map_cons,List.map_nil,HayateRouting.eval_wire,digits] using
      baseCell s pos (reg.hi b h (chunk j)) base
  simpa only [last,guard,HayateRadix.guard,List.map_cons,List.map_nil,map_sub,map_add,
    HayateRouting.eval_literal,HayateRouting.eval_wire,digits] using
      baseCell s pos (reg.top b (chunk j)) base

theorem Switch.read {s : Registry (keyCount k) 11 g 12 (10+e)}
    (reg : Switch gate s) (layout : s.layout = switching e) (size : k ≤ 2^e)
    {u : Tuple (keyCount k)} (base : native 11 u) (b : Bool) :
    KeyDigits s.data u (switchingDigits gate u b) := by
  obtain ⟨v,reg⟩ := reg
  intro i
  let l := (coordinate b i).val
  let z := keyIndex gate b size i
  have pos : Located s.layout 11 z.val gate.val 0 l := by
    rw [layout]
    exact key gate b size i
  refine ⟨z,fun j => rows 11 u (borrow v gate j) l,?_⟩
  constructor
  · simpa only [List.map_cons,List.map_nil,HayateRouting.eval_wire,switchingDigits] using
      baseCell s pos reg.first base
  · intro h
    simpa only [List.map_cons,List.map_nil,HayateRouting.eval_wire,switchingDigits] using
      baseCell s pos (reg.middle h) base
  simpa only [List.map_cons,List.map_nil,HayateRouting.eval_wire,switchingDigits] using
    baseCell s pos reg.last base

end
end FormalProof4FHE.HasteBoots.HayateMapping
