module
public import FormalProof4FHE.HasteBoots.HayateRecognize
public import FormalProof4FHE.HasteBoots.HayateLookupDigits

@[expose] public section
/-!
# From parsed multiplicities to the public registration checks

The job equality is pointwise on all candidate polynomials. For
each physical row it suffices to use the first coefficient, since
the routing is independent of the coefficient within that row.
-/
namespace FormalProof4FHE.HasteBoots.HayateRecognizeLookup

open HayateLocations (Located count keyCount Version mainIndex keyIndex)
open HayateLookupRequests (digit flag)
open HayateLookupCells (supplied low high guard limb borrow initial interior final)
open HayateLookupSources (rotation switched rotationPlan switchingPlan rotated read_key
  limb_addr borrow_addr digit_addr flag_addr)
open HayateMultiplicity (Provided)
open HayateRegistry (Registry)
open HayateRouting (wire evaluate eval_wire eval_literal)
open HayateRecognize (registers)
open HayatePayload (Stream)
open HayateSparse (Trace)
open HayateStack (roundOuter)
open HayateBundles (Tuple)
open HayateTransform (Index)
open HayateGate (Padded)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

def firstRow (a : Fin 3) : Padded := ⟨256*a.val,by omega⟩

variable {k g e : ℕ} {v : Version} {xs : Stream} (gate : Fin k) (size : k ≤ 2^e)

theorem start (a : Fin 3) :
    Located (roundOuter e) 18 (mainIndex gate false size (firstRow a) 0).val gate.val a.val 0 := by
  have h := HayateLocations.main gate false size (firstRow a) 0
  have left : (HayateLocations.block false (firstRow a)).val = a.val := by
    simp [HayateLocations.block,HayateLocations.side,firstRow]
  have right : (HayateLocations.inner (firstRow a) 0).val = 0 := by
    simp [HayateLocations.inner,firstRow]
  rw [left,right] at h
  exact h

include size

theorem main {s : Registry (count v k) 18 g 17 (20+e)} (layout : s.layout = roundOuter e)
    (read : Provided (rotationPlan v k e) xs 0 s.data.tasks) :
    HayateMapping.Main v gate s := by
  let src := rotation v k e
  let z := fun a => mainIndex gate false size (firstRow a) 0
  have pos (a : Fin 3) : Located s.layout 18 (z a).val gate.val a.val 0 :=
    layout.symm ▸ start gate size a
  have atByte (a : Fin 3) (b : Bool) (u : Tuple (count v k)) (h : Fin 8) :
      src (digit (finTwoEquiv.symm b) h) u (z a).val =
        Trace.rows (d := 18) u (HayateLocations.digit v gate b h a) 0 := by
    unfold src z
    rw [rotated u _ gate a (start gate size a),digit_addr]
  have atFlag (a : Fin 3) (b : Bool) (u : Tuple (count v k)) :
      src (flag (finTwoEquiv.symm b)) u (z a).val =
        Trace.rows (d := 18) u (HayateLocations.flag v gate b a) 0 := by
    unfold src z
    rw [rotated u _ gate a (start gate size a),flag_addr]
  constructor
  · intro b h a
    apply registers s (pos a)
    intro u
    apply supplied read
    simpa only [HayateMapping.low,atByte,atFlag,List.map_cons,List.map_nil,eval_wire] using
      low src u (z a).val (finTwoEquiv.symm b) h
  · intro b h a
    apply registers s (pos a)
    intro u
    apply supplied read
    simpa only [HayateMapping.high,atByte,List.map_cons,List.map_nil,eval_wire] using
      high src u (z a).val (finTwoEquiv.symm b) h
  intro b a
  apply registers s (pos a)
  intro u
  apply supplied read
  simpa only [HayateMapping.last,atByte,atFlag,List.map_cons,List.map_nil,HayateMapping.guard,map_add,map_sub,
    eval_wire,eval_literal] using guard src u (z a).val (finTwoEquiv.symm b)

theorem key {s : Registry (keyCount k) 11 g 12 (10+e)}
    (layout : s.layout = HayateStack.switching e)
    (read : Provided (switchingPlan v k e) xs 1 s.data.tasks) :
    HayateMapping.SwitchAt v gate s := by
  let src := switched v k e
  let z := keyIndex gate false size 0
  have point : Located (HayateStack.switching e) 11 z.val gate.val 0 0 :=
    HayateLocations.key gate false size 0
  have pos : Located s.layout 11 z.val gate.val 0 0 := layout.symm ▸ point
  have atDigit (u : Tuple (keyCount k)) (h : Fin 13) :
      src (limb h) u z.val = Trace.rows (d := 11) u (HayateLocations.keyDigit gate h) 0 := by
    unfold src limb
    rw [read_key u _ gate point,limb_addr]
  have atBorrow (u : Tuple (keyCount k)) (h : Fin 12) :
      src (borrow h) u z.val = Trace.rows (d := 11) u (HayateLocations.borrow v gate h) 0 := by
    unfold src borrow
    rw [read_key u _ gate point,borrow_addr]
  constructor
  · apply registers s pos
    intro u
    apply supplied read
    simpa only [atDigit,atBorrow,List.map_cons,List.map_nil,eval_wire] using initial u z.val src
  · intro h
    apply registers s pos
    intro u
    apply supplied read
    simpa only [atDigit,atBorrow,List.map_cons,List.map_nil,eval_wire] using interior u z.val src h
  apply registers s pos
  intro u
  apply supplied read
  simpa only [atDigit,atBorrow,List.map_cons,List.map_nil,eval_wire] using final u z.val src

end
end FormalProof4FHE.HasteBoots.HayateRecognizeLookup
