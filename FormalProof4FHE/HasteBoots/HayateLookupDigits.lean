module
public import FormalProof4FHE.HasteBoots.HayateLookupCells

@[expose] public section
/-!
# Native digit checks from the decoded lookup registry

This specialization derives the byte and borrow checks on recovered
rows directly from the public request order and the multiplicities.
It requires no independent table-membership or routing certificate.
-/
namespace FormalProof4FHE.HasteBoots.HayateLookupDigits

open HayateGoldSix (K)
open HayateBase (up rows)
open HayateRadix (F)
open HayateBundles (Tuple)
open HayateLookupTables (lo hi first middle)
open HayateLookupRequests (Sources Spec main key direct flag digit combine guard_value plan)
open HayateLookupEntries (lower_iff upper_iff guard_iff first_iff middle_iff last_iff)
open HayateComparison (cell loTable hiTable guardTable firstTable middleTable lastTable)
open HayateMultiplicity (Provided)
open HayateGkr (Data)
open HayatePayload (Stream)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000

variable {j n s : ℕ} {I : Type} {xs : Stream} {slot : ℕ}
open HayateLookupCells (supplied low high guard limb borrow initial interior final)
open HayateLookupSources (rotation switched rotationPlan switchingPlan rotated read_key
  limb_addr borrow_addr digit_addr flag_addr)
open HayateLocations (count keyCount Version Located keyDigit inner chunk mainIndex keyIndex
  coordinate)
open HayateGate (Round)
open HayateTransform (MainDigits KeyDigits)
open HayateMapping (digits switchingDigits)
open HayateRouting (native)

variable {v : Version} {k e : ℕ}

variable (gate : Fin k) (size : k ≤ 2^e)
include size

theorem main_digits {t : Data (Tuple (count v k)) 17 (20+e)}
    (read : Provided (rotationPlan v k e) xs 0 t.tasks)
    {u : Tuple (count v k)} (base : native 18 u) (j : Round) :
    MainDigits t u (digits v gate u j) := by
  intro b i
  let l := (inner (HayateGate.slot j) i).val
  let z := mainIndex gate false size (HayateGate.slot j) i
  have pos : Located (HayateStack.roundOuter e) 18 z.val gate.val (chunk j).val l := by
    have here : (HayateLocations.block false (HayateGate.slot j)).val = (chunk j).val := by
      simp [HayateLocations.block,HayateLocations.side,HayateGate.slot,chunk]
    exact here ▸ HayateLocations.main gate false size (HayateGate.slot j) i
  let f := up (rows 18 u (HayateLocations.flag v gate b (chunk j)) l)
  let a := rotation v k e
  have hit (h : Fin 8) : a (digit (finTwoEquiv.symm b) h) u z.val =
      up (digits v gate u j b h i) := by
    unfold a
    rw [rotated u _ gate (chunk j) pos,digit_addr,← base]
    rfl
  have flag_hit : a (flag (finTwoEquiv.symm b)) u z.val = f := by
    unfold a
    rw [rotated u _ gate (chunk j) pos,flag_addr,← base]
  refine ⟨z,f,?_⟩
  constructor
  · intro h
    exact supplied read _ _ _ (by
      simpa only [hit,flag_hit] using low a u z.val (finTwoEquiv.symm b) h)
  · intro h
    exact supplied read _ _ _ (by
      simpa only [hit] using high a u z.val (finTwoEquiv.symm b) h)
  exact supplied read _ _ _ (by
    simpa only [hit,flag_hit,HayateRadix.guard] using guard a u z.val (finTwoEquiv.symm b))

theorem key_digits {t : Data (Tuple (keyCount k)) 12 (10+e)}
    (read : Provided (switchingPlan v k e) xs 1 t.tasks)
    {u : Tuple (keyCount k)} (base : native 11 u) (b : Bool) :
    KeyDigits t u (switchingDigits gate u b) := by
  intro i
  let l := (coordinate b i).val
  let z := keyIndex gate b size i
  have pos : Located (HayateStack.switching e) 11 z.val gate.val 0 l :=
    HayateLocations.key gate b size i
  let a := switched v k e
  let c := fun j => rows 11 u (HayateLocations.borrow v gate j) l
  have hit (j : Fin 13) : a (limb j) u z.val = up (switchingDigits gate u b j i) := by
    unfold a limb
    rw [read_key u _ gate pos,limb_addr,← base]
    rfl
  have borrow_hit (j : Fin 12) : a (borrow j) u z.val = up (c j) := by
    unfold a borrow
    rw [read_key u _ gate pos,borrow_addr,← base]
  refine ⟨z,c,?_⟩
  constructor
  · exact supplied read _ _ _ (by
      simpa only [hit,borrow_hit] using initial u z.val a)
  · intro j
    exact supplied read _ _ _ (by
      simpa only [hit,borrow_hit] using interior u z.val a j)
  exact supplied read _ _ _ (by
    simpa only [hit,borrow_hit] using final u z.val a)

end
end FormalProof4FHE.HasteBoots.HayateLookupDigits
