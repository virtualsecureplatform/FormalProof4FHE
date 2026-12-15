module
public import FormalProof4FHE.HasteBoots.WhirPbsWord

@[expose] public section
/-! Fill both halves of each external product and the canonical negative
mask for the key switch. No validity of the linear equations is assumed. -/
namespace FormalProof4FHE.HasteBoots.WhirPbsWitness
open NativeFields (Goldilocks goldilocksModulus)
open NativeBlindRotation (Control rotate step)
open WhirGateLayout (Circuit)
open WhirGateCubic (Correct)
open WhirOtp (Memory)
open WhirAuxBuilder (Cell cell value read_cell read_scale read_constant read_add read_total)
open WhirPbsEmit (Wire source Present emit)
open WhirPbsRows (State Acc Key Reads increment read_convolution)
open WhirPbsRotation (difference read_rotation update)
open WhirPbsWord (fill read_digit mask unmasked satisfied same combine allRows)
open WhirPbsCompiler (both finish)
open WhirPulled (lift)
noncomputable section

variable {r m k n l d : ℕ} {c : Circuit r m k} {a g : Memory}

def state (a : Memory) (x : Acc n) (pads : Bool → Fin n → Cell) : State m n :=
  fun h i => cell (mask a (pads h i) (lift (x h i)))

theorem reads (x : Acc n) (pads : Bool → Fin n → Cell) :
    Reads a g (state (m := m) a x pads) x := by
  intro h i
  rw [state,read_cell,unmasked]

def delta (e : ℕ) (x : Acc n) : Acc n := (fun h => rotate e (x h)) - x

theorem diff {w : State m n} {x : Acc n} (read : Reads a g w x) (e : ℕ) :
    Reads a g (difference e w) (delta e x) := by
  intro h i
  rw [difference,WhirRadixRows.read_sub,read_rotation (read h),read,delta,
    Pi.sub_apply,Pi.sub_apply,map_sub]

theorem inc (a g : Memory) (bits : ℕ) (key : Key n l)
    (x : Fin n → Goldilocks) (src : Fin n → Wire m) :
    Reads a g (increment bits key (fun i => source (fill a (x i) (src i)))) (fun h i =>
      ∑ j : Fin l, NativeBlindRotation.mul (NativeBlindRotation.digit bits j x) (key j h) i) := by
  intro h i
  rw [increment,read_total,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact read_convolution (fun t => read_digit a g (x t) (src t) bits j.val) (key j h) i

def inputs (a : Memory) (y : Acc n) (src : Bool → Fin n → Wire m) :=
  fun h i => fill a (y h i) (src h i)

theorem next {w : State m n} {x : Acc n} (read : Reads a g w x) (bits e : ℕ)
    (key : Control goldilocksModulus n l) (src : Bool → Fin n → Wire m) :
    Reads a g (update bits key w (fun h i => source (inputs a (delta e x) src h i)))
      (step bits key e x) := by
  intro h i
  have each (b : Bool) := inc a g bits (key b) (delta e x b) (src b)
  rw [update,read_add,read_add,read]
  unfold inputs
  rw [each true h i,each false h i]
  simp only [delta,step,Pi.add_apply,NativeBlindRotation.externalProduct,Fintype.sum_bool,map_add]

theorem sides {f : Bool → Fin n → WhirPbsEmit.Block m}
    (h : ∀ b i, WhirPbsWord.Zero a g (f b i)) : WhirPbsWord.Zero a g (both f) :=
  combine (allRows (h false)) (allRows (h true))

def finalWires (a : Memory) (x : Acc n) (src : Fin n → Wire m) :=
  fun i => fill a ((-x false) i) (src i)

theorem last [NeZero n] (ok : Correct c a g) {w : State m n} {x : Acc n}
    (read : Reads a g w x) (bits : ℕ) (key : Key n l) (shape : d ≤ n) (src : Fin n → Wire m)
    (h : Present c (finish bits key shape w
      (NativeKeySwitch.extract shape (CanonicalKeySwitch.switch bits key x)) (finalWires a x src))) :
    WhirPbsWord.Zero a g (finish bits key shape w
      (NativeKeySwitch.extract shape (CanonicalKeySwitch.switch bits key x)) (finalWires a x src)) := by
  have prod : Reads a g (increment bits key (fun i => source (finalWires a x src i)))
      (CanonicalKeySwitch.increment bits key (x false)) := inc a g bits key (-x false) src
  have first := (WhirPbsEmit.split h).1
  refine combine (allRows fun i => satisfied ok (src i) ?_ (WhirPbsEmit.atIndex first i))
    (combine (allRows fun i => ?_) ?_)
  · rw [read_scale,read,Pi.neg_apply,map_neg,neg_one_mul]
  · split
    next hi =>
      apply same
      rw [prod,read_constant]
      simp [NativeKeySwitch.extract,hi,CanonicalKeySwitch.switch,NativeKeySwitch.initial]
    next hi =>
      apply same
      rw [prod,read_constant]
      simp [NativeKeySwitch.extract,hi,CanonicalKeySwitch.switch,NativeKeySwitch.initial]
  · apply same
    rw [read_add,prod,read,read_constant,← map_add]
    simp [NativeKeySwitch.extract,CanonicalKeySwitch.switch,NativeKeySwitch.initial,
      NativeKeySwitch.zeroIndex,add_comm]

end
end FormalProof4FHE.HasteBoots.WhirPbsWitness
