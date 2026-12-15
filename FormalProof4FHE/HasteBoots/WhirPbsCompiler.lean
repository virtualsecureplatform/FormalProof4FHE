module
public import FormalProof4FHE.HasteBoots.WhirPbsEmit

@[expose] public section
/-! Generate the complete set of PBS equations from public parameters
and a choice of wires. Placement is independent of semantic validity. -/
namespace FormalProof4FHE.HasteBoots.WhirPbsCompiler
open WhirPbsEmit
open WhirAuxBuilder (Linear add scale constant install)
open WhirPbsRows (State Switch increment Key Ciphertext)
open WhirPbsRotation (Chain initial bias difference update)
open WhirPbsRelation (Claim Registered schedule)
open WhirGateLayout (Circuit)
open NativeFields (goldilocksModulus)
open NativeBlindRotation (Controls)
open WhirPulled (lift)
noncomputable section

structure Layout (m n : ℕ) where
  skipZero : Bool
  digits : ℕ → Bool → Fin n → Wire m
  state : ℕ → State m n
  finalDigits : Fin n → Wire m

variable {m n r k l d : ℕ} {c : Circuit r m k}

def both (f : Bool → Fin n → Block m) := join (batch (f false)) (batch (f true))

theorem each {f : Bool → Fin n → Block m} (h : Present c (both f)) (b : Bool) (i : Fin n) :
    Present c (f b i) := by
  cases b
  · exact atIndex (WhirPbsEmit.split h).1 i
  · exact atIndex (WhirPbsEmit.split h).2 i

def rounds (layout : Layout m n) (bits : ℕ) :
    Controls goldilocksModulus n l → ℕ → State m n → Block m × State m n
  | [], _, w => (⟨[],[]⟩,w)
  | (key,e)::rest, j, w =>
    let src := layout.digits j
    let u := layout.state j
    let inputs := both fun h i => emit (difference e w h i) (src h i)
    let next := update bits key w (fun h i => source (src h i))
    let outputs := both fun h i => equate (u h i) (next h i)
    let tail := rounds layout bits rest (j+1) u
    (join inputs (join outputs tail.1),tail.2)

theorem chain {layout : Layout m n} {bits : ℕ} {keys : Controls goldilocksModulus n l}
    {j : ℕ} {w : State m n} (h : Present c (rounds layout bits keys j w).1) :
    ∃ path, Chain c bits keys w path (rounds layout bits keys j w).2 := by
  induction keys generalizing j w with
  | nil => exact ⟨[],rfl⟩
  | cons head rest ih =>
    obtain ⟨key,e⟩ := head
    rw [rounds] at h ⊢
    obtain ⟨inputs,more⟩ := WhirPbsEmit.split h
    obtain ⟨outputs,tail⟩ := WhirPbsEmit.split more
    obtain ⟨path,ok⟩ := ih tail
    exact ⟨((fun b i => source (layout.digits j b i)),layout.state j)::path,
      fun b i => linked (each inputs b i),fun b i => equality (each outputs b i),ok⟩

variable [NeZero n]

def finish (bits : ℕ) (key : Key n l) (shape : d ≤ n) (w : State m n)
    (out : Ciphertext d) (src : Fin n → Wire m) : Block m :=
  let inc := increment bits key (fun i => source (src i))
  let inputs := batch fun i => emit (scale (-1) (w false i)) (src i)
  let mask := batch fun i : Fin d => if h : i.val = 0 then
      equate (inc false NativeKeySwitch.zeroIndex) (constant (lift (out.mask i)))
    else equate (inc false ⟨n-i.val,by have := i.isLt; omega⟩) (constant (lift (-out.mask i)))
  let body := equate (add (inc true NativeKeySwitch.zeroIndex) (w true NativeKeySwitch.zeroIndex))
    (constant (lift out.body))
  join inputs (join mask body)

theorem switched {bits : ℕ} {key : Key n l} {shape : d ≤ n} {w : State m n}
    {out : Ciphertext d} {src : Fin n → Wire m}
    (h : Present c (finish bits key shape w out src)) :
    Switch c bits key shape w out (fun i => source (src i)) := by
  obtain ⟨inputs,more⟩ := WhirPbsEmit.split h
  obtain ⟨mask,body⟩ := WhirPbsEmit.split more
  refine ⟨fun i => linked (atIndex inputs i),?_,equality body⟩
  intro i
  have e := atIndex mask i
  split
  next hi => rw [dite_eq_left hi] at e; exact equality e
  next hi => rw [dite_eq_right hi] at e; exact equality e

def compile (x : Claim) (layout : Layout m x.n) : Block m :=
  let _ := x.nz
  let front := NativePublic.frontend (n := x.n) x.stride x.input.1 x.input.2
  let keys := schedule layout.skipZero (NativePBS.controls x.key front)
  let br := rounds layout x.brBits keys 0 (initial (NativePBS.initial front))
  join br.1 (finish x.ksBits x.key.switching x.shape (bias br.2) x.output layout.finalDigits)

theorem registered {x : Claim} {layout : Layout m x.n}
    (h : Present c (compile x layout)) : Registered c x := by
  let _ := x.nz
  obtain ⟨br,ks⟩ := WhirPbsEmit.split h
  obtain ⟨path,ok⟩ := chain br
  exact ⟨layout.skipZero,path,_,_,ok,switched ks⟩

theorem constructed (x : Claim) (layout : Layout m x.n)
    (pos : Fin (compile x layout).rows.length → Fin r)
    (base : WhirMultiplicity.Lookup r m k)
    (ok : WhirAuxBuilder.Disjoint (patch (compile x layout) pos) base) :
    Registered (WhirMultiplicity.circuit (install (patch (compile x layout) pos) base)) x :=
  registered (installed _ _ _ ok)

end
end FormalProof4FHE.HasteBoots.WhirPbsCompiler
