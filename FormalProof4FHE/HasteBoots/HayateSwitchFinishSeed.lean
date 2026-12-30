module
public import FormalProof4FHE.HasteBoots.HayateSwitchFinishScratch

@[expose] public section
/-! Take a tensor from the consuming iterator and seed scratch[0] with its scale. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Finset

namespace Finish
variable {a : Setup} {j k : Fin 6} {d n : ℕ}

namespace Work
variable (w : Work)
variable (i j l : ℕ)

def onTerm (pc : ℕ) (g : Fn) (extra : Live Data := []) : Frame :=
  ⟨pc,[(1,w.input),(2,arr w.k (w.result i)),(15,arr w.k g),
    (21,.iter w.ts.length w.term (i+1)),(22,.present (w.term i))] ++ extra,()⟩

def row := buf (w.t i) (w.temp i) j l
def half := high (w.t i) (w.temp i) j l

def scan (pc : ℕ := 43) (extra : Live Data := []) :=
  w.onTerm i pc (w.row i j 0)
    ([(34,.iter w.m (pairAt (factors (w.t i))) j)] ++ extra)

def onBit (pc : ℕ) (g : Fn) (extra : Live Data := []) :=
  w.onTerm i pc g ([(34,.iter w.m (pairAt (factors (w.t i))) (j+1))] ++ extra)

def onCell (pc : ℕ) (g : Fn) (extra : Live Data := []) :=
  w.onBit i j pc g ([(40,ext (fac (w.t i) j false)),(41,ext (fac (w.t i) j true)),
    (42,.word (2^j)),(47,.iter (2^j) Cell.word l)] ++ extra)

def loop := w.onCell i j l 56 (w.row i j l)

theorem take_term (h : i < w.ts.length) :
    Path (w.terms i) 1 (w.onTerm i 26 (w.temp i)) := by
  intro b
  let m := (w.terms i).before vm Code.finish b 0
  change Code.Entry.has _ (Code.resume 22 26 (if i < w.ts.length then
    some (.present (w.term i),m.write 21 (.iter w.ts.length w.term (i+1))) else some (.absent,m)))
  rw [ite_eq_left h]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem start_term (ok : w.Fits) (h : i < w.ts.length) :
    Path (w.terms i) 7 (w.scan i 0) := by
  let e := w.onTerm i 26 (w.temp i)
  let f := w.onTerm i 32 (w.temp i)
    [(26,w.term i),(27,ext (w.t i).scale),(28,ptr 15 0)]
  have addr : Path e 2 f := by
    intro b
    let m := e.before vm Code.finish b 1
    change Code.Entry.has _ (Code.resume 28 32
      (if 0 < w.k then some (ptr 15 0,m) else none))
    rw [ite_eq_left (w.pos ok)]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  refine ((w.take_term i h).trans addr).trans (k := 4)
    fun _ => ⟨rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,trivial⟩
  exact seed _ _ (w.pos ok)

theorem bit_start (ok : w.Fits) (h : j < w.m) :
    Path (w.scan i j) 4 (w.loop i j 0) := by
  let e := w.onBit i j 46 (w.row i j 0) [(35,.present (pairAt (factors (w.t i)) j))]
  have take : Path (w.scan i j) 1 e := by
    intro b
    let m := (w.scan i j).before vm Code.finish b 0
    let f := pairAt (factors (w.t i))
    change Code.Entry.has _ (Code.resume 35 46 (if j < w.m then
      some (.present (f j),m.write 34 (.iter w.m f (j+1))) else some (.absent,m)))
    rw [ite_eq_left h]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  have lt := h.trans ok.bits
  have shift : (1 <<< (j % 64)) % 2^64 = 2^j := by
    rw [Nat.mod_eq_of_lt lt,Nat.shiftLeft_eq,one_mul,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) lt)]
  refine take.trans (k := 3) fun _ =>
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,trivial⟩
  · exact congrArg Cell.word shift
  · exact congrArg (fun n => Cell.iter n Cell.word 0) shift

end Work

end Finish

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
