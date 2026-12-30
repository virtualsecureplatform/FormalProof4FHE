module
public import FormalProof4FHE.HasteBoots.HayateSwitchOrbitCollect

@[expose] public section
/-! Release path of orbit from the bit-reversed FFT through the
parallel permutation. Call 381 runs the extracted WHIR FFT. -/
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

namespace Orbit
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open Model
variable {p : Plan K}
variable {enc : Encoder p}

def mapReverse (n : ℕ) (v : V) : Option V := do
  let .word s := v.field 1 | none
  return indexed n (reorder (v.field 0) s)

def transformCall : ℕ → List V → Option V
  | 381,[.vector k f,.word n,.custom g] => fft k f n g
  | 22,[.word n] => if n = 0 then none else some (.word n.log2)
  | 273,[v] => zeroTo v
  | 382,[.iter n _ 0,v] => mapReverse n v
  | 383,[v] => collect v
  | _,_ => none

def fftVM : Machine Goldilocks Unit :=
  { Code.plain transformCall with globals := fun i => if i = 31 then .word 64 else .empty }

def transform (v : V) (n : ℕ) (g : Goldilocks) :=
  Code.evaluate fftVM Code.transform 7 [v,.word n,.custom g]

def start (m : Fin d → Goldilocks) (n : ℕ) (g : Goldilocks) : Code.Entry Goldilocks Unit :=
  ⟨0,[(1,vec m),(2,.word n),(3,.custom g)],()⟩

def raw (m : Fin d → Goldilocks) (n : ℕ) (g : Goldilocks) : Code.Entry Goldilocks Unit :=
  ⟨2,[(2,.word n),(4,vec (permutation m n g))],()⟩

def mapped (m : Fin d → Goldilocks) (n : ℕ) (g : Goldilocks) : Code.Entry Goldilocks Unit :=
  ⟨8,[(11,.iter n (cells (n := n) (orbit m g)) 0)],()⟩

theorem first (m : Fin d → Goldilocks) (g : Goldilocks) (le : d ≤ n)
    (domain : Dif.Supported d n g) :
    Code.Path fftVM Code.transform (start m n g) 1 (raw m n g) := by
  intro b
  let s := (start m n g).before fftVM Code.transform b 0
  change Code.Entry.has _ (Code.resume 4 2 ((fft d (cells m) n g).map (·,s)))
  rw [fft_eq m g le domain]
  exact ⟨rfl,rfl,rfl,rfl,trivial⟩

theorem reversed (ok : Fits enc) (m : Fin d → Goldilocks) :
    Code.Path fftVM Code.transform (raw m p.n enc.g) 3 (mapped m p.n enc.g) := by
  let r : Code.Entry Goldilocks Unit :=
    ⟨4,[(2,.word p.n),(4,vec (permutation m p.n enc.g)),(9,.word p.n.log2)],()⟩
  have log : Code.Path fftVM Code.transform (raw m p.n enc.g) 1 r := by
    intro b
    let s := (raw m p.n enc.g).before fftVM Code.transform b 0
    change Code.Entry.has _ (Code.resume 9 4
      ((if p.n = 0 then none else some (Cell.word (X := Goldilocks) p.n.log2)).map (·,s)))
    rw [ite_eq_right p.pos.ne']
    exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩
  refine log.trans (k := 2) ?_
  intro b
  let s := r.before fftVM Code.transform b 1
  change Code.Entry.has _ (Code.resume 11 8 (some
    (indexed p.n (reorder (vec (permutation m p.n enc.g)) (shift p.n)),s)))
  rw [indexed_eq _ _ (reorder_eq ok m)]
  exact ⟨rfl,rfl,rfl,trivial⟩

theorem transform_eq (ok : Fits enc) (domain : Dif.Supported p.k p.n enc.g)
    (m : Fin p.k → Goldilocks) :
    transform (vec m) p.n enc.g = some (vec (n := p.n) (orbit m enc.g)) := by
  let v := vec (n := p.n) (orbit m enc.g)
  let endStep : Code.Entry Goldilocks Unit := ⟨9,[(0,v)],()⟩
  have done : Code.Path fftVM Code.transform (mapped m p.n enc.g) 1 endStep := by
    intro b
    let s := (mapped m p.n enc.g).before fftVM Code.transform b 0
    change Code.Entry.has _ (Code.resume 0 9
      ((collect (.iter p.n (cells (n := p.n) (orbit m enc.g)) 0)).map (·,s)))
    rw [collect_eq]
    exact ⟨rfl,rfl,rfl,trivial⟩
  have final : Code.Total fftVM Code.transform endStep 2 (fun x _ => x = v) :=
    Code.Total.returned (v := v) (s := ()) (fun _ => rfl) rfl
  have steps := ((first m enc.g ok.length domain).trans (reversed ok m)).trans done
  have proof := final.after steps (m := 7) le_rfl
  obtain ⟨x,h,run,hx⟩ := proof.use (o := .atBlock 0
    (Code.args [vec m,.word p.n,.custom enc.g] ())) ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩
  unfold transform Code.evaluate Code.eval Code.invoke
  rw [run,hx]
  rfl

end Orbit

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
