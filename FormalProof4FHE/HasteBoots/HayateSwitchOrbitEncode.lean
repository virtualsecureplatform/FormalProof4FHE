module
public import FormalProof4FHE.HasteBoots.HayateSwitchOrbitSum

@[expose] public section
/-! Execution of the projected branch of Plan::encode. The input
length is checked in the extracted body. The other branches are
unreachable on the six verifier stages. -/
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
attribute [local irreducible] transform project

def call : ℕ → List V → Option V
  | 270,[.vector n _] => some (.word n)
  | 271,[v,.word n,.custom g] => transform v n g
  | 273,[v] => zeroTo v
  | 275,[.iter n _ 0,cap] => some (indexed n (project (cap.field 0) (cap.field 1)))
  | 277,[v] => collect v
  | _,_ => none

abbrev machine := Code.plain call

abbrev Run := Code.Path machine Code.encode

def entry (enc : Encoder p) (m : Fin p.k → Goldilocks) (pc : ℕ) : Code.Entry Goldilocks Unit :=
  ⟨pc,[(1,view enc),(2,vec m)],()⟩

def transformed (enc : Encoder p) (m : Fin p.k → Goldilocks) : Code.Entry Goldilocks Unit :=
  ⟨12,[(1,view enc),(20,.word p.n),(25,vec (n := p.n) (orbit m enc.g))],()⟩

def ready (enc : Encoder p) (m : Fin p.k → Goldilocks) : Code.Entry Goldilocks Unit :=
  ⟨21,[(29,.iter p.n (cells (Lanes.codeword enc m)) 0)],()⟩

variable (m : Fin p.k → Goldilocks)

theorem length_check (enc : Encoder p) : Run (entry enc m 0) 2 (entry enc m 3) := by
  intro b
  let u := (entry enc m 0).before machine Code.encode b 1
  change Code.Entry.has _ (.atBlock (if decide (p.k = p.k) then 3 else 4) u)
  rw [decide_eq_true rfl]
  exact ⟨rfl,rfl,rfl,rfl,trivial⟩

theorem select (ok : Fits enc) (domain : Dif.Supported p.k p.n enc.g) : Run (entry enc m 3) 2 (transformed enc m) := by
  intro b
  let u := (entry enc m 3).before machine Code.encode b 1
  change Code.Entry.has _ (Code.resume 25 12 ((transform (vec m) p.n enc.g).map (·,u)))
  rw [transform_eq ok domain]
  exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem applyAll (ok : Fits enc) : Run (transformed enc m) 2 (ready enc m) := by
  intro b
  let u := (transformed enc m).before machine Code.encode b 1
  change Code.Entry.has _ (Code.resume 29 21 (some
    (indexed p.n (project (view enc) (vec (n := p.n) (orbit m enc.g))),u)))
  rw [indexed_eq _ (Lanes.codeword enc m) (project_eq ok m)]
  exact ⟨rfl,rfl,rfl,trivial⟩

theorem output (enc : Encoder p) : Code.Total machine Code.encode (ready enc m) 3
    (fun v _ => v = vec (Lanes.codeword enc m)) := by
  let e : Code.Entry Goldilocks Unit := ⟨24,[(0,vec (Lanes.codeword enc m))],()⟩
  have step : Run (ready enc m) 1 e := by
    intro b
    let u := (ready enc m).before machine Code.encode b 0
    change Code.Entry.has _ (Code.resume 0 24
      ((collect (.iter p.n (cells (Lanes.codeword enc m)) 0)).map (·,u)))
    rw [collect_eq]
    exact ⟨rfl,rfl,rfl,trivial⟩
  exact (Code.Total.returned (n := 2) (v := vec (Lanes.codeword enc m))
    (s := ()) (fun _ => rfl) rfl).after step le_rfl

theorem encode_eq (ok : Fits enc) (domain : Dif.Supported p.k p.n enc.g) :
    Code.evaluate machine Code.encode 9 [view enc,vec m] = some (vec (Lanes.codeword enc m)) := by
  have path := ((length_check m enc).trans (select m ok domain)).trans (applyAll m ok)
  have done := (output m enc).after path le_rfl
  obtain ⟨v,h,run,hv⟩ := done.use (o := .atBlock 0 (Code.args [view enc,vec m] ()))
    ⟨rfl,rfl,rfl,rfl,trivial⟩
  unfold Code.evaluate Code.eval Code.invoke
  rw [run,hv]
  rfl

def encode (p : Plan K) : Lanes.Encode p := fun enc xs => do
  let v ← Code.evaluate machine Code.encode 9 [view enc,vec xs.get]
  readVec p.n v

theorem encode_law (ok : Fits enc) (domain : Dif.Supported p.k p.n enc.g) : Lanes.law (encode p) enc := by
  intro m
  have h : vec (List.ofFn m).get = vec m := by
    have key (xs : List Goldilocks) : vec xs.get =
        .vector xs.length (fun i => ((xs[i]?).map Cell.custom).getD .empty) := by
      unfold vec
      congr 1
      funext i
      by_cases hi : i < xs.length <;> simp [cells,hi]
    rw [key,List.length_ofFn]
    unfold vec
    congr 1
    funext i
    simp only [List.getElem?_ofFn,cells]
    split <;> rfl
  rw [encode,h,encode_eq m ok domain]
  exact readVec_eq _

end Orbit

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
