module
public import FormalProof4FHE.HasteBoots.HayateSwitchFinishSeed

@[expose] public section
/-! The two stores in the extracted tensor loop, including the wrapping high address. -/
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

theorem room (ok : w.Fits) (h : j < w.m) (lt : l < 2^j) : l+2^j < w.k := by
  have le : 2^(j+1) ≤ w.k := ok.pow.symm ▸ Nat.pow_le_pow_right (by decide : 0 < 2) h
  rw [pow_succ] at le
  omega

def taken := w.onCell i j (l+1) 60 (w.row i j l) [(48,.present (.word l))]
def fetched := w.onCell i j (l+1) 71 (w.row i j l)
  [(52,.word l),(55,ext (product (w.t i) j l))]
def dest := w.onCell i j (l+1) 82 (w.row i j l)
  [(52,.word l),(53,ext (product (w.t i) j l * fac (w.t i) j true)),(59,ptr 15 (l+2^j))]
def stored := w.onCell i j (l+1) 86 (w.half i j l) [(66,ptr 15 l)]

theorem take_cell (lt : l < 2^j) : Path (w.loop i j l) 1 (w.taken i j l) := by
  intro b
  let m := (w.loop i j l).before vm Code.finish b 0
  change Code.Entry.has _ (Code.resume 48 60 (if l < 2^j then
    some (.present (.word l),m.write 47 (.iter (2^j) Cell.word (l+1))) else some (.absent,m)))
  rw [ite_eq_left lt]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem fetch (lt : l < 2^j) (room : l+2^j < w.k) :
    Path (w.taken i j l) 2 (w.fetched i j l) := by
  intro b
  let m := (w.taken i j l).before vm Code.finish b 1
  change Code.Entry.has _ (Code.resume 55 71
    (if l < w.k then some (vals w.k (w.row i j l) l,m) else none))
  have small : l < w.k := by omega
  rw [ite_eq_left small,vals,ite_eq_left small,row,previous _ _ _ _ lt]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem multiply (ok : w.Fits) (room : l+2^j < w.k) :
    Path (w.fetched i j l) 2 (w.dest i j l) := by
  intro b
  let m := (w.fetched i j l).before vm Code.finish b 1
  change Code.Entry.has _ (Code.resume 59 82
    (if (l+2^j)%2^64 < w.k then some (ptr 15 ((l+2^j)%2^64),m) else none))
  rw [Nat.mod_eq_of_lt (room.trans (w.small ok)),ite_eq_left room]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem store_high (lt : l < 2^j) (room : l+2^j < w.k) :
    Path (w.dest i j l) 1 (w.stored i j l) := by
  intro b
  let m := (w.dest i j l).before vm Code.finish b 0
  have data : m.slots 15 = arr w.k (w.half i j l) :=
    insert_high (w.t i) (w.temp i) j l lt room
  have hit : access m 15 l = some (ptr 15 l,m) := by
    rw [access,data]
    exact ite_eq_left (show l < w.k by omega)
  change Code.Entry.has _ (Code.resume 66 86 (access m 15 l))
  rw [hit]
  exact ⟨rfl,rfl,rfl,rfl,data,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem store_low (lt : l < 2^j) (room : l+2^j < w.k) :
    Path (w.stored i j l) 2 (w.loop i j (l+1)) := by
  let e := w.onCell i j (l+1) 90 (w.row i j (l+1))
  have step : Path (w.stored i j l) 1 e := by
    intro b
    let m := (w.stored i j l).before vm Code.finish b 0
    change Code.Entry.has _ (Code.resume 64 90 (update m 15 l (· * fac (w.t i) j false)))
    rw [insert_low (w.t i) (w.temp i) j l lt room _ rfl]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact step.trans (k := 1) fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem step (ok : w.Fits) (h : j < w.m) (lt : l < 2^j) :
    Path (w.loop i j l) 8 (w.loop i j (l+1)) := by
  have space := w.room j l ok h lt
  exact ((((w.take_cell i j l lt).trans (w.fetch i j l lt space)).trans
    (w.multiply i j l ok space)).trans (w.store_high i j l lt space)).trans
      (w.store_low i j l lt space)

end Work

end Finish

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
