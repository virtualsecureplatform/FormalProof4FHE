module
public import FormalProof4FHE.HasteBoots.HayateSwitchAccumSeed

@[expose] public section
/-! Follow each weighted orbit lookup. Reduction by the power-of-two
domain commutes with wrapping machine addition, and the divisor is positive. -/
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

namespace Accum
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open Model
variable {p : Plan K}
attribute [local irreducible] win append

def address (i u : ℕ) := ((i+u) % 2^64 + 1) % 2^64

theorem cyclic {enc : Encoder p} (ok : Orbit.Fits enc) (i u : ℕ) :
    address i u % p.n = (i+1+u) % p.n := by
  have dv : p.n ∣ 2^64 := (dvd_of_eq ok.pow).trans (pow_dvd_pow 2 ok.bits.2.le)
  rw [address,Nat.mod_add_mod,Nat.mod_mod_of_dvd _ dv,Nat.add_right_comm]

namespace Input

variable (s : Input p) (i : s.Rank) (us : Powers) (u : Fin s.enc.width)

def coefficient := s.weight i * algebraMap Goldilocks K (s.enc.a (s.index i) u)

def column := ((s.index i).val+1+u.val) % p.n

def term : Power Goldilocks K := ⟨s.enc.g ^ s.column i u,s.coefficient i u⟩

def nextWeight := s.inner i us (u.val+1) 23
  [(42,.present (.pair (.word u) (base (s.enc.a (s.index i) u))))]

def safe := s.inner i us (u.val+1) 26
  [(47,base (s.enc.a (s.index i) u)),(49,.ptr 4),
   (52,.word (address (s.index i) u)),(56,.word p.n)]

def weighted := s.inner i us (u.val+1) 27
  [(49,.ptr 4),(51,.word (s.column i u)),(58,ext (s.coefficient i u))]

theorem nextWeight_path : Path (s.inner i us u) 1 (s.nextWeight i us u) := by
  intro b
  let m := (s.inner i us u).before (vm p) Code.powers b 0
  change Code.Entry.has _ (Code.resume 42 23 (if u.val < s.enc.width then
    some (.present (s.pairs i u),m.write 41 (.iter s.enc.width (s.pairs i) (u.val+1)))
    else some (.absent,m)))
  have eq : s.pairs i u = .pair (.word u) (base (s.enc.a (s.index i) u)) := by
    rw [pairs,enumerate,Function.comp_apply,Orbit.cells_eq]
    rfl
  rw [ite_eq_left u.isLt,eq]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem nonzero : Path (s.nextWeight i us u) 2 (s.safe i us u) := by
  intro b
  let m := (s.nextWeight i us u).before (vm p) Code.powers b 1
  change Code.Entry.has _ (if decide (p.n = 0) = false then Progress.atBlock 26 m else .stopped)
  rw [decide_eq_false p.pos.ne']
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem multiply (ok : Orbit.Fits s.enc) : Path (s.safe i us u) 1 (s.weighted i us u) := by
  intro b
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,rfl,trivial⟩
  change (if p.n = 0 then Cell.empty else Cell.word (address (s.index i) u % p.n)) =
    (Cell.word (X := Data p) (s.column i u))
  rw [ite_eq_right p.pos.ne',cyclic ok]
  rfl

theorem append_weight :
    Path (s.weighted i us u) 2 (s.inner i (us ++ [s.term i u]) (u.val+1)) := by
  let e := s.inner i (us ++ [s.term i u]) (u.val+1) 28
  have step : Path (s.weighted i us u) 1 e := by
    intro b
    let m := (s.weighted i us u).before (vm p) Code.powers b 0
    change Code.Entry.has _ (Code.resume 48 28 (show Option (V p × State p) from do
      let vs ← append (cap s.enc) (s.column i u) (s.coefficient i u) us
      some (.empty,{m with state := vs})))
    rw [append_eq]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact step.trans (k := 1) fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem inner_step (ok : Orbit.Fits s.enc) :
    Path (s.inner i us u) 6 (s.inner i (us ++ [s.term i u]) (u.val+1)) :=
  (((s.nextWeight_path i us u).trans (s.nonzero i us u)).trans
    (s.multiply i us u ok)).trans (s.append_weight i us u)

end Input

end Accum

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
