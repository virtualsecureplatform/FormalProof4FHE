module
public import FormalProof4FHE.HasteBoots.HayateSwitchDifPowers
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeDifLanes

@[expose] public section
/-! Read back two disjoint mutable slices at the return of a WHIR
helper. The external slots follow all its MIR locals, so the ordinary
address and indexed-store rules handle both writes. -/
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
open Finset

namespace Dif
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open ConcreteNTTBitReverse (word)
open HayateKeyTransform (low highPart dif evaluation)
open WhirBooleanRows (join)


namespace Buffers

variable {X H : Type}

def both (vm : Machine X H) (p : Body) (o : Progress X H) :
    Option (Cell X × Cell X × Cell X × H) :=
  match o with
  | .atBlock i m =>
    match p.blocks.find? (fun b => b.number == i) with
    | some ⟨_,body,.ret⟩ =>
      let b := Bank.update vm.globals m.slots body
      some (b 0,b p.locals.length,b (p.locals.length+1),m.state)
    | _ => none
  | _ => none

theorem returns (vm : Machine X H) (p : Body) {o : Progress X H} {x u v : Cell X} {s : H}
    (ok : both vm p o = some (x,u,v,s)) : vm.next p o = .returned x s := by
  cases o with
  | atBlock i m =>
    cases eq : p.blocks.find? (fun b => b.number == i) with
    | none => simp [both,eq] at ok
    | some b =>
      obtain ⟨j,body,exit⟩ := b
      cases exit <;> simp [both,eq] at ok
      obtain ⟨rfl,rfl,rfl,rfl⟩ := ok
      rw [Machine.next,eq]
      rfl
  | _ => cases ok

def start (p : Body) (args : List (Cell X)) (l r : Cell X) (s : H) : Progress X H :=
  let m := Code.args args s
  .atBlock 0 ((m.write p.locals.length l).write (p.locals.length+1) r)

def invoke (vm : Machine X H) (p : Body) (n : ℕ)
    (args : List (Cell X)) (l r : Cell X) (s : H) :=
  both vm p (vm.run p (start p args l r s) n)

theorem executed {vm : Machine X H} {p : Body} {n : ℕ}
    {args : List (Cell X)} {l r x u v : Cell X} {s t : H}
    (h : invoke vm p n args l r s = some (x,u,v,t)) :
    vm.run p (start p args l r s) (n+1) = .returned x t :=
  returns vm p h

def patch (k : ℕ) (old fresh : Row) : Row := fun j => if j < k then fresh j else old j

theorem patch_zero (old fresh : Row) : patch 0 old fresh = old := by
  funext i
  simp [patch]

theorem patch_at (k : ℕ) (old fresh : Row) : patch k old fresh k = old k := by
  simp [patch]

theorem overwrite (k : ℕ) (h : k < n) (old fresh : Row) :
    (vec n (patch k old fresh)).replace [k] (base (fresh k)) =
      vec n (patch (k+1) old fresh) := by
  rw [vec,Cell.replace,ite_eq_left h,vec]
  congr 1
  funext j
  by_cases hj : j = k
  · simp [hj,cells,patch,Cell.replace]
  · simp [hj,cells,patch,show j < k+1 ↔ j < k by omega]

theorem pick (k : ℕ) (h : k < n) (old fresh : Row) :
    (if k < n then cells (patch k old fresh) k else Cell.empty) = base (old k) := by
  rw [ite_eq_left h,cells,patch_at]

end Buffers

end Dif

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
