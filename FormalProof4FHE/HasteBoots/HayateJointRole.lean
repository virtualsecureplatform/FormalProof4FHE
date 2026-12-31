module
public import FormalProof4FHE.HasteBoots.HayateJointLookup

@[expose] public section
/-! One transcript for shared products, lookup GKR and late tests.
The proof may adapt the lookup tasks to the early draws. The terminal
request and both sets of affine certificates must refer to one opening. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open NativeFields HayateDesign
open HayateGoldSix (K)
open HayateSparse (Trace)
open HayateBundles (Tuple)
open HayateReadOpening (Entry)
open HayateCubic (Pool)
open HayateChecks (Log Safe)
open HayateScript (Script Runs)
open HayateRouting (native)
open HayateBase (up phi)
set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1024

namespace Circuit

open HayateAtomic (V)
open HayatePacked (nodes Shape)
open HayateMatrix (Source Certificate Point)
open HayateRegistry (Registry)
open HayateGkr (Output)
open HayateEquality (Track)

variable {r d t n g j : ℕ} {xs ys : List Bool} {X Y J T : Type}

structure Role (r d g j n : ℕ) (X Y : Type) (xs ys : List Bool) where
  early : ∀ p : Pool (Tuple r), Part p d X xs
  registry : X → Registry r d g j n
  late : ∀ p : Pool (Tuple r), X → Output j n → Part p d Y ys

structure Result (X Y : Type) (j n : ℕ) where
  x : X
  out : Output j n
  y : Y

def calls (j n : ℕ) (xs ys : List Bool) := xs ++ (HayateGkr.calls j n ++ ys)

namespace Role

variable (v : Role r d g j n X Y xs ys) (p : Pool (Tuple r)) (z : Result X Y j n)

def play : Script (Result X Y j n) (calls j n xs ys) :=
  (v.early p).play.bind fun x =>
  ((v.registry x).data.play p).bind fun out =>
  (v.late p x out).play.map fun y => ⟨x,out,y⟩

def holds (u : Tuple r) :=
  (v.early p).holds z.x u ∧ (v.registry z.x).data.valid u ∧
    (v.late p z.x z.out).holds z.y u

def checks (e : Entry r) :=
  (v.early p).check z.x ∧ (v.early p).linked z.x e ∧ z.out.tree.ok ∧
  (v.late p z.x z.out).check z.y ∧ (v.late p z.x z.out).linked z.y e

variable {i : Fin 6} {a : Setup} {y : Word i r} {e : Entry r} {log : Log}

def located (y : Word i r) (e : Entry r) :=
  ∃ view : Lookup (v.registry z.x) e z.out.tree.point, view.addresses y ∧
    (v.registry z.x).data.terminal view.values z.out

def retry := HayateGrand.retry (v.registry z.x).data.tasks z.out.coins

theorem clean (safe : Safe log) (run : Runs log (v.play p) z) : ¬v.retry z := by
  obtain ⟨x,_,more⟩ := run.bind
  obtain ⟨out,hr,more⟩ := more.bind
  obtain ⟨_,_,rfl⟩ := more.map
  exact ((v.registry x).data.recover p safe hr).1

theorem recover (good : Good liveRoots a) (safe : Safe log)
    (run : Runs log (v.play (pool a i y)) z) (checked : v.checks (pool a i y) z e)
    (linked : v.located z y e) {u : Tuple r} (mem : u ∈ (pool a i y).list)
    (base : HayateRouting.native d u) (claims : Claims d e u) :
    v.holds (pool a i y) z u := by
  obtain ⟨x,hx,more⟩ := run.bind
  obtain ⟨out,hr,more⟩ := more.bind
  obtain ⟨late,hy,rfl⟩ := more.map
  obtain ⟨first,front,tree,last,back⟩ := checked
  obtain ⟨view,addr,terminal⟩ := linked
  exact ⟨(v.early _).recover safe hx first e front u mem base claims,
    ((v.registry x).data.recover _ safe hr).2 u mem view.values tree terminal
      (Lookup.authentic out view good addr mem claims),
    (v.late _ x out).recover safe hy last e back u mem base claims⟩

end Role
end Circuit

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
