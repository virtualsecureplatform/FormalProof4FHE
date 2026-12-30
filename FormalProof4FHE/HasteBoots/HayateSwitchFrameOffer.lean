module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameRead
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameClaims

@[expose] public section
/-! A service draw feeds its request before consulting the oracle.
A successful return gives an exact continuation equation for any
subsequent computation. A zero-length initial row draw still absorbs
its request, without reading the oracle. -/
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

namespace Model
variable {a : Setup} {j k : Fin 6} {d n : ℕ}


structure Config (a : Setup) where
  api : Backend
  feed : Feed
  top : Fin 6
  head : Sampler Response (Fin (P a top).d → K)
  coin : Sampler Response K

variable (c : Config a)

def offer {Y : Type} (h : Cursor) (fr : Frame)
    (get : Response → Option Y) (pack : Y → Slot a) : Write a :=
  let t := h.feed c.api.hash [fr]
  (c.feed.get get t.state).map fun z => (pack z,tape,t.ask)

theorem offer_eq {Y : Type} {h u : Cursor} {fr : Frame} {x y : Slot a}
    {get : Response → Option Y} {pack : Y → Slot a}
    (ok : offer c h fr get pack = some (x,y,u)) :
    ∃ z, x = pack z ∧ y = tape ∧
      ∀ k, sample c.api.hash c.feed h [fr] get k = k z u := by
  simp only [offer,Option.map_eq_some_iff,Prod.mk.injEq] at ok
  obtain ⟨z,got,rfl,rfl,rfl⟩ := ok
  exact ⟨z,rfl,rfl,fun k => by simp only [sample,got]⟩

def drawHead (h : Cursor) (n : ℕ) (head : Sampler Response (Fin n → K)) : Write a :=
  match n,head with
  | 0,_ => some ((coords (d := 0) Fin.elim0).cell,tape,h.feed c.api.hash [request 7 0])
  | n+1,head => offer c h (request 7 (n+1)) head.read (fun γ => (coords γ).cell)

theorem drawHead_eq {h u : Cursor} {x y : Slot a} {head : Sampler Response (Fin n → K)}
    (ok : drawHead c h n head = some (x,y,u)) :
    ∃ γ, x = (coords γ).cell ∧ y = tape ∧
      ∀ k, rows c.api.hash c.feed h n head k = k γ u := by
  cases n with
  | zero =>
    rw [drawHead,Option.some.injEq,Prod.mk.injEq,Prod.mk.injEq] at ok
    obtain ⟨rfl,rfl,rfl⟩ := ok
    exact ⟨Fin.elim0,rfl,rfl,fun _ => rfl⟩
  | succ n =>
    rw [drawHead] at ok
    obtain ⟨z,hz,hy,run⟩ := offer_eq c ok
    exact ⟨z,hz,hy,fun k => by rw [Replay.rows]; exact run k⟩

def pointDraw (j : Fin 6) (h : Cursor) : Write a :=
  offer c h (request 3 ((P a j).m*(P a j).t)) (channel liveRoots a j).points.read
    (fun z => (points (a := a) (j := j) z).cell)

def indexDraw (j : Fin 6) (h : Cursor) : Write a :=
  offer c h (request 4 (P a j).count) (channel liveRoots a j).ids.read
    (fun ids => .custom (.index j ids))

def scalarDraw (h : Cursor) : Write a :=
  offer c h (request 11 1) c.coin.read (fun z => (vector [z]).cell)

def batchDraw (h : Cursor) (b : Slot a) : Write a :=
  match b.field 2 with
  | .custom (.index j ids) =>
    let v := elem (b.field 0)
    let xs := elements (b.field 3)
    -- A typed coefficient channel is available exactly at this arity.
    if xs.length = (P a j).t + (picks ids).card then
      offer c h (request 5 (1 + xs.length)) ((channel liveRoots a j).coeff ids).read
        (fun β => .pair (scalar (weighted (p := P a j) ids β v xs)) (.custom (.coeff j ids β)))
    else none
  | _ => none

end Model

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
