module
public import FormalProof4FHE.HasteBoots.HayatePackedPrefix
public import FormalProof4FHE.HasteBoots.HayateSingle

@[expose] public section
/-!
# Public source data for each kind of gate check

Table maps and a received-word pool determine the public source
tables. Terminal values and certificates are absent from the data
used to choose the earlier packed challenges.
-/
namespace FormalProof4FHE.HasteBoots.HayateComponentPrefix

open HayateGuide (Guide)
open HayateCubic (Pool)
open HayateBundles (Tuple)
open HayateEquality (Track)
open HayateNative (Product FusedGate Prefix accTrack)
open HayateHadamard (shape)
open HayateMatrix (Source)
open HayateSingle (Plain)
open HayateScript (Script)
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 18000

variable {P A B : Type} {bs cs : List Bool} {r d n t k e : ℕ}

def pair {f : P → Script A bs} {g : P → Script B cs} (a : Guide f) (b : Guide g) :
    Guide (fun p => (f p).bind fun x => (g p).map (Prod.mk x)) :=
  a.bind _ ((b.pull (fun z : P × A => z.1)).map (B := A × B) (fun z => Prod.mk z.2))

abbrev Group (r : ℕ) (A : Type) := Pool (Tuple r) × A

def plain : Guide (fun z : Group r (Plain r d n t) =>
    (HayateSingle.part (bs := bs) z.1 z.2).play) :=
  (HayatePackedPrefix.guide (I := Tuple r) (n := n) (shape t)).pull
    (fun z : Group r (Plain r d n t) => (z.1,
      fun u j => (z.2.data.tables (HayateSingle.sole j)).table (HayateBase.rows d u),z.2.proof))

def product : Guide (fun z : Group r (Product r d n) =>
    (z.2.part (bs := bs) z.1).play) :=
  (HayatePackedPrefix.guide (I := Tuple r) (n := n) (shape 1)).pull
    (fun z : Group r (Product r d n) => (z.1,
      fun u j => (z.2.tables j).table (HayateBase.rows d u),z.2.messages))

abbrev Residual (r : ℕ) := ∀ i, Source r 18 (accTrack i).vars

def fused : Guide (fun z : Group r (FusedGate r) =>
    ((HayateEquality.component (bs := bs) z.1 accTrack z.2.residual).thenDo fun _ =>
      z.2.mono.part z.1).play) := by
  let a := Guide.whole (fun p : Group r (Residual r) =>
    (HayateEquality.component (bs := bs) p.1 accTrack p.2).play)
  exact pair (a.pull (fun z : Group r (FusedGate r) => (z.1,z.2.residual)))
    ((product (bs := bs) (r := r) (d := 18) (n := 17)).pull
      (fun z : Group r (FusedGate r) => (z.1,z.2.mono)))

abbrev SumRows (r k : ℕ) := Fin k → Source r 18 (Track.full 8).vars

def prefixed : Guide (fun z : Group r (Prefix r k e) =>
    ((z.2.mono.part (bs := bs) z.1).thenDo fun _ =>
      HayateEquality.component z.1 (fun _ : Fin k => Track.full 8) z.2.finalSum).play) := by
  let b := Guide.whole (fun p : Group r (SumRows r k) =>
    (HayateEquality.component (bs := bs) p.1 (fun _ : Fin k => Track.full 8) p.2).play)
  exact pair ((product (bs := bs) (r := r) (d := 18) (n := 17+e)).pull
    (fun z : Group r (Prefix r k e) => (z.1,z.2.mono)))
    (b.pull (fun z : Group r (Prefix r k e) => (z.1,z.2.finalSum)))

abbrev Extract (r : ℕ) := Source r 11 (Track.full 8).vars

def input : Guide (fun z : Group r (Extract r) =>
    (HayateEquality.component (bs := bs) z.1 (fun _ : Unit => Track.full 8)
      (fun _ => z.2)).play) := Guide.whole _

end
end FormalProof4FHE.HasteBoots.HayateComponentPrefix
