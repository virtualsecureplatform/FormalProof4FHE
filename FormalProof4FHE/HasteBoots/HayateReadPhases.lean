module
public import FormalProof4FHE.HasteBoots.HayateReadOpening
public import FormalProof4FHE.HasteBoots.HayateReadProducts
public import FormalProof4FHE.HasteBoots.HayateMultiplicity

@[expose] public section
/-!
# Assembling a decoder from the four phases

The header accompanies every draw. Only the current phase must
supply its data. In particular the lookup reader takes its counts
from the parent and its product-tree messages from the active child.
-/
namespace FormalProof4FHE.HasteBoots.HayateReadPhases

open HayateProfiles (Tape)
open HayateRole (Role)
open HayateRolePrefix (Early Late Seen)
open HayateStage (Stage)
open HayateStagePrefix (Format)
open HayateNamed (Schema)
open HayateCircuit (Claim Reading)
open HayateCertified (Certificate)
open HayateRebase (Update pool)
open HayateParcel (Parcel)
open HayateGkr (Output)
open HayateLabels (printer)
open HayatePublication (Policy project Index)
open HayateHistory (Page)
open HayateCubic (Pool)
open HayateBundles (Tuple)
open HayateNative (Batch Fused Prefixed Switching)
open HayateNativePrefix
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open WhirMultiProof (Cache)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 26000


open HayateAnnouncements (Header Body Lift Plain)
open HayateSubmissions (Fields presented jobs)
open HayatePublicMessages (Contents Decoder Public sent)
open HayatePayload (parent child)
open HayateMessageRead (both pair_eq)
open HayateMultiplicity (lookup Provided)
open HayateBranches (announced)
open HayateReadProducts (Tables Maps Final start afterMain one common readProduct readGate readPrefix
  readGates readKeys)
open HayateHadamard (Data)
open HayateMatrix (Source)
open HayateEquality (Track)
open HayateReadOpening (Entry)
open NativeRootMessage (Digest)

variable {A B C D : Type}

def select (x y z : ℕ) (first : ℕ → Option A) (second : ℕ → Option B)
    (third : ℕ → Option C) (last : ℕ → Option D) (i : ℕ) :
    Option (A ⊕ B ⊕ C ⊕ D) :=
  if i < x then (first i).map Sum.inl
  else if i-x < y then (second (i-x)).map fun b => .inr (.inl b)
  else if i-x-y < z then (third (i-x-y)).map fun c => .inr (.inr (.inl c))
  else (last (i-x-y-z)).map fun d => .inr (.inr (.inr d))

theorem selected (x y z : ℕ) (first : ℕ → Option A) (second : ℕ → Option B)
    (third : ℕ → Option C) (last : ℕ → Option D) (i : ℕ)
    (a : A) (b : B) (c : C) (d : D) :
    select x y z first second third last i =
      some (if i < x then .inl a else .inr (if i-x < y then .inl b else
        .inr (if i-x-y < z then .inl c else .inr d))) ↔
      if i < x then first i = some a else if i-x < y then second (i-x) = some b
        else if i-x-y < z then third (i-x-y) = some c else last (i-x-y-z) = some d := by
  by_cases u : i < x
  · simp [select,u,Option.map_eq_some_iff]
  by_cases v : i-x < y
  · simp [select,u,v,Option.map_eq_some_iff]
  by_cases w : i-x-y < z <;> simp [select,u,v,w,Option.map_eq_some_iff]

variable {P X Y : Type} {d r g j n k : ℕ} {bs xs ys : List Bool}
    {goal : Claim k → Prop} {v : P → Role r d g j n bs X Y xs ys}
    {h : Reading v goal} {cert : Certificate h}
    {u : Update cert} {a : Early v} {b : Late v}


variable {fmt : Format d r bs} (s : Contents fmt) (f : Fields u a b)

abbrev Registry (r j : ℕ) := Σ m, HayateMultiplicity.Plan (Tuple r) m (j+1)

structure Parts (s : Contents fmt) (f : Fields u a b) where
  header : Header
  introAt : ℕ → Option f.Intro
  registry : Option (Registry r j)
  finalAt : ℕ → Option f.Final
  opening : ℕ → Option s.Data

def mid (n slot : ℕ) (z : Page) (p : Option (Registry r j)) (i : ℕ) :=
  p.bind fun m => lookup m.2 n slot z i

theorem middle (slot : ℕ) (z : Page) (p : Option (Registry r j)) (i : ℕ)
    (t : HayateGkr.Data (Tuple r) j n) :
    mid n slot z p i = some (announced t i) ↔
      ∃ m, p = some m ∧ Provided m.2 (parent z) slot t.tasks ∧
        (2*(j+1) ≤ i → HayateGkrMessages.Sent (child z) m.2.width t.path (i-2*(j+1))) := by
  simp only [mid,Option.bind_eq_some_iff,HayateMultiplicity.decoded]

def readParts (slot : ℕ) (z : Page) (l : List Tape) (p : Parts s f) : Option (Public s f) :=
  both Prod.mk (some (HayatePublicMessages.publicHeader s (l.length < xs.length) p.header))
    (select xs.length (HayateGkr.calls j n).length ys.length p.introAt
      (mid n slot z p.registry) p.finalAt p.opening l.length)

def Matches (slot : ℕ) (z : Page) (l : List Tape) (p : Parts s f) (x : s.Source) (q : P) :=
  let i := l.length
  let after := i-xs.length
  let y := (HayateGkr.calls j n).length
  let tail := after-y
  HayatePublicMessages.publicHeader s (i < xs.length) p.header =
      HayatePublicMessages.stamp s (i < xs.length) x ∧
    if i < xs.length then p.introAt i = some (f.introData q i)
    else if after < y then mid n slot z p.registry after =
      some (announced (jobs (v := v) q l) after)
    else if tail < ys.length then p.finalAt tail = some (f.finalData q tail)
    else p.opening (tail-ys.length) = some (s.opening x (tail-ys.length))

theorem parsed (slot : ℕ) (z : Page) (l : List Tape) (p : Parts s f) (x : s.Source) (q : P) :
    readParts s f slot z l p = some (sent s f x q l) ↔ Matches s f slot z l p x q := by
  simp only [readParts,sent,pair_eq,Option.some.injEq,presented,List.length_drop,selected,Matches]

abbrev Prepare := Page → List Tape → Option (Parts s f)

def decoder (slot : ℕ) (prepare : Prepare s f) : Decoder s f := fun _ z l =>
  (prepare z l).bind (readParts s f slot z l)

theorem decoded (slot : ℕ) (prepare : Prepare s f) (i : Index v) (z : Page) (l : List Tape)
    (x : s.Source) (q : P) :
    decoder s f slot prepare i z l = some (sent s f x q l) ↔
      ∃ p, prepare z l = some p ∧ Matches s f slot z l p x q := by
  simp only [decoder,Option.bind_eq_some_iff,parsed]

end
end FormalProof4FHE.HasteBoots.HayateReadPhases
