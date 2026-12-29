module
public import FormalProof4FHE.HasteBoots.HayateDomains

@[expose] public section
/-!
# Recovering the public history of a linked request

The parent contains all earlier requests on its own stream
and a fingerprint for every completed child. A request on an
active child first recovers the parent seed request. Expanding
the finish fingerprints in order then gives all earlier streams.
No lookup is needed for a field receipt.
-/
namespace FormalProof4FHE.HasteBoots.HayateHistory

open InputIndexedOracle (Input)
open NativeRootMessage (Digest)
open NativeChildSeedView (quote)
open TranscriptFrame (Frame decodeAll encodeMany)
open HayateChildren (effective app)
open HayateFollow (Decoder)
open WhirMultiProof (Cache Collision)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1150000
set_option maxRecDepth 21000

abbrev Mark := Input ⊕ Digest
abbrev Event := Input ⊕ Input

def frames (x : Input) := (decodeAll x).getD []

def entry (xs : List Frame) (t : Frame) : List Mark :=
  if effective t then [.inl (encodeMany (xs ++ [t]))]
  else if t.kind = 7 then
    ((NativeExactCodec.read NativeByteCodec.digest t.message).map Sum.inr).toList
  else []

def scanRev : List Frame → List Mark
  | [] => []
  | t :: ts => scanRev ts ++ entry ts.reverse t

def scan (xs : List Frame) := scanRev xs.reverse

theorem snoc (xs : List Frame) (t : Frame) :
    scan (xs ++ [t]) = scan xs ++ entry xs t := by
  simp only [scan,List.reverse_append,List.reverse_singleton,List.singleton_append,
    scanRev,List.reverse_reverse]

theorem quiet (xs : List Frame) (t : Frame) (skip : effective t ≠ true) (kind : t.kind ≠ 7) :
    scan (xs ++ [t]) = scan xs := by simp [snoc,entry,skip,kind]

theorem drawn (xs : List Frame) (t : Frame) (draw : effective t = true) :
    scan (xs ++ [t]) = scan xs ++ [.inl (encodeMany (xs ++ [t]))] := by
  simp [snoc,entry,draw]

theorem closed (xs : List Frame) (label : Input) (d : Digest) :
    scan (xs ++ [⟨7,label,List.ofFn d⟩]) = scan xs ++ [.inr d] := by
  have ok : NativeExactCodec.read NativeByteCodec.digest (List.ofFn d) = some d := by
    simpa only [NativeByteCodec.digest_encode] using NativeExactCodec.read_encode NativeByteCodec.digest d
  rw [snoc,entry,ite_eq_right (by simp [effective]),ite_eq_left rfl,ok]
  rfl

def cost : List Mark → ℕ
  | [] => 0
  | .inl _ :: ts => cost ts
  | .inr _ :: ts => 1 + cost ts

theorem add (ts us : List Mark) : cost (ts ++ us) = cost ts + cost us := by
  induction ts with
  | nil => simp [cost]
  | cons t ts ih => cases t <;> simp [cost,ih,Nat.add_assoc]

def expand : (ts : List Mark) → Decoder (List Event) (cost ts)
  | [] => Decoder.pure []
  | .inl x :: ts => (expand ts).map (List.cons (.inl x))
  | .inr d :: ts => (Decoder.ask d).bind fun y => (expand ts).map (List.cons (.inr y))

inductive Pair (old : Cache) : Mark → Event → Prop where
  | same (x : Input) : Pair old (.inl x) (.inl x)
  | found {x : Input} {d : Digest} : old x = some d → Pair old (.inr d) (.inr x)

def Recorded (old : Cache) := List.Forall₂ (Pair old)

variable {old : Cache} {xs : List Mark} {ys : List Event}

theorem record (ok : Recorded old xs ys) {t : Mark} {v : Event} (h : Pair old t v) :
    Recorded old (xs ++ [t]) (ys ++ [v]) :=
  by
    induction ok with
    | nil => exact .cons h .nil
    | cons p _ ih => exact .cons p ih

theorem mapped {A B : Type} {n : ℕ} {p : Decoder A n} {a : A}
    (f : A → B) (h : p.read old = some a) : (p.map f).read old = some (f a) := by
  change (p.read old).map f = _
  rw [h]
  rfl

theorem restored (free : ¬ Collision old) (ok : Recorded old xs ys) :
    (expand xs).read old = some ys := by
  induction ok with
  | nil => rfl
  | cons h _ ih =>
    cases h with
    | same x => exact mapped _ ih
    | @found x d hit =>
      exact Decoder.run (x := Decoder.ask d) (f := fun y => (expand _).map (List.cons (.inr y)))
        (Decoder.issued free hit) (mapped _ ih)

/-- Requests made on a child stream without nested forks. -/
def localKeys (x : Input) := (scan (frames x)).filterMap Sum.getLeft?

def emit : Event → List Input
  | .inl x => [x]
  | .inr x => localKeys x

structure Page where
  parent : Input
  events : List Event
  active : Option Input

def Page.keys (p : Page) :=
  p.events.flatMap emit ++ (p.active.map localKeys).getD []

def isChild (x : Input) := (frames x)[1]?.map Frame.message = some app

def locate (x : Input) : Decoder (Input × Option Input) 1 :=
  if isChild x then (HayateAncestry.follow quote x).map (fun y => (y,some x))
  else (Decoder.pure (x,none)).widen (by decide)

def collect (p : Input × Option Input) : Decoder Page 4 :=
  let ts := scan (frames p.1)
  if h : cost ts ≤ 4 then
    ((expand ts).map (fun ys => (⟨p.1,ys,p.2⟩ : Page))).widen h
  else Decoder.stop 4

def read (x : Input) : Decoder Page 5 := (locate x).bind collect

variable {x y : Input} {o : Option Input} {d : Digest}

theorem collected (free : ¬ Collision old)
    (ok : Recorded old (scan (frames x)) ys) (fits : cost (scan (frames x)) ≤ 4) :
    (collect (x,o)).read old = some ⟨x,ys,o⟩ := by
  unfold collect
  dsimp only
  rw [dite_eq_left fits]
  exact mapped _ (restored free ok)

theorem parent (free : ¬ Collision old) (head : ¬ isChild x)
    (ok : Recorded old (scan (frames x)) ys) (fits : cost (scan (frames x)) ≤ 4) :
    (read x).read old = some ⟨x,ys,none⟩ := by
  apply Decoder.run (x := locate x) (f := collect) (a := (x,none))
  · rw [locate,ite_eq_right head]
    rfl
  exact collected free ok fits

theorem child (free : ¬ Collision old) (head : isChild y)
    (header : quote y = some d) (logged : old x = some d)
    (ok : Recorded old (scan (frames x)) ys) (fits : cost (scan (frames x)) ≤ 4) :
    (read y).read old = some ⟨x,ys,some y⟩ := by
  apply Decoder.run (x := locate y) (f := collect) (a := (x,some y))
  · rw [locate,ite_eq_left head]
    exact mapped _ (HayateAncestry.next _ header logged free)
  exact collected free ok fits

end
end FormalProof4FHE.HasteBoots.HayateHistory
