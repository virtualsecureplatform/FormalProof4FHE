module
public import FormalProof4FHE.HasteBoots.HayateRolePrefix
public import FormalProof4FHE.HasteBoots.HayateCertified

@[expose] public section
/-!
# From transcript data to a quantum replay reader

The fixed parser can use the current request and oracle entries
outside its slot. It returns phase data, with no supplied exceptional
predicate. A reader with the required rates is constructed here.
Finding a completion is a device for bounding the event. The public
extractor does not search for one.
-/
namespace FormalProof4FHE.HasteBoots.HayateDecoding

open HayatePresentation (View)
open HayateProfiles (Tape)
open InputIndexedOracle (Input)
open HayateReader (Reader)
open HayateChecks (Test)
open HayateScript (Script)
open HayateVerifier (wide)
open HayateRolePrefix (Seen)
open HayateExecution (bill Replay)
open HayateOrder (Transcript)
open HayateRole (Role)
open HayateCircuit (Reading Claim)
open HayateCertified (Certificate)
open HayateAddress (Leaf)
open Quantum
open scoped Classical
noncomputable section
set_option maxHeartbeats 1050000
set_option maxRecDepth 20000

variable {P A D X Y : Type} {bs xs ys : List Bool} {play : P → Script A bs}
    (u : View play)

abbrev Parser (D : Type) := Fin bs.length → (D → Tape) → Input → Option u.Data

def represents (i : Fin bs.length) (value : Option u.Data) (a : P × List Tape) :=
  a.2.length = i.val ∧ ∃ label, value = some label ∧ u.shows a.1 a.2 label

def read (i : Fin bs.length) (value : Option u.Data) : Test :=
  if h : ∃ a, represents u i value a then
    (play h.choose.1).current h.choose.2
  else .skip

theorem narrow (i : Fin bs.length) (hi : i ∉ wide bs) (value : Option u.Data) :
    HayateCosts.light (read u i value).bad := by
  unfold read
  split
  · next h =>
    apply Script.current_light
    rw [h.choose_spec.1,List.getElem?_eq_getElem i.isLt]
    simp [wide] at hi
    exact congrArg some hi
  change HayateTape.fraction (fun _ : Tape => False) ≤ 1/(2:ℝ)^294
  simp only [HayateTape.fraction,HayateFiatShamir.rate,Finset.filter_false,Finset.card_empty,
    Nat.cast_zero,zero_div]
  positivity

theorem determined (i : Fin bs.length) (value : Option u.Data) (a : P × List Tape)
    (ok : represents u i value a) :
    (read u i value).bad = ((play a.1).current a.2).bad := by
  have somePath : ∃ b, represents u i value b := ⟨a,ok⟩
  rw [read,dite_eq_left somePath]
  obtain ⟨l,x,h,hx⟩ := somePath.choose_spec
  obtain ⟨m,y,h',hy⟩ := ok
  rw [h'] at h
  obtain rfl := Option.some.inj h
  exact u.fixed _ _ _ _ _ (l.trans_lt i.isLt) (m.trans_lt i.isLt) hx hy

def reader (decode : Parser u D) : Reader D bs where
  read i f z := read u i (decode i f z)
  narrow i hi _ _ := narrow u i hi _

variable {W : QReg → Type} {k r d g j n : ℕ} {goal : Claim k → Prop}
    {v : P → Role r d g j n bs X Y xs ys} {reading : Reading v goal}

structure Submission (D : Type) (W : QReg → Type) (s : Seen v) where
  submit : (D → Tape) → Leaf W → P
  parse : Parser s D

namespace Submission
variable {s : Seen v} (a : Submission D W s) (bytes : D → Input)
    (t : Transcript D W (bill v)) (f : D → Tape) (l : Leaf W)

def replay : Replay D W v := ⟨a.submit,reader s a.parse⟩

def displayed := ∀ i, ∃ label,
  a.parse i (t.schedule.frozen i f) (bytes (t.query i f l)) = some label ∧
  s.shows (a.submit f l) ((t.schedule.raw f l).take i.val) label

theorem covered (h : a.displayed bytes t f l) : a.replay.covered bytes t f l := by
  intro i y bad
  have ok : represents s i (a.parse i (t.schedule.frozen i f) (bytes (t.query i f l)))
      (a.submit f l,(t.schedule.raw f l).take i.val) :=
    ⟨by simp only [List.length_take,t.schedule.length,min_eq_left i.isLt.le],h i⟩
  exact (congrFun (determined s i _ _ ok) y).mpr bad

variable (cert : Certificate reading) (c : Claim k)

def checked :=
  let x := a.submit f l
  let y := t.schedule.output a.replay.program f l
  a.displayed bytes t f l ∧ (v x).accepts y ∧ (v x).linked y ∧ cert.verified x y c

theorem complete (ok : a.checked bytes t f l cert c) :
    cert.complete a.replay bytes t f l c :=
  ⟨a.covered bytes t f l ok.1,ok.2⟩

end Submission
end
end FormalProof4FHE.HasteBoots.HayateDecoding
