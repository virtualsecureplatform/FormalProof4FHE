module
public import FormalProof4FHE.HasteBoots.HayateJointRegistered

@[expose] public section
/-! Use one authenticated directory for the PCS seed, the
public rows and every announced header. Derive all three obligations
from that directory and its recorded hash calls. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open NativeFields HayateDesign
open Wire (Bytes)
open Wire.Replay (Names SetupTail Cursor)
open WhirTableSlots (Tables)
open Verifier (Sent)
open HayateConsistency (Log)
open HayateHistory (Page)
open HayatePayload (Stream)
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024

namespace Circuit.Replay
variable {D χ W : Type} {a : Setup} {i : Fin 6} {k dense t cap : ℕ}
    {goal : Statement k → Prop} {s : Spec i k goal}

namespace PacketAt

def sent (dense : ℕ) (u : Tables t) (cap : ℕ) : {i : Fin 6} → PacketAt a i → Prop
  | _,.main pf => Nonempty (Sent dense pf u cap)
  | _,.key pf => Nonempty (Sent dense pf u cap)

def route (pf : PacketAt a i) : Seed.Output := ⟨pf.target.fst,pf.target.snd.layout⟩

theorem issued {pf : PacketAt a i} {u : Tables t} (h : pf.sent dense u cap) :
    pf.raw.issued dense ∧
      ∃ ok : WhirTableSlots.Valid u cap, Seed.result u ok = pf.route := by
  cases pf with
  | key p =>
    obtain ⟨z⟩ := h
    exact ⟨⟨_,_,_,⟨z⟩⟩,_,z.assembled⟩
  | main p =>
    obtain ⟨z⟩ := h
    exact ⟨⟨_,_,_,⟨z⟩⟩,_,z.assembled⟩

theorem rows {pf : PacketAt a i} {p : s.Paper} (h : pf.target = p.target) :
    pf.route = ⟨s.r,p.layout⟩ :=
  congrArg (fun t : Output i => (⟨t.1,t.2.layout⟩ : Seed.Output)) h

end PacketAt

namespace Spec.Scanner
variable {u : Tables t} {v : s.Scanner a D} {p : s.Paper} {pf : PacketAt a i}
    {H : Wire.Hash} {enc : χ ↪ Bytes} {log : Log χ} {c : Statement k}

structure Registered (a : Setup) (H : Wire.Hash) (enc : χ ↪ Bytes) (log : Log χ)
    (c : Statement k) (dense : ℕ) (p : s.Paper) (pf : PacketAt a i)
    (u : Tables t) (cap : ℕ) : Prop where
  sent : pf.sent dense u cap
  target : pf.target = p.target
  fit : cap < 2^64
  valid : WhirTableSlots.Valid u cap
  check : Directory.resolve u valid fit H
  calls : logged enc log H (Directory.queries u valid fit H)
  keys : PublicRows.trusted a i u valid H enc log
    (PublicRows.assign (congrArg Sigma.fst
      (((PacketAt.issued sent).2.choose_spec).trans (PacketAt.rows target))) (s.pub c))

theorem Registered.assembled (r : Registered a H enc log c dense p pf u cap) :
    Seed.result u r.valid = ⟨s.r,p.layout⟩ :=
  (PacketAt.issued r.sent).2.choose_spec.trans (PacketAt.rows r.target)

theorem Registered.registration (r : Registered a H enc log c dense p pf u cap) :
    PublicRows.registration a i H enc log p.layout (s.pub c) :=
  ⟨t,cap,u,r.valid,r.fit,r.check,r.calls,_,r.keys,PublicRows.mark r.assembled _⟩

theorem Registered.visible (r : Registered a H enc log c dense p pf u cap)
    {b : Joint.Early.Header} (h : Joint.Early.Display b u) :
    Joint.Early.Recorded b enc log p.layout :=
  ⟨t,cap,u,r.valid,r.fit,H,r.check,r.calls,h,r.assembled⟩

def observed (v : s.Scanner a D) (ns : W → Fin s.schedule.length → D)
    (f : D → HayateProfiles.Tape) (z : W) (enc : χ ↪ Bytes)
    (log : Log χ) (u : Tables t) (p : s.Paper) :=
  ∀ j : Fin s.schedule.length, ∃ (page : Page) (b : s.Panel a),
    let past := ((List.ofFn (ns z)).map f).take j.val
    Journal.Written enc log (v.bytes (ns z j)) page ∧
    (page.keys.filterMap (Screen.index v.bytes)).drop v.offset =
      (List.ofFn (ns z)).take (j.val+1) ∧
    v.parse j page past = some b ∧ Joint.Early.Display b.header u ∧
    b.showData = fun y => s.render a (p.input y) past

theorem Registered.traced (r : Registered a H enc log c dense p pf u cap)
    {ns : W → Fin s.schedule.length → D} {f : D → HayateProfiles.Tape} {z : W}
    (h : v.observed ns f z enc log u p) : v.traced ns f z enc log p := by
  intro j
  obtain ⟨page,b,written,order,parsed,visible,form⟩ := h j
  exact ⟨page,b,written,order,parsed,r.visible visible,form⟩

end Spec.Scanner
end Circuit.Replay

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
