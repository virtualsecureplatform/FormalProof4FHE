module
public import FormalProof4FHE.HasteBoots.HayateJointErasure
public import FormalProof4FHE.HasteBoots.HayateJointPrediction
public import FormalProof4FHE.HasteBoots.HayateJointAdmit

@[expose] public section
/-! Public checks for the algebraic part of one verifier role.
Every lookup uses an explicit Merkle root, width and column offset.
This supports repeated physical rows, including distinct singleton groups. -/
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

open HayateGuide (Guide mapped)
open HayatePresentation (View)
open HayateStagePrefix (Size)
open HayateComponentPrefix (Group pair)
open HayateHalting (Fits)

variable {i : Fin 6} {a : Setup} {P : Type}

namespace Replay

open HayateSchedule (mainEarly fusedLate prefixLate keyEarly keyLate)
open HayatePackedPrefix (shared)
open HayateNative (accTrack KeyOut)

open HayateLocations (Version)
open HayatePackedCertificates (blind key)
open HayatePayload (Stream)

variable {k : ℕ} {goal : Statement k → Prop}


open HayateProfiles (Tape)
open HayateErasure (Same)
open HayateRepresentable (serial)
open HayateLoop (loop Tests)

open WhirMultiProof (Cache)
open NativeRootMessage (Digest)
open Wire (Bytes)
open Wire.Replay (SetupTail)
open HayateConsistency (seen)
open HayateSide (Memory)
open Verifier (Packet)
open Experiment (Table pcs outer)
open HayateRequests (Reader)
open Joint.Early (Preview)
variable {D χ B W : Type} [DecidableEq D] {dense : ℕ}

namespace Sheet

abbrev Address := Digest × (Σ w, Fin w)

def address (l : Layout r) (j : Fin r) : Address :=
  let z := l.index.symm j
  (l.root z.1,⟨l.width z.1,z.2⟩)

def cell (x : Address) (c : Cache) (i : Fin 6) (j : Col i) :=
  WhirMultiProof.baseValue (Wire.Backend.frozen x.2.1 c x.1 (stage i).N.log2 j.val x.2.2)

theorem same_row {l : Layout r} {u v : Fin r} (eq : address l u = address l v)
    (c : Cache) (i : Fin 6) (j : Col i) :
    l.source i c j u = l.source i c j v :=
  congrArg (fun z => cell z c i j) eq

def matchesAt (l : Layout r) (v : Role r d g j n X Y xs ys) (res : Result X Y j n) (e : Entry r) :=
  ∃ view : Lookup (v.registry res.x) e res.out.tree.point,
    (∀ h, address l (e.2.addr (view.pull h).slot) = address l ((v.registry res.x).addr h)) ∧
    (v.registry res.x).data.terminal view.values res.out

theorem located {l : Layout r} {v : Role r d g j n X Y xs ys} {res : Result X Y j n}
    {e : Entry r} (h : matchesAt l v res e) (c : Cache) (i : Fin 6) :
    v.located res (l.source i c) e := by
  obtain ⟨view,addr,term⟩ := h
  exact ⟨view,fun k => same_row (addr k) c i,term⟩

end Sheet

namespace Spec

structure Paper (s : Spec i k goal) where
  body : s.P
  layout : Layout s.r
  point : Joint.Point i
  values : Scales s.r Ext
  size : Size
  batch : size.Sparse (stage i).K.log2 s.r

variable {s : Spec i k goal}

namespace Paper
variable (p : s.Paper) (a : Setup) (raw : List HayateProfiles.Tape)

def input (y : Word i s.r) : s.Data :=
  ⟨p.body,⟨y,p.point,p.values⟩,p.size,p.batch⟩

def result := (s.run a (p.input 0)).run raw

def checked (c : Statement k) (page : Stream) :=
  let v := s.role p.body
  let z := p.result a raw
  (v.retry z.1 ∨ z.2.2 ∧ v.checks (pool a i 0) z.1 z.2.1 ∧
    Sheet.matchesAt p.layout v z.1 z.2.1) ∧ s.register p.body z.1 c page

theorem replay {c : Statement k} {page : Stream} (indep : s.independent)
    (h : p.checked a raw c page) (old : Cache) :
    let w := p.input (p.layout.source i old)
    let z := (s.run a w).run raw
    accepts (i := i) s.role a w z ∧ s.register w.body z.1 c page := by
  let y := p.layout.source i old
  have eq : (s.run a (p.input y)).run raw = p.result a raw :=
    (run_same indep a (p.input 0) y raw).symm
  change accepts (i := i) s.role a (p.input y) ((s.run a (p.input y)).run raw) ∧
    s.register p.body ((s.run a (p.input y)).run raw).1 c page
  rw [eq]
  refine ⟨?_,h.2⟩
  rcases h.1 with retry|⟨term,check,link⟩
  · exact .inl retry
  exact .inr ⟨term,((indep p.body).checks _ (pool a i y) _ _) ▸ check,
    Sheet.located link old i⟩

end Paper
end Spec
end Replay
end Circuit

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
