module
public import FormalProof4FHE.HasteBoots.HayateJointPool

@[expose] public section
/-! Check the packed terminals against the very same sparse request.
All uses of the row commitment are through the native tuple and
the requested linear functionals. -/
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

def Claims (d : ℕ) (e : Entry r) (u : Tuple r) :=
  ∀ i j, e.2.claims i j = e.2.values (Trace.rows (d := d) u) d i j

theorem matrix {f : Source r d n} {e : Entry r} {x : HayateMatrix.Point n} {v : V}
    (cert : Certificate f e.2 x v) {u : Tuple r}
    (base : HayateRouting.native d u) (ok : Claims d e u) :
    v = x.fold (f.table (HayateBase.rows d u)) := by
  funext l
  apply up.injective
  have eq : (fun i j => up (HayateBase.rows d u i j)) = Trace.rows (d := d) u :=
    funext fun _ => funext fun _ => base _ _
  rw [cert.value,f.eval,eq,(cert.links l).eval e.2 _ d ok,cert.weights]

structure Part (p : Pool (Tuple r)) (d : ℕ) (X : Type) (xs : List Bool) where
  play : Script X xs
  check : X → Prop
  linked : X → Entry r → Prop
  holds : X → Tuple r → Prop
  recover : ∀ {log : Log} {x : X}, Safe log → Runs log play x → check x →
    ∀ e, linked x e → ∀ u ∈ p.list, HayateRouting.native d u → Claims d e u → holds x u

namespace Part

variable (p : Pool (Tuple r))

def empty : Part p d Unit [] where
  play := .done ()
  check := fun _ => True
  linked := fun _ _ => True
  holds := fun _ _ => True
  recover := by intros; trivial

def products (a : HayateProducts.Proof r d n t g) :
    Part p d (HayateProducts.Result n) (HayateProducts.calls n) where
  play := a.play p
  check := a.check
  linked := fun res e => ∀ c j, Nonempty (Certificate (a.data.tables j) e.2
    ((res.rounds c).1.query nodes) (a.values c j))
  holds := fun _ => a.data.valid
  recover := by
    intro log res safe run pass e link u mem base ok
    refine a.recover p safe run pass mem ?_
    intro c j
    obtain ⟨cert⟩ := link c j
    exact matrix cert base ok

def zero [Fintype T] (s : HayatePacked.Shape J T) (a : HayateZero.Proof s n)
    (tables : J → Source r d (n+1)) (values : J → V) :
    Part p d (HayateZero.Result n) (List.replicate (n+2) false) where
  play := a.play p (fun u j => (tables j).table (HayateBase.rows d u))
  check := fun x => x.2 ∧ x.1.check s.arity s.coefficient s.indices values = true
  linked := fun x e => ∀ j, Nonempty (Certificate (tables j) e.2
    (x.1.query nodes) (values j))
  holds := fun _ u => HayateZero.holds s (fun j => (tables j).table (HayateBase.rows d u))
  recover := by
    intro log res safe run pass e link u mem base ok
    apply a.checked_sources p _ safe run pass.1 mem values pass.2
    intro j
    obtain ⟨cert⟩ := link j
    exact matrix cert base ok

def product (a : HayateNative.Product r d n) :
    Part p d (HayateZero.Result n) (List.replicate (n+2) false) :=
  zero p _ a.messages a.tables a.values

def equality (t : J → Track n) (f : ∀ j, Source r d (t j).vars) :
    Part p d (Fin n → V) (List.replicate n false) where
  play := HayateEquality.play p n t (fun u j => (f j).table (HayateBase.rows d u))
  check := fun _ => True
  linked := fun x e => ∀ j, Nonempty (Certificate (f j) e.2 ((t j).query x) 0)
  holds := fun _ u => ∀ j, (f j).table (HayateBase.rows d u) = 0
  recover := by
    intro log x safe run _ e link u mem base ok
    apply HayateEquality.recover p t _ safe run mem
    intro j
    obtain ⟨cert⟩ := link j
    exact (matrix cert base ok).symm

variable {p}

def thenDo (a : Part p d X xs) (b : X → Part p d Y ys) :
    Part p d (X × Y) (xs ++ ys) where
  play := a.play.bind fun x => (b x).play.map (Prod.mk x)
  check := fun z => a.check z.1 ∧ (b z.1).check z.2
  linked := fun z e => a.linked z.1 e ∧ (b z.1).linked z.2 e
  holds := fun z u => a.holds z.1 u ∧ (b z.1).holds z.2 u
  recover := by
    intro log res safe run pass e link u mem base ok
    obtain ⟨x,hx,rest⟩ := run.bind
    obtain ⟨y,hy,rfl⟩ := rest.map
    exact ⟨a.recover safe hx pass.1 e link.1 u mem base ok,
      (b x).recover safe hy pass.2 e link.2 u mem base ok⟩

def array (a : Fin n → Part p d X xs) :
    Part p d (Fin n → X) (HayateCollect.calls xs n) where
  play := HayateCollect.sequence n (fun i => (a i).play)
  check := fun z => ∀ i, (a i).check (z i)
  linked := fun z e => ∀ i, (a i).linked (z i) e
  holds := fun z u => ∀ i, (a i).holds (z i) u
  recover := by
    intro log res safe run pass e link u mem base ok i
    exact (a i).recover safe (HayateCollect.individual run i) (pass i)
      e (link i) u mem base ok

end Part
end Circuit

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
