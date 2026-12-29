module
public import FormalProof4FHE.HasteBoots.HayateProducts

@[expose] public section
/-!
# Verifier components that share one candidate and opening

Each component specifies its replay, terminal check, public
correspondence to the deferred opening, and the relation recovered
for any candidate satisfying that opening. Components compose in
sequence, with the second transcript allowed to use the first result.
-/
namespace FormalProof4FHE.HasteBoots.HayateComponent

open HayateBundles (Tuple)
open HayateSparse (Trace)
open HayateCubic (Pool)
open HayateStage (Stage)
open HayateScript HayateChecks
open HayateAtomic (V)
open HayatePacked (nodes Shape)
open HayateMatrix (Source Certificate)
open scoped Classical
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {r d t n g : ℕ} {bs xs ys : List Bool} {X Y J T : Type}

def consistent (stage : Stage d r bs) (u : Tuple r) :=
  ∀ i j, stage.batch.req.claims i j =
    stage.batch.req.values (Trace.rows (d := d) u) d i j

structure Component (p : Pool (Tuple r)) (d : ℕ) (bs : List Bool)
    (X : Type) (xs : List Bool) where
  play : Script X xs
  check : X → Prop
  linked : X → Stage d r bs → Prop
  holds : X → Tuple r → Prop
  recover : ∀ {log : Log} {x : X}, Safe log → Runs log play x → check x →
    ∀ stage, stage.code.list stage.ys = p.list → HayateBase.overBase stage.code stage.ys →
    linked x stage → ∀ u ∈ p.list, consistent stage u → holds x u

namespace Component

variable (p : Pool (Tuple r))

def empty : Component p d bs Unit [] where
  play := .done ()
  check := fun _ => True
  linked := fun _ _ => True
  holds := fun _ _ => True
  recover := by intros; trivial

def products (a : HayateProducts.Proof r d n t g) :
    Component p d bs (HayateProducts.Result n) (HayateProducts.calls n) where
  play := a.play p
  check := a.check
  linked := a.linked
  holds := fun _ => a.data.valid
  recover := by
    intro log res safe run pass stage same base link u mem claims
    exact a.of_stage p safe run pass stage same base link mem claims

def zero [Fintype T] (s : Shape J T) (a : HayateZero.Proof s n)
    (tables : J → Source r d (n+1)) (values : J → V) :
    Component p d bs (HayateZero.Result n) (List.replicate (n+2) false) where
  play := a.play p (fun u j => (tables j).table (HayateBase.rows d u))
  check := fun x => x.2 ∧ x.1.check s.arity s.coefficient s.indices values = true
  linked := fun x stage => ∀ j, Nonempty (Certificate (tables j) stage.batch.req
    (x.1.query nodes) (values j))
  holds := fun _ u => HayateZero.holds s (fun j => (tables j).table (HayateBase.rows d u))
  recover := by
    intro log res safe run pass stage same base link u mem claims
    apply a.checked_sources p _ safe run pass.1 mem values pass.2
    intro j
    obtain ⟨cert⟩ := link j
    exact HayateMatrix.recover cert base (same.symm ▸ mem) claims

variable {p}

def thenDo (a : Component p d bs X xs) (b : X → Component p d bs Y ys) :
    Component p d bs (X × Y) (xs ++ ys) where
  play := a.play.bind fun x => (b x).play.map (Prod.mk x)
  check := fun z => a.check z.1 ∧ (b z.1).check z.2
  linked := fun z stage => a.linked z.1 stage ∧ (b z.1).linked z.2 stage
  holds := fun z u => a.holds z.1 u ∧ (b z.1).holds z.2 u
  recover := by
    intro log res safe run pass stage same base link u mem claims
    obtain ⟨x,hx,rest⟩ := run.bind
    obtain ⟨y,hy,rfl⟩ := rest.map
    exact ⟨a.recover safe hx pass.1 stage same base link.1 u mem claims,
      (b x).recover safe hy pass.2 stage same base link.2 u mem claims⟩

def array (a : Fin n → Component p d bs X xs) :
    Component p d bs (Fin n → X) (HayateCollect.calls xs n) where
  play := HayateCollect.sequence n (fun i => (a i).play)
  check := fun z => ∀ i, (a i).check (z i)
  linked := fun z stage => ∀ i, (a i).linked (z i) stage
  holds := fun z u => ∀ i, (a i).holds (z i) u
  recover := by
    intro log res safe run pass stage same base link u mem claims i
    exact (a i).recover safe (HayateCollect.individual run i) (pass i)
      stage same base (link i) u mem claims

end Component
end
end FormalProof4FHE.HasteBoots.HayateComponent
