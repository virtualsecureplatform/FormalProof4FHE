module
public import FormalProof4FHE.HasteBoots.HayateGeometryReader
public import FormalProof4FHE.HasteBoots.HayatePackedFused
public import FormalProof4FHE.HasteBoots.HayatePrefixProduct
public import FormalProof4FHE.HasteBoots.HayatePackedExtraction

@[expose] public section
/-!
# Product readers parameterized by the PBS statement

Each role requires a public claim and its commitment header. Its
packed sources are generated here. The fixed-claim specialization
uses the same claim at all draws, including the handoff and outputs.
The adaptive version may recover information from the current page.
-/
namespace FormalProof4FHE.HasteBoots.HayatePackedReader

open HayateNative (Batch)
open HayateCircuit (Claim)
open HayateLocations (Version count keyCount)
open HayateNativeReader (Context)
open HayateGeometryReader (Main Key)
open HayateReadProducts (Maps Tables Final)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000

variable {k : ℕ} {v : Version} {A B : Type}

def gate (c : Claim k) (g : Fin k) : Maps (count .fused k) :=
  (HayatePackedContinuity.residual g (c.statement.gate g) (c.handoff g),
    HayatePackedFused.tables g (c.statement.gate g))

def sums (e : ℕ) (c : Claim k) : Final (count .prefixed k) k e :=
  (HayatePrefixProduct.tables c e,
    fun g => HayatePrefixProduct.finish g (c.statement.gate g) (c.handoff g))

def extract (c : Claim k) (g : Fin k) : Tables (keyCount k) 11 7 :=
  HayatePackedExtraction.tables g (c.handoff g) (c.outputs g)

def project (f : A → Claim k → B) (provide : Context (A × Claim k)) : Context B :=
  fun z l => (provide z l).map fun a => f a.1 a.2

def fixed (c : Claim k) (provide : Context A) : Context (A × Claim k) :=
  fun z l => (provide z l).map fun a => (a,c)

theorem supplied (f : A → Claim k → B) (provide : Context (A × Claim k)) (z l) (b : B) :
    project f provide z l = some b ↔ ∃ a, provide z l = some a ∧ f a.1 a.2 = b :=
  Option.map_eq_some_iff

theorem constant (f : A → Claim k → B) (c : Claim k) (provide : Context A) (z l) (b : B) :
    project f (fixed c provide) z l = some b ↔ ∃ a, provide z l = some a ∧ f a c = b := by
  simp only [project,fixed,Option.map_map,Function.comp_apply,Option.map_eq_some_iff]

abbrev FusedPlan (b : Batch) := Main .fused b.gates × Claim b.gates
abbrev PrefixPlan (b : Batch) := Main .prefixed b.gates × Claim b.gates
abbrev KeyPlan (v : Version) (b : Batch) := Key v b.gates × Claim b.gates
abbrev One16 := Main .fused 1 × Claim 1
abbrev One17 := Main .prefixed 1 × Claim 1
abbrev OneKey (v : Version) := Key v 1 × Claim 1

def fused (b : Batch) (provide : Context (FusedPlan b)) : Context (HayateGeometryReader.FusedPlan b) :=
  project (fun a c => (a,HayatePackedRotation.product .fused b.size,gate c)) provide

def prefixed (b : Batch) (provide : Context (PrefixPlan b)) :
    Context (HayateGeometryReader.PrefixPlan b) :=
  project (fun a c => (a,HayatePackedRotation.product .prefixed b.size,sums b.bits c)) provide

def keys (b : Batch) (provide : Context (KeyPlan v b)) : Context (HayateGeometryReader.KeyPlan v b) :=
  project (fun a c => (a,(fun g => HayatePackedSwitching.input g (c.handoff g)),
    HayatePackedSwitching.product v b.size,extract c)) provide

def one16 (provide : Context One16) : Context HayateGeometryReader.One16 :=
  project (k := 1) (fun a c => (a,HayatePackedRotation.product .fused (k := 0) (by decide),gate c 0)) provide

def one17 (provide : Context One17) : Context HayateGeometryReader.One17 :=
  project (k := 1) (fun a c => (a,HayatePackedRotation.product .prefixed (k := 0) (by decide),sums 0 c)) provide

def oneKey (provide : Context (OneKey v)) : Context (HayateGeometryReader.OneKey v) :=
  project (k := 1) (fun a c => (a,HayatePackedSwitching.input (0 : Fin 1) (c.handoff 0),
    HayatePackedSwitching.product v (k := 0) (by decide),extract c 0)) provide

end
end FormalProof4FHE.HasteBoots.HayatePackedReader
