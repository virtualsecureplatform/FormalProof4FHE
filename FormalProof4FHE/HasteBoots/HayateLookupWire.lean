module
public import FormalProof4FHE.HasteBoots.HayateLookupRequests
public import FormalProof4FHE.HasteBoots.HayateDeferredBytes

@[expose] public section
/-!
# Native tuple request and affine column bytes

Each request serializes the logical length, an ordered vector of
tuples, one repetition, and the source slots. The affine override
for rotation is a separate vector with one option per request.
-/
namespace FormalProof4FHE.HasteBoots.HayateLookupWire

open WhirMultiProof (Raw baseValue)
open HayateRadix (p)
open HayateBase (up)
open HayateGoldSix (K)
open HayateCandidates (Row)
open HayateLookupTables (Table lo hi guard first middle last raw)
open HayateMultiplicity (Request Plan)
open HayateBundles (Tuple)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

variable {s j r : ℕ} {I : Type}
open HayateLookupRequests (Sources Spec plan main key digit flag Affine)
open InputIndexedOracle (Input)
open HayateHistory (Page)
open HayateProfiles (Tape)
open HayatePayload (Stream parent child ordinal atSlot fields get found)
open NativePrefixCodec (Codec fixed product vector usize)
open WhirProofBytes (word Vec)
open NativeUsizeMessage (Usize)
open WhirEnvelope (optional)
open NativeRootMessage (Digest)
open NativeByteCodec (digest)

def pack {A : Type} {n : ℕ} (f : Fin n → A) (h : n < 2^64) : Vec A :=
  ⟨List.ofFn f,by simpa only [List.length_ofFn]⟩

def index (n : ℕ) : Usize := ⟨n % 2^64,Nat.mod_lt _ (by decide)⟩

theorem index_of_lt {n : ℕ} (hn : n < 2^64) : (index n).val = n := Nat.mod_eq_of_lt hn

theorem small (t : Table) : t.degree+1 < 2^64 ∧ t.entries < 2^64 := by
  have := t.columns
  have := t.bound
  omega

abbrev Config := Usize × Vec (Vec Raw) × Usize
abbrev Record := Config × Vec Usize
abbrev Linear := Raw × Vec (Raw × Usize)
abbrev Backend := Config × Usize × Digest × Vec (Digest × Digest)

def config : Codec Config := product usize (product (vector (vector word)) usize)
def record : Codec Record := product config (vector usize)
def linear : Codec Linear := product word (vector (product word usize))
def backend : Codec Backend :=
  product config (product usize (product digest (vector (product digest digest))))

def describe (n : ℕ) (t : Table) : Config :=
  (index n,pack (fun i => pack (t.words i) (small t).1) (small t).2,index 1)

def route (n : ℕ) (t : Spec s) : Record :=
  (describe n t.table,pack (fun i => index (t.slots i).val) (small t.table).1)

def transform (v : Affine s) : Linear :=
  (v.constant,⟨v.terms.map fun a => (a.1,index a.2.val),by
    rw [List.length_map]
    exact v.fits⟩)

variable (spec : Fin j → Spec s) (h : j < 2^64)

def requests (n : ℕ) := (fixed record j h).encode fun i => route n (spec i)

def affine := (fixed (optional linear) j h).encode fun i => (spec i).linear.map transform

theorem request_at (n slot : ℕ) (z : Page) :
    atSlot (parent z) "canonical mult-gkr extension lookups v1" slot = some (requests spec h n) ↔
      get (parent z) "canonical mult-gkr extension lookups v1" slot (fixed record j h) id =
        some (fun i => route n (spec i)) := by
  simp only [found,id_eq,exists_eq_right,requests]

theorem affine_at (z : Page) :
    atSlot (parent z) "canonical mult-gkr virtual linear v1" 0 = some (affine spec h) ↔
      get (parent z) "canonical mult-gkr virtual linear v1" 0 (fixed (optional linear) j h) id =
        some (fun i => (spec i).linear.map transform) := by
  simp only [found,id_eq,exists_eq_right,affine]

theorem rows (t : Table) (n : ℕ) (i : Fin t.entries) :
    (describe n t).2.1.val[i.val]? = some (pack (t.words i) (small t).1) := by
  simp [describe,pack,i.isLt]

theorem slots (t : Spec s) (n : ℕ) (i : Fin (t.table.degree+1)) :
    (route n t).2.val[i.val]? = some (index (t.slots i).val) := by
  simp only [route,pack,List.getElem?_ofFn,i.isLt,↓reduceDIte,Fin.eta]

theorem lengths (t : Spec s) (n : ℕ) (hn : n < 2^64) :
    (route n t).1.1.val = n ∧ (route n t).1.2.1.val.length = t.table.entries ∧
    (route n t).1.2.2.val = 1 ∧ (route n t).2.val.length = t.table.degree+1 := by
  exact ⟨index_of_lt hn,List.length_ofFn,rfl,List.length_ofFn⟩

end
end FormalProof4FHE.HasteBoots.HayateLookupWire
