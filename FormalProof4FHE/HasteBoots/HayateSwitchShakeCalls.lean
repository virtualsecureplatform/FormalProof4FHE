module
public import FormalProof4FHE.HasteBoots.HayateSwitchShakeArray
public import FormalProof4FHE.HasteBoots.HayateSwitchSparse

@[expose] public section
/-! The only contract of the SIMD primitive is on eight equal-length
messages. The call table rejects use outside that domain. The release
image has AVX-512F enabled, so the run-time probe is unreachable. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open InputIndexedOracle (Input Byte)
open NativeRootMessage (Digest)
open Wire

namespace Shake

structure Primitive where
  hash : Hash
  eight : List Input → List Digest
  valid : ∀ xs, xs.length = 8 → same xs = true → eight xs = xs.map hash

def ofBackend (api : Backend) : Primitive := ⟨api.hash,api.eight,fun xs n _ => api.lanes xs n⟩

def read (v : V) : Option Input :=
  match v with
  | .custom (.bytes x) => some x
  | _ => none

def collect (g : ℕ → V) := (List.finRange 8).mapM fun i => read (g i.val)

theorem collect_eq (f : ℕ → Input) : collect (bytes ∘ f) = some (tab f) := by
  change (List.finRange 8).mapM (fun i => pure (f i.val)) = some (tab f)
  rw [List.mapM_pure,tab,List.ofFn_eq_map]
  rfl

def rawArray (ds : List Digest) := lanes (raw ∘ atOr ds (fun _ => 0))

def simd (p : Primitive) (g : ℕ → V) : Option (V × List Input) := do
  let xs ← collect g
  if same xs then pure (rawArray (p.eight xs),xs) else none

theorem simd_eq (p : Primitive) (f : ℕ → Input) (h : same (tab f) = true) :
    simd p (bytes ∘ f) = some (rawArray ((tab f).map p.hash),tab f) := by
  simp [simd,collect_eq,h,p.valid _ (tab_len f) h]

theorem raw_eq (ds : List Digest) (n : ds.length = 8) :
    many (wrap (rawArray ds)) = some ds := by
  rw [rawArray,many_eq,tab_atOr _ _ n]

def vm (p : Primitive) : Machine Data (List Input) := ⟨Code.sexticGlobal,fun id args m =>
  match id,args with
  | 399,[.vector 8 g] => some (.iter 8 g 0,m)
  | 400,[.ptr k,cap] => do
    let .iter 8 g 0 := m.slots k | none
    let ok ← check g (wrap (cap.field 0))
    pure (.flag ok,m)
  | 401,[.vector 8 g] => do
    let (out,log) ← simd p g
    pure (out,{m with state := m.state ++ log})
  | 403,[cap] => do
    let (out,log) ← fallback p.hash (wrap (cap.field 0))
    pure (.custom (.outputs out),{m with state := m.state ++ log})
  | 404,[cap] => do
    let out ← many (wrap (cap.field 0))
    pure (.custom (.outputs out),m)
  | _,_ => none⟩

def args (f : ℕ → Input) := [lanes (bytes ∘ f)]

def run (p : Primitive) (f : ℕ → Input) :=
  Code.eval (vm p) Code.shakeEight 7 (args f) []

end Shake
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
