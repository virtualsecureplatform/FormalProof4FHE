module
public import FormalProof4FHE.HasteBoots.HayateSwitchPrimeDispatch

@[expose] public section
/-! Read every output word from the actual mutable storage.
The scalar and packed paths implement the identical depth-first
integer transform, for every word list of the supported length. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

namespace Prime
open NativeFields (goldilocksModulus)
open NativeFieldRepresentation (GoldWord)
open NativeGoldSolinas (Word)
open Source.Code (Entry Path Total)

def loadWord (wide : Bool) (a : V) (k : ℕ) : Option Word :=
  if wide then
    (decodePack (a.select (lane (k-k%4)))).map fun v => v ⟨k%4,by omega⟩
  else decodeWord (a.select [k])

def collect (wide : Bool) (n : ℕ) (a : V) :=
  (List.range n).mapM (loadWord wide a)

theorem loadWord_eq (wide : Bool) (n : ℕ) (x : Row) (full : n%8 = 0)
    {k : ℕ} (lt : k < n) :
    loadWord wide ((Node.kind wide).mem n x) k = some (x k) := by
  cases wide
  · change decodeWord ((scalarBuffer n x).select [k]) = _
    rw [read1 lt,decode_word]
  · change (decodePack ((wideBuffer n x).select (lane (k-k%4)))).map
      (fun v => v ⟨k%4,by omega⟩) = _
    rw [read4 (by omega) full (by omega),decode_pack,Option.map_some]
    exact congrArg some (congrArg x (show k-k%4+k%4 = k by omega))

theorem collect_eq (wide : Bool) (n : ℕ) (x : Row) (full : n%8 = 0) :
    collect wide n ((Node.kind wide).mem n x) = some (window 0 n x) := by
  have aux (ks : List ℕ) (h : ∀ i ∈ ks, i < n) :
      ks.mapM (loadWord wide ((Node.kind wide).mem n x)) = some (ks.map x) := by
    induction ks with
    | nil => rfl
    | cons k ks ih =>
      rw [List.mapM_cons,loadWord_eq wide n x full (h k (by simp)),ih
        (fun i hi => h i (List.mem_cons_of_mem k hi))]
      rfl
  simpa [window,collect] using aux (List.range n) (fun _ hi => List.mem_range.mp hi)

def root (d : ℕ) (w : Word) : Node := ⟨d,0,0,0,NativeGoldNtt.twiddles d w⟩

theorem root_valid (d : ℕ) (w : Word) (lo : 5 ≤ d) (hi : d ≤ 19) :
    (root d w).Valid := by
  refine ⟨lo,hi,by change 0 < 2^0; decide,rfl,?_,NativeGoldNtt.twiddles_length ..⟩
  simp [Node.cap,Node.n,root]

def withTable (wide : Bool) (d : ℕ) (tw xs : List Word) : Option (List Word) := do
  let s : Node := ⟨d,0,0,0,tw⟩
  let (_,v) ← Plan.run wide (Plan.args s) (s.buffer (wordAt xs) wide)
  collect wide s.n v

def forward (wide : Bool) (d : ℕ) (w : Word) (xs : List Word) :=
  withTable wide d (NativeGoldNtt.twiddles d w) xs

theorem forward_eq (wide : Bool) (d : ℕ) (w : Word) (xs : List Word)
    (lo : 5 ≤ d) (hi : d ≤ 19) (len : xs.length = 2^d) :
    forward wide d w xs = some
      (NativeGoldNtt.depthFirst d 0 0 (NativeGoldNtt.twiddles d w) xs) := by
  let s : Node := ⟨d,0,0,0,NativeGoldNtt.twiddles d w⟩
  have h : s.Valid := root_valid d w lo hi
  have e : s.data (wordAt xs) = xs := by
    change window 0 (2^d) _ = _
    rw [← len,window_words]
  rw [forward,withTable,Plan.run_eq s _ wide h rfl rfl,Option.bind_eq_bind,Option.bind_some]
  change collect wide s.cap ((Node.kind wide).mem s.cap (s.depthRow (wordAt xs))) = _
  rw [collect_eq _ _ _ (s.full h),Node.depthRow,e]
  exact congrArg some (window_patch (NativeGoldNtt.depthFirst_length _ _ _ _ _ len))

theorem feature_independent (d : ℕ) (w : Word) (xs : List Word)
    (lo : 5 ≤ d) (hi : d ≤ 19) (len : xs.length = 2^d) :
    forward true d w xs = forward false d w xs := by
  rw [forward_eq _ _ _ _ lo hi len,forward_eq _ _ _ _ lo hi len]

end Prime
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
