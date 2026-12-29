module
public import FormalProof4FHE.HasteBoots.HayateDriverMap
public import FormalProof4FHE.HasteBoots.HayateOracleSetup

@[expose] public section
/-!
# A finite list of verifier hash calls before the proof commands

The verifier uses its own oracle and clock. The list of inputs is
public. The results are retained in order, including repeated calls.
While preparing the setup the cursor is unchanged. Passing the list
to the continuation does not give it write access to the list.
-/
namespace FormalProof4FHE.HasteBoots.HayatePrefetch

open InputIndexedOracle (Input World block)
open NativeRootMessage (Digest)
open HayateCommands (Command Mode Driver program verifier)
open HayateFlow (Cursor)
open HayateReaderProgram (atStep)
open HayateXofReader (run)
open HayateByteDomain (bounded)
open HayateWire (contents)
open HayateOracleSetup (hash)
open HayateDigestLog (asked)
open HayateDriverMap (change mode)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1350000
set_option maxRecDepth 19000

abbrev Store (S : Type) := List Digest × S

def read (b : Input) : Digest := fun i => b[i.val]?.getD 0

theorem read_hash (w : World) (x : Input) :
    read (InputIndexedOracle.bytes w x 0 64) = hash w x := by
  funext i
  simp only [read,InputIndexedOracle.bytes,List.getElem?_ofFn,i.isLt,↓reduceDIte,
    Fin.eta,Option.getD_some,HayateOracleSetup.hash]

variable {S : Type} (xs : List Input) (d : List Digest → Driver S)

def driver : Driver (Store S) := fun i c z =>
  match xs[i]? with
  | some x =>
    if h : ¬ HayateDomains.challenge x then
      .hash x 64 h (fun b => (z.1 ++ [read b],z.2))
    else .reject
  | none => change (Prod.mk z.1) (d z.1 (i-xs.length) c z.2)

theorem after (ds : List Digest) (i : ℕ) (c : Cursor) (z : S) :
    driver xs d (xs.length+i) c (ds,z) = change (Prod.mk ds) (d ds i c z) := by
  simp only [driver,List.getElem?_eq_none (by omega : xs.length ≤ xs.length+i),Nat.add_sub_cancel_left]

variable (m : ℕ) (w : World) (c : Cursor) (z : S)

def start (c : Cursor) (z : S) : Option (Mode (Store S)) := some (.ready c ([],z))

abbrev here (i : ℕ) := run (verifier m (driver xs d)) w (start c z) i

structure Fits (m : ℕ) (xs : List Input) : Prop where
  size : ∀ x ∈ xs, x.length ≤ m
  plain : ∀ x ∈ xs, ¬ HayateDomains.challenge x

variable (ok : Fits m xs)
include ok

theorem before (ys rest : List Input) (e : xs = ys ++ rest) :
    here xs d m w c z ys.length = some (.ready c (ys.map (hash w),z)) := by
  induction ys using List.reverseRecOn generalizing rest with
  | nil => rfl
  | append_singleton ys x ih =>
    have h : xs = ys ++ x :: rest := by simpa only [List.append_assoc,List.singleton_append] using e
    have mem : x ∈ xs := by rw [h]; simp
    have entry : xs[ys.length]? = some x := by rw [h]; simp
    have size := ok.size x mem
    have exactRead : contents (bounded x size) = x := List.ofFn_get _
    rw [List.length_append,List.length_singleton]
    change (atStep (program m (driver xs d)) ys.length (here xs d m w c z ys.length)).execute w = _
    rw [ih _ h]
    simp only [atStep,program,driver,entry,ok.plain x mem,not_false_eq_true,↓reduceDIte,
      HayateCommands.command,HayateCommands.get,size,HayateReaderProgram.fixed,
      exactRead,Function.comp_apply,read_hash,List.map_append,List.map_singleton]

theorem ready : here xs d m w c z xs.length = some (.ready c (xs.map (hash w),z)) :=
  before xs d m w c z ok xs [] (List.append_nil _).symm

theorem receipt (i : ℕ) (x : Input) (mem : x ∈ xs) :
    asked (verifier m (driver xs d)) w (start c z) (xs.length+i) x (hash w x) := by
  obtain ⟨ys,rest,h⟩ := List.append_of_mem mem
  have hin : x ∈ xs := by rw [h]; simp
  have e : xs[ys.length]? = some x := by rw [h]; simp
  refine ⟨rfl,ys.length,?_,bounded x (ok.size x hin),?_,List.ofFn_get _⟩
  · rw [h,List.length_append,List.length_cons]; omega
  change (atStep (program m (driver xs d)) ys.length (here xs d m w c z ys.length)).ask = _
  rw [before xs d m w c z ok ys _ h]
  simp only [atStep,program,driver,e,ok.plain x hin,not_false_eq_true,↓reduceDIte,
    HayateCommands.command,HayateCommands.get,ok.size x hin,HayateReaderProgram.Step.ask]

theorem full (i : ℕ) :
    let ds := xs.map (hash w)
    here xs d m w c z (xs.length+i) =
      (run (verifier m (d ds)) w (some (.ready c z)) i).map (mode (Prod.mk ds)) :=
  HayateDriverMap.suffix _ _ _ _ (after xs d _) m w (some (.ready c z)) _
    (ready xs d m w c z ok) i

theorem requests (i : ℕ) :
    let ds := xs.map (hash w)
    (verifier m (driver xs d)).ask (xs.length+i) (here xs d m w c z (xs.length+i)) =
      (verifier m (d ds)).ask i (run (verifier m (d ds)) w (some (.ready c z)) i) :=
  HayateDriverMap.request _ _ _ _ (after xs d _) m w (some (.ready c z)) _
    (ready xs d m w c z ok) i

end
end FormalProof4FHE.HasteBoots.HayatePrefetch
