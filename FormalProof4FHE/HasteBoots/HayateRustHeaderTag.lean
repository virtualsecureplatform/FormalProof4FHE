module
public import FormalProof4FHE.HasteBoots.HayateRustAdaptiveStop
public import FormalProof4FHE.HasteBoots.HayateRustScript
public import FormalProof4FHE.HasteBoots.HayateParentBytes

@[expose] public section
/-!
# Identifying the branch from the existing statement header
-/
namespace FormalProof4FHE.HasteBoots.HayateRustHeaderTag

open InputIndexedOracle (Input)
open NativePrefixCodec (usize)
open HayateParentBytes (readMain name rotation direct main_exact Primary gateCount)
open HayatePayload (Stream fields atSlot ordinal parent)
open HayateRustUnion (Index version gates)
open HayateLocations (Version)
open HayateByteDomain (D left)
open HayateRustSelector (Detector)
open HayateHistory (Page)
open WhirMultiProof (Cache)
open HayateRustFixedCalls (Labels)
open HayateRustScript (At)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024


def index (v : Version) (k : ℕ) : Index :=
  (decide (v = .prefixed),⟨(k-1) % 1024,Nat.mod_lt _ (by decide)⟩)

theorem protocol (v : Version) (k : ℕ) : version (index v k) = v := by cases v <;> rfl

theorem count {v : Version} {k : ℕ} (pos : 1 ≤ k) (small : k ≤ 1024) :
    gates (index v k) = k := by
  unfold gates index
  dsimp only
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- Read the version and the next unsigned integer. A malformed
prefix may use any default since it cannot carry a successful read. -/
def number (msg : Input) : ℕ :=
  ((usize.read msg).bind fun z => (usize.read z.2).map (fun y => y.1.val)).getD 0

theorem decoded (a k : ℕ) (h : k ≤ 1024) (xs : Input) :
    number (ordinal a ++ ordinal k ++ xs) = k := by
  rw [number,List.append_assoc,ordinal,ordinal,usize.read_encode]
  dsimp only [Option.bind_some]
  rw [usize.read_encode]
  exact Nat.mod_eq_of_lt (by omega)

abbrev one := name .fused 1
abbrev many := name .fused 2
abbrev prefixName := name .prefixed 1

def pick (xs : Stream) : Index :=
  match atSlot xs one 0 with
  | some _ => index .fused 1
  | none =>
    match atSlot xs many 0 with
    | some msg => index .fused (number msg)
    | none => index .prefixed (number ((atSlot xs prefixName 0).getD []))

def Clear (xs : Stream) (v : Version) (k : ℕ) :=
  (¬direct v k → fields one xs = []) ∧ (v = .prefixed → fields many xs = [])

variable {m : ℕ} {v : Version} {k : ℕ} {small : k ≤ 1024} {xs : Stream}

theorem actual (x : Primary v k) (h : readMain v k small xs = some x)
    (clear : Clear xs v k) : pick xs = index v k := by
  have msg := (main_exact v k small xs x).mp h
  by_cases single : direct v k
  · obtain ⟨rfl,rfl⟩ := single
    rw [pick,one,msg]
  have no : atSlot xs one 0 = none := by rw [atSlot,clear.1 single];rfl
  have value : number ((rotation v k small).encode x) = k := by
    unfold rotation
    change number ((ordinal _ ++ gateCount v k ++ ordinal 6) ++ _) = k
    rw [gateCount,ite_eq_right single,List.append_assoc]
    exact decoded _ k small _
  rw [pick,no]
  cases v
  · have eq : name .fused k = many := by rw [name,ite_eq_right single,ite_eq_left rfl];rfl
    rw [eq] at msg
    simp only [msg,value]
  have noneMany : atSlot xs many 0 = none := by rw [atSlot,clear.2 rfl];rfl
  have eq : name .prefixed k = prefixName := by rw [name,ite_eq_right single];rfl
  rw [eq] at msg
  simp only [msg,noneMany,Option.getD_some,value]

def tag (m : ℕ) : Detector (D m) Index :=
  fun x => (HayateHistory.read (left m x)).map (fun pg => pick (parent pg))

theorem labeled {db : Cache} {ds : List (D m)} {n : ℕ} {idx : Index}
    (size : n ≤ ds.length)
    (page : ∀ addr ∈ ds.map (left m), ∃ pg,
      (HayateHistory.read addr).read db = some pg ∧ pick (parent pg) = idx) :
    Labels (tag m) idx db ds n := by
  refine ⟨size,?_⟩
  intro x mem
  obtain ⟨pg,r,e⟩ := page _ (List.mem_map_of_mem mem)
  exact Option.map_eq_some_iff.mpr ⟨pg,r,e⟩
end
end FormalProof4FHE.HasteBoots.HayateRustHeaderTag
