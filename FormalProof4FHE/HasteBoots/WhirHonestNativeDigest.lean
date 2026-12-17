module
public import FormalProof4FHE.HasteBoots.WhirHonestRootProgram
public import FormalProof4FHE.HasteBoots.WhirFirstCache
public import FormalProof4FHE.HasteBoots.WhirPrefixCongruence

@[expose] public section
/-! Bound collisions among a finite list of descriptors, whose tree roots are
computed on the very same oracle. No independence of the root inputs is required. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeDigest
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open OracleProgram (Program run bind)
open WhirHonestRootProgram (program hash computed)
open WhirSharedMachine (shared history seen exposed)
open WhirHonestTree (digest root)
open WhirMerkleCache (cache cache_eq)
noncomputable section

structure Request where
  draw : Program Digest
  input : World → Input
  price : ∀ w, (run draw (shared w)).run.2.length ≤ 2^20
  present : ∀ w, (run draw (shared w)).run.2.any (exposed (input w)) = true

def commit {A : Type} (encode : ℕ → A → Input) (data : ℕ → A) (d : ℕ)
    (small : d ≤ 19) (label : Digest → Input) : Request where
  draw := bind (program encode data d) (fun r => hash (label r))
  input w := label (root w encode data d)
  price w := by
    rw [OracleProgram.run_bind,ObservationReplay.run_bind]
    change (_ ++ [_]).length ≤ _
    rw [List.length_append,(computed w encode data d).2]
    have h : 2^(d+1) ≤ (2:ℕ)^20 := Nat.pow_le_pow_right (by decide) (by omega)
    simp only [List.length_cons,List.length_nil]
    omega
  present w := by
    rw [OracleProgram.run_bind,ObservationReplay.run_bind]
    simp only [List.any_append,Bool.or_eq_true]
    right
    rw [(computed w encode data d).1]
    change [Observation.hash _ (List.ofFn (digest w _))].any _ = true
    simp [exposed]

def collect : List Request → Program Unit
  | [] => .pure ()
  | r :: rs => bind r.draw fun _ => collect rs

theorem cost (w : World) (rs : List Request) :
    (run (collect rs) (shared w)).run.2.length ≤ rs.length * 2^20 := by
  induction rs with
  | nil => exact le_rfl
  | cons r rs ih =>
    rw [collect,OracleProgram.run_bind,ObservationReplay.run_bind,List.length_cons,Nat.succ_mul]
    simpa only [List.length_append,Nat.add_comm] using Nat.add_le_add (r.price w) ih

theorem covers (w : World) (rs : List Request) (r : Request) (hr : r ∈ rs) :
    (run (collect rs) (shared w)).run.2.any (exposed (r.input w)) = true := by
  induction rs with
  | nil => contradiction
  | cons a rs ih =>
    rw [collect,OracleProgram.run_bind,ObservationReplay.run_bind]
    simp only [List.any_append,Bool.or_eq_true]
    rcases List.mem_cons.mp hr with rfl|mem
    · exact Or.inl (r.present w)
    · exact Or.inr (ih mem)

def inputs (rs : List Request) (w : World) := {x | ∃ r ∈ rs, r.input w = x}

theorem failure (rs : List Request) (size : rs.length ≤ 64) :
    law {w | ¬ Set.InjOn (digest w) (inputs rs w)} ≤ WhirSeedOrder.risk (2^26) := by
  apply le_trans _ (WhirFirstCache.collision OracleProgramMachine.step (collect rs) (2^26))
  apply measure_mono
  intro w bad
  have found (x : Input) (hx : x ∈ inputs rs w) :
      cache OracleProgramMachine.step (collect rs) (2^26) w x = some (digest w x) := by
    refine (cache_eq ..).mpr ⟨?_,rfl⟩
    obtain ⟨r,hr,rfl⟩ := hx
    have len : (run (collect rs) (shared w)).run.2.length ≤ 2^26 :=
      (cost w rs).trans (Nat.mul_le_mul_right _ size)
    rw [seen,history,OracleProgramMachine.take_run,
      (WhirPrefixCongruence.prefix_data (collect rs) (shared w) _).1,List.take_of_length_le len]
    exact covers w rs r hr
  by_contra no
  apply bad
  intro x hx y hy eq
  by_contra ne
  exact no ⟨x,y,digest w y,ne,(found x hx).trans (congrArg some eq),found y hy⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeDigest
