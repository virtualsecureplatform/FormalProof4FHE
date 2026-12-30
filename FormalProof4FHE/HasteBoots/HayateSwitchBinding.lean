module
public import FormalProof4FHE.HasteBoots.HayateSwitchWire

@[expose] public section
/-! Public weight binding for direct and chunked absorption. All collision conditions concern only the two evaluated traces. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

namespace Wire
open InputIndexedOracle (Input Byte)
open NativeRootMessage (Digest payload)
open NativeTranscript (utf8)
open TranscriptFrame (littleEndian sized)
open WhirMultiProof (Raw Cache raw raw_inj raw_len array array_len array_inj)

def blocks (xs : List Sextic) := Blocks.serial block 0 255 xs

theorem blocks_inj : Function.Injective blocks := by
  have restore (u v : List (List Sextic)) (offset : ℕ)
      (eq : (u.mapIdx fun j t => block (offset+j) t) =
        (v.mapIdx fun j t => block (offset+j) t)) : u = v := by
    induction u generalizing v offset with
    | nil => cases v <;> simp_all
    | cons a u ih =>
      cases v with
      | nil => simp at eq
      | cons b v =>
        simp only [List.mapIdx_cons,List.cons.injEq] at eq
        have same := block_inj _ _ eq.1
        have tail := ih v (offset+1) (by simpa only [add_assoc,add_comm 1] using eq.2)
        rw [same,tail]
  intro xs ys h
  simpa only [Blocks.flatten] using congrArg List.flatten
    (restore (Blocks.chunks 255 xs) (Blocks.chunks 255 ys) 0 h)

def vector (H : Hash) (xs : List Sextic) :=
  header xs.length ++ payload ((blocks xs).map H)


inductive Mode where
  | direct
  | chunked
  deriving DecidableEq

structure Prepared where
  values : List Sextic
  digest : Option Digest

def prepare (H : Hash) (m : Mode) (xs : List Sextic) : Prepared :=
  ⟨xs,match m with
    | .direct => none
    | .chunked => some (H (vector H xs))⟩

def parallel (H : Hash) (eight : List Input → List Digest) (xs : List Sextic) : Prepared :=
  ⟨xs,some (H (header xs.length ++ payload (Blocks.parallel block H eight 0 255 xs)))⟩

theorem prepare_eq (H : Hash) (eight : List Input → List Digest)
    (lanes : ∀ xs, xs.length = 8 → eight xs = xs.map H) (xs : List Sextic) :
    parallel H eight xs = prepare H .chunked xs := by
  rw [parallel,Blocks.parallel_serial block H eight lanes]
  rfl

def Prepared.absorb (s : Digest) (p : Prepared) :=
  match p.digest with
  | none => chain s 1 (fields p.values)
  | some h => chain s 13 (List.ofFn h)

def absorb (H : Hash) (s : Digest) (m : Mode) (xs : List Sextic) :=
  (prepare H m xs).absorb s

def trace (H : Hash) (s : Digest) (m : Mode) (xs : List Sextic) : List Input :=
  absorb H s m xs :: match m with
    | .direct => []
    | .chunked => vector H xs :: blocks xs

def Clash (H : Hash) (xs : List Input) :=
  ∃ x ∈ xs, ∃ y ∈ xs, x ≠ y ∧ H x = H y

theorem no_clash {H : Hash} {xs : List Input} (safe : ¬Clash H xs) {x y : Input}
    (hx : x ∈ xs) (hy : y ∈ xs) (eq : H x = H y) : x = y :=
  Classical.byContradiction fun ne => safe ⟨x,hx,y,hy,ne,eq⟩

theorem list_inj {H : Hash} {ts : List Input} (safe : ¬Clash H ts)
    {xs ys : List Input} (hx : xs ⊆ ts) (hy : ys ⊆ ts) (eq : xs.map H = ys.map H) :
    xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using eq.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at eq
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at eq
      exact congrArg₂ List.cons
        (no_clash safe (hx List.mem_cons_self) (hy List.mem_cons_self) eq.1)
        (ih (fun _ h => hx (List.mem_cons_of_mem _ h))
          (fun _ h => hy (List.mem_cons_of_mem _ h)) eq.2)

theorem vector_inj {H : Hash} {ts : List Input} (safe : ¬Clash H ts)
    {xs ys : List Sextic} (hx : blocks xs ⊆ ts) (hy : blocks ys ⊆ ts)
    (eq : vector H xs = vector H ys) : xs = ys := by
  have tail := (List.append_inj eq (by simp [header,TranscriptFrame.littleEndian_length])).2
  exact blocks_inj (list_inj safe hx hy (NativeRootMessage.payload_injective tail))

theorem binding (H : Hash) (s t : Digest) (m n : Mode) (xs ys : List Sextic)
    (safe : ¬Clash H (trace H s m xs ++ trace H t n ys))
    (eq : H (absorb H s m xs) = H (absorb H t n ys)) :
    s = t ∧ m = n ∧ xs = ys := by
  have same := no_clash safe (x := absorb H s m xs) (y := absorb H t n ys)
    (by simp [trace]) (by simp [trace]) eq
  cases m <;> cases n
  · obtain ⟨st,_,h⟩ := chain_inj same
    exact ⟨st,rfl,fields_inj h⟩
  · exact False.elim ((by decide : (1 : Byte) ≠ 13) (chain_inj same).2.1)
  · exact False.elim ((by decide : (13 : Byte) ≠ 1) (chain_inj same).2.1)
  obtain ⟨st,_,h⟩ := chain_inj same
  have hv := no_clash safe (x := vector H xs) (y := vector H ys)
    (by simp [trace]) (by simp [trace]) (List.ofFn_injective h)
  exact ⟨st,rfl,vector_inj safe (fun _ hx => by simp [trace,hx])
    (fun _ hy => by simp [trace,hy]) hv⟩

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
