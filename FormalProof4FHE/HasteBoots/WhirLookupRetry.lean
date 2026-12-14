module
public import FormalProof4FHE.HasteBoots.WhirLookupWeights
public import FormalProof4FHE.HasteBoots.WhirDeltaParent
import all Init.Data.String.Defs

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirLookupRetry
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirPriorScalars (View Request scan readOne)
open WhirSharedMachine (shared)
open WhirRowReplay (stride)
open WhirLookupWeights (Table accepts group)
open WhirForkExecution (Check Passed next sampled returned)
open WhirGateLoop (receipt record stride_pos)
noncomputable section

def label : Bool → Input
  | true => utf8 "extension tuple hash challenge"
  | false => utf8 "extension tuple reciprocal challenge"

abbrev width (xs : Input) := xs.length + xs.length
def plan (xs : Input) : Fin (width xs) → Request :=
  Fin.append (fun i => ⟨label true,i.val⟩) (fun i => ⟨label false,i.val⟩)

def index {n : ℕ} (b : Bool) (i : Fin n) : Fin (n+n) :=
  if b then i.castAdd n else Fin.natAdd n i

theorem position (xs : Input) (b : Bool) (i : Fin xs.length) :
    plan xs (index b i) = ⟨label b,i.val⟩ := by
  cases b
  · exact Fin.append_right (fun j : Fin xs.length => Request.mk (label true) j.val) (fun j : Fin xs.length => Request.mk (label false) j.val) i
  · exact Fin.append_left (fun j : Fin xs.length => Request.mk (label true) j.val) (fun j : Fin xs.length => Request.mk (label false) j.val) i

abbrev Tape := Bool → ℕ → K
def tape (xs : Input) (v : View (width xs)) : Tape :=
  fun b pos => if h : pos < xs.length then v (index b ⟨pos,h⟩) else 0

variable (pr : Digest) {w : World} {log : List Observation}
theorem coordinate {n : ℕ} (f : ℕ) (xs : Input) (p : Fin n → Request) (u : World) (i : Fin n) :
    (scan pr f xs p u).run.1 i = (readOne pr f xs (p i) u).run.1 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact ih (Fin.tail p) i

def replay (xs : Input) (u : World) (f : ℕ) := tape xs (scan pr f xs (plan xs) u).run.1

theorem recovered {pre post xs : Input} {z : K} {b : Bool}
    (done : WhirGamma.completed pr (label b) pre post z (shared w) log) (top : post <+: xs) :
    ∃ N, ∀ f ≥ N, replay pr xs w f b pre.length = z := by
  obtain ⟨len,_,M,st,eq,hz,_⟩ := record done rfl top
  have lt : pre.length < xs.length := lt_of_lt_of_le (Nat.lt_add_of_pos_right (stride_pos _ _)) len
  refine ⟨M,fun f le => ?_⟩
  rw [replay,tape,dite_eq_left lt,coordinate,position]
  unfold readOne
  rw [ite_eq_left (show WhirPriorScalars.stop pr ⟨label b,pre.length⟩ ≤ xs.length from len)]
  simp only [ObservationReplay.run_bind,CanonicalTranscriptSampler.run_pure]
  rw [WhirRowReplay.collect_done pr (label b) f le (pre := xs.take pre.length) eq]
  exact hz.symm

variable {len : ℕ} (fuel : ℕ) (t : Table len)

def retry : ℕ → Input → Check (Input × K)
  | 0, _ => .pure none
  | n+1, pre =>
    next (WhirForkExecution.scalar pr fuel (label false) pre) fun z =>
    if accepts t z.2 then .pure (some z) else retry n z.1

def search (v : Tape) : ℕ → ℕ → ℕ × K
  | 0, pos => (pos,0)
  | n+1, pos =>
    let z := v false pos
    let post := pos + stride pr (label false)
    if accepts t z then (post,z) else search v n post

theorem retries {n : ℕ} {pre : Input} {out : Input × K}
    (h : Passed w log (retry pr fuel t n pre) out) :
    pre <+: out.1 ∧ accepts t out.2 = true ∧ ∀ xs : Input, out.1 <+: xs →
      ∃ N, ∀ f ≥ N, ∀ budget, out.1.length ≤ pre.length + budget →
        search pr t (replay pr xs w f) budget pre.length = (out.1.length,out.2) := by
  induction n generalizing pre with
  | zero =>
    have no : (none : Option (Input × K)) = some out := h.1
    contradiction
  | succ n ih =>
    rw [retry] at h
    obtain ⟨z,hz,rest⟩ := WhirForkExecution.split h
    have done := sampled pr fuel hz
    obtain ⟨size,sub⟩ := receipt done
    have lt : pre.length < z.1.length := by rw [size]; exact Nat.lt_add_of_pos_right (stride_pos _ _)
    split at rest
    next ok =>
      rw [← returned rest]
      refine ⟨sub,ok,?_⟩
      intro xs top
      obtain ⟨N,get⟩ := recovered pr done top
      refine ⟨N,fun f hf budget cap => ?_⟩
      cases budget with
      | zero => omega
      | succ k => simp only [search,get f hf,ok,ite_true,size]
    next no =>
      obtain ⟨sub',ok,tail⟩ := ih rest
      refine ⟨sub.trans sub',ok,?_⟩
      intro xs top
      obtain ⟨N,get⟩ := recovered pr done (sub'.trans top)
      obtain ⟨M,more⟩ := tail xs top
      refine ⟨max N M,fun f hf budget cap => ?_⟩
      have le := sub'.length_le
      obtain ⟨hn,hm⟩ := max_le_iff.mp hf
      cases budget with
      | zero => omega
      | succ k =>
        simp only [search,get f hn,no,← size]
        exact more f hm k (by omega)

structure Rows (length : ℕ) where
  start : ℕ
  rows : ℕ
  fits : start + rows ≤ length
  data : Fin rows → List NativeFields.Goldilocks

def attach (d : Rows len) (y : K) : Table len := ⟨d.start,d.rows,d.fits,d.data,y⟩

abbrev Values (n : ℕ) := Fin n → K × K

def challenges (attempts : ℕ) : (n : ℕ) → (Fin n → Rows len) → Input → Check (Input × Values n)
  | 0, _, pre => .pure (some (pre,Fin.elim0))
  | n+1, rows, pre =>
    next (WhirForkExecution.scalar pr fuel (label true) pre) fun y =>
    next (retry pr fuel (attach (rows 0) y.2) attempts y.1) fun z =>
    next (challenges attempts n (Fin.tail rows) z.1) fun tail =>
    .pure (some (tail.1,Fin.cons (y.2,z.2) tail.2))

def decode (v : Tape) (budget : ℕ) : (n : ℕ) → (Fin n → Rows len) → ℕ → ℕ × Values n
  | 0, _, pos => (pos,Fin.elim0)
  | n+1, rows, pos =>
    let y := v true pos
    let z := search pr (attach (rows 0) y) v budget (pos + stride pr (label true))
    let tail := decode v budget n (Fin.tail rows) z.1
    (tail.1,Fin.cons (y,z.2) tail.2)

variable {n attempts : ℕ} {rows : Fin n → Rows len} {pre : Input} {out : Input × Values n}

theorem decoded (ok : Passed w log (challenges pr fuel attempts n rows pre) out) :
    pre <+: out.1 ∧ (∀ i, accepts (attach (rows i) (out.2 i).1) (out.2 i).2 = true) ∧
    ∀ xs : Input, out.1 <+: xs → ∃ N, ∀ f ≥ N,
      decode pr (replay pr xs w f) xs.length n rows pre.length = (out.1.length,out.2) := by
  induction n generalizing pre with
  | zero =>
    rw [challenges] at ok
    rw [← returned ok]
    exact ⟨List.prefix_refl _,fun i => Fin.elim0 i,fun _ _ => ⟨0,fun _ _ => rfl⟩⟩
  | succ n ih =>
    rw [challenges] at ok
    obtain ⟨y,hy,ok⟩ := WhirForkExecution.split ok
    obtain ⟨z,hz,ok⟩ := WhirForkExecution.split ok
    obtain ⟨ds,hd,last⟩ := WhirForkExecution.split ok
    rw [← returned last]
    have done := sampled pr fuel hy
    obtain ⟨size,sub⟩ := receipt done
    obtain ⟨sub',accepted,good⟩ := retries pr fuel _ hz
    obtain ⟨tail,rest,more⟩ := ih hd
    refine ⟨sub.trans (sub'.trans tail),?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact accepted
      | succ i => exact rest i
    intro xs top
    have bound := tail.trans top
    obtain ⟨A,a⟩ := recovered pr done (sub'.trans bound)
    obtain ⟨B,b⟩ := good xs bound
    obtain ⟨C,c⟩ := more xs top
    refine ⟨max A (max B C),fun f hf => ?_⟩
    obtain ⟨ha,hbc⟩ := max_le_iff.mp hf
    obtain ⟨hb,hc⟩ := max_le_iff.mp hbc
    have yes := b f hb xs.length (bound.length_le.trans (Nat.le_add_left _ _))
    simp only [decode,a f ha,← size,yes,c f hc]
end
end FormalProof4FHE.HasteBoots.WhirLookupRetry
