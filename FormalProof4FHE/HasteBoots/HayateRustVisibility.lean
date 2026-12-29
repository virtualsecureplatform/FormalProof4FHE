module
public import FormalProof4FHE.HasteBoots.HayateRustMessages
public import FormalProof4FHE.HasteBoots.HayateRustWhir
public import FormalProof4FHE.HasteBoots.HayateRustBatch
public import FormalProof4FHE.HasteBoots.HayateReadOpening
public import FormalProof4FHE.HasteBoots.HayateRustDeferred

@[expose] public section
/-!
# Reading only messages that precede a challenge

The script uses the labels and payloads of the two native opening
protocols. Each entry is the message posted just before that draw,
or an empty entry. A split keeps the preceding slot counts and
advances the local draw index.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustVisibility

open InputIndexedOracle (Input)
open NativeTranscript (Transcript utf8)
open NativeRootMessage (Digest)
open HayateRustMessages (Note publish printed printed_append Exposed)
open HayateRustFrames (CleanLabel values)
open HayatePayload (fields atSlot child Stream)
open HayateHistory (Page)
open HayateRustDeferred (layoutsName transformName evalsName)
open HayateLeaves (Sextic decode)
open HayateRustWhir (Poly)
open HayateGoldSix (K)
open HayateMessageRead (Supplied)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 21000

inductive Tag where
  | sparse | lift | plain | first | second | root | eval | poly | last
  deriving DecidableEq

def Tag.label : Tag → String
  | .sparse => HayateRustBatch.post
  | .lift => "HasteBoots LiftWHIR multi-root v3"
  | .plain => "WHIR shared multi-root instance v2"
  | .first => "LiftWHIR batch DEEP evals"
  | .second => "LiftWHIR batch DEEP evals round 2"
  | .root => "WHIR round root v1"
  | .eval => "WHIR ood eval v1"
  | .poly => HayateRustWhir.post
  | .last => "WHIR final poly v1"

theorem Tag.clean (t : Tag) : CleanLabel t.label := by
  cases t <;> unfold CleanLabel <;> decide +kernel

theorem Tag.fresh (t : Tag) : utf8 t.label ≠ utf8 layoutsName ∧
    utf8 t.label ≠ utf8 transformName ∧ utf8 t.label ≠ utf8 evalsName := by
  cases t <;> decide +kernel

theorem Tag.unique (a b : Tag) : utf8 a.label = utf8 b.label ↔ a = b := by
  cases a <;> cases b <;> decide +kernel

abbrev Item := Option (Tag × Input)
abbrev Script := List Item
def write (t : Tag) (v : Input) : Item := some (t,v)

def encode : Item → Note
  | none => none
  | some (tag,v) => publish tag.label v

def notes (ms : Script) := ms.map encode
def count (tag : Tag) (ms : Script) := (printed tag.label (notes ms)).length

theorem count_nil (tag : Tag) : count tag [] = 0 := rfl
theorem count_skip (tag : Tag) (ms : Script) : count tag (none::ms) = count tag ms := rfl

theorem count_add (tag t : Tag) (v : Input) (ms : Script) :
    count tag (write t v :: ms) = (if t = tag then 1 else 0) + count tag ms := by
  simp only [count,notes,printed,List.map_cons,write,encode,publish,List.filterMap_cons,
    HayateRustMessages.select,Tag.unique]
  by_cases h : t = tag <;> simp [h,Nat.add_comm]

theorem count_join (tag : Tag) (ms ns : Script) :
    count tag (ms ++ ns) = count tag ms + count tag ns := by
  simp only [count,notes,List.map_append,printed_append,List.length_append]

theorem count_empty (tag : Tag) (i : Nat) : count tag (List.replicate i none) = 0 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [List.replicate_succ,count_skip,ih]

variable {xs : Stream} {s : Transcript} {z : Page} {i n j : Nat} {ms ns prior : Script}
    {tag : Tag} {v : Input}

def Seen (xs : Stream) (prior : Script) (i : Nat) (ms : Script) :=
  ∀ (j : Nat) (t : Tag) (v : Input), j ≤ i → ms[j]? = some (write t v) →
    atSlot xs t.label (count t prior + count t (ms.take j)) = some v

theorem saw (h : Exposed s (notes ms) z i) (init : ∀ t : Tag, values t.label s = []) :
    Seen (child z) [] i ms := by
  intro j tag v le mem
  have ok := h tag.label tag.clean
  rw [init,List.nil_append] at ok
  have lt : j < ms.length := List.getElem?_eq_some_iff.mp mem |>.choose
  have len : j < (notes ms).length := by simp [notes,lt]
  have hit : (notes ms)[j] = publish tag.label v := by
    simp only [notes,List.getElem_map]
    rw [(List.getElem?_eq_some_iff.mp mem).choose_spec];rfl
  have all := List.take_append_drop (j+1) (notes ms)
  have eq : (notes ms).take (i+1) =
      (notes ms).take j ++ publish tag.label v :: ((notes ms).drop (j+1)).take (i-j) := by
    have a : (notes ms).take (j+1) ++ ((notes ms).drop (j+1)).take (i-j) =
        (notes ms).take (i+1) := by
      conv => rhs; rw [← all,List.take_append,List.take_of_length_le
        (show ((notes ms).take (j+1)).length ≤ i+1 by simp;omega)]
      rw [List.length_take,Nat.min_eq_left len,show i+1-(j+1) = i-j by omega]
    rw [← a,← List.take_append_getElem len,hit,List.append_assoc,List.singleton_append]
  rw [atSlot,ok,eq,count_nil,Nat.zero_add,printed_append]
  have same : (printed tag.label ((notes ms).take j)).length = count tag (ms.take j) := by
    simp only [count,notes,List.map_take]
  rw [← same,List.getElem?_append_right (by rfl),Nat.sub_self]
  simp [printed,publish,HayateRustMessages.select]
theorem Seen.left (h : Seen xs prior i (ms ++ ns)) : Seen xs prior i ms := by
  intro j tag v le mem
  have lt : j < ms.length := (List.getElem?_eq_some_iff.mp mem).choose
  have eq := h j tag v le (by rw [List.getElem?_append_left lt];exact mem)
  rwa [List.take_append_of_le_length lt.le] at eq

theorem Seen.right (h : Seen xs prior i (ms ++ ns)) (le : ms.length ≤ i) :
    Seen xs (prior ++ ms) (i-ms.length) ns := by
  intro j tag v size mem
  have eq := h (ms.length+j) tag v (by omega)
    (by rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left];exact mem)
  rw [List.take_append,List.take_of_length_le (by omega),Nat.add_sub_cancel_left,
    count_join,← Nat.add_assoc,← count_join] at eq
  exact eq

theorem Seen.head (h : Seen xs prior i (write tag v :: ms)) :
    atSlot xs tag.label (count tag prior) = some v := h 0 tag v (Nat.zero_le _) rfl

def array (t : Tag) (v : Fin n → Input) : Script := List.ofFn fun j => write t (v j)

theorem counted (a t : Tag) (v : Fin n → Input) :
    count a (array t v) = if t = a then n else 0 := by
  induction n with
  | zero => simp [array,count_nil]
  | succ n ih =>
    rw [array,List.ofFn_succ,count_add]
    change _ + count a (array t (fun j : Fin n => v j.succ)) = _
    rw [ih]
    split <;> omega

theorem early (t : Tag) (v : Fin n → Input) (j : Fin n) :
    count t ((array t v).take j.val) = j.val := by
  have sub : (array t v).take j.val =
      array t (fun k : Fin j.val => v ⟨k.val,by omega⟩) := by
    apply List.ext_getElem
    · simp [array]
    intro k hk hr
    rw [List.getElem_take]
    simp [array]
  rw [sub,counted,ite_eq_left rfl]

theorem Seen.entry {v : Fin n → Input} (h : Seen xs prior i (array tag v))
    (j : Fin n) (avail : j.val ≤ i) :
    atSlot xs tag.label (count tag prior + j.val) = some (v j) := by
  have e := h j.val tag (v j) avail (by simp [array])
  rw [early _ _ j] at e
  exact e

theorem Seen.point (h : Seen xs prior i ms) (n t : Nat) (pos : n ≤ i)
    (m : ms[n]? = some (write tag v)) (f : count tag (ms.take n) = t) :
    atSlot xs tag.label (count tag prior + t) = some v := f ▸ h n tag v pos m

def absent (name : String) := ∀ t : Tag, utf8 t.label ≠ utf8 name

theorem no_extra {name : String} (ok : absent name) (ms : Script) (i : Nat) :
    printed name ((notes ms).take i) = [] := by
  induction ms generalizing i with
  | nil => simp [notes,printed]
  | cons x xs ih =>
    cases i
    · rfl
    cases x with
    | none => exact ih _
    | some t =>
      obtain ⟨t,v⟩ := t
      simpa only [printed,notes,List.map_cons,List.take_succ_cons,encode,publish,
        List.filterMap_cons,HayateRustMessages.select,ite_eq_right (ok t)] using ih _
structure Round (k : Nat) where
  root : Digest
  value : Sextic
  polys : Fin k → Poly

open HayatePayload (prefixed ordinal)
open HayateReadWhir (Sent Posted Final Rotation Switching)
open HayateSuffix (Layer Main Key)
variable {k r off : Nat} {rd : Round k} {f : Fin 64 → Sextic}

def Round.lead (v : Round k) (r : Nat) : Script :=
  [write .root ((prefixed (ordinal r) NativeByteCodec.digest).encode v.root),
   write .eval ((prefixed (ordinal r) HayateMessageBytes.extension).encode v.value),
   none]

def Round.steps (v : Round k) (r : Nat) :=
  array .poly fun j => HayateRustWhir.payload r j.val (v.polys j)

def Round.code (v : Round k) (r : Nat) := v.lead r ++ v.steps r

def Round.matchesLayer (v : Round k) (layer : Layer k) :=
  layer.tree.root = v.root ∧ layer.msg = HayateReadWhir.coeff ∘ v.polys

def final (f : Fin 64 → Sextic) : Script :=
  [write .last (HayateMessageBytes.final.encode f)]

structure Counts (ms : Script) (r off : Nat) : Prop where
  roots : count .root ms = r
  evals : count .eval ms = r
  steps : count .poly ms = off
  last : count .last ms = 0

theorem Counts.extend (h : Counts ms r off) (v : Round k) :
    Counts (ms ++ v.code (r+1)) (r+1) (off+k) := by
  constructor <;>
    simp [Round.code,Round.lead,Round.steps,count_join,counted,count_add,count_skip,
      h.roots,h.evals,h.steps,h.last]

theorem Round.length (v : Round k) (r : Nat) : (v.code r).length = 3+k := by
  simp [Round.code,Round.steps,Round.lead,array]
  omega

theorem Seen.round (h : Seen xs prior i (rd.code (r+1)))
    (num : Counts prior r off) (layer : Layer k) (eq : rd.matchesLayer layer) :
    Sent xs (r+1) 0 layer.tree.root (decode rd.value) i ∧
    (3 ≤ i → Posted xs (r+1) off layer.msg (i-3)) := by
  rw [eq.1,eq.2]
  have prefixSeen := h.left
  refine ⟨⟨fun _ => ⟨rd.root,?_,rfl⟩,fun le => ⟨rd.value,?_,rfl⟩⟩,?_⟩
  · rw [Nat.add_sub_cancel]
    simpa only [num.roots] using! prefixSeen.head
  · rw [Nat.add_sub_cancel]
    simpa only [num.evals,Nat.add_zero] using! prefixSeen.point (tag := .eval) 1 0 le rfl rfl
  intro le j hj
  have issued := (h.right le).entry j hj
  have size : count .poly (prior ++ rd.lead (r+1)) = off := by
    simp [count_join,num.steps,Round.lead,count_add,count_skip,count_nil]
  rw [size] at issued
  exact ⟨rd.polys j,issued,rfl⟩

theorem Seen.final (h : Seen xs prior i (final f)) (num : Counts prior r off) :
    Final xs 0 (decode ∘ f) i := by
  refine fun _ => ⟨f,?_,rfl⟩
  rw [← num.last]
  exact h.head
def lifted (u v w : Round 4) (f : Fin 64 → Sextic) :=
  u.code 1 ++ (v.code 2 ++ (w.code 3 ++ final f))

def plain (u : Round 3) (v : Round 2) (f : Fin 64 → Sextic) :=
  u.code 1 ++ (v.code 2 ++ final f)

def Lifted (ms : Script) (y : K) (tail : Main) :=
  ∃ u v w f, ms = lifted u v w f ∧ y = decode u.value ∧
    u.matchesLayer tail.first ∧ v.matchesLayer tail.second ∧ w.matchesLayer tail.third ∧
    tail.a = decode v.value ∧ tail.b = decode w.value ∧ tail.poly = decode ∘ f

def Plain (ms : Script) (y : K) (tail : Key) :=
  ∃ u v f, ms = plain u v f ∧ y = decode u.value ∧
    u.matchesLayer tail.first ∧ v.matchesLayer tail.second ∧
    tail.a = decode v.value ∧ tail.poly = decode ∘ f

theorem Seen.lifted {tail : Main} {y : K}
    (seen : Seen xs prior i ms) (count : Counts prior 0 0) (src : Lifted ms y tail) :
    Rotation xs y tail i := by
  obtain ⟨u,v,w,f,rfl,rfl,h₁,h₂,h₃,b,c,p⟩ := src
  unfold Rotation
  rw [b,c,p]
  obtain ⟨first,sum₁⟩ := seen.left.round count _ h₁
  refine ⟨first,?_⟩
  intro above
  refine ⟨sum₁ above,?_,?_⟩
  · constructor
    · intro ready
      have next := seen.right (by rw [Round.length];omega)
      exact (next.left.round (count.extend u) _ h₂).1.1 (by omega)
    intro ready
    have next := seen.right (by rw [Round.length];omega)
    exact (next.left.round (count.extend u) _ h₂).1.2 (by rw [Round.length];omega)
  intro high
  have mid := seen.right (by rw [Round.length];omega)
  rw [Round.length] at mid
  have step := count.extend u
  have step' := step.extend v
  refine ⟨(mid.left.round step _ h₂).2 (by omega),?_,?_⟩
  · constructor
    · intro ready
      have next := mid.right (by rw [Round.length];omega)
      exact (next.left.round step' _ h₃).1.1 (by omega)
    intro ready
    have next := mid.right (by rw [Round.length];omega)
    exact (next.left.round step' _ h₃).1.2 (by rw [Round.length];omega)
  intro more
  have third := mid.right (by rw [Round.length];omega)
  rw [Round.length] at third
  refine ⟨?_,?_⟩
  · have m := (third.left.round step' _ h₃).2 (by omega)
    exact m
  intro ready
  have last := third.right (by rw [Round.length];omega)
  exact last.final (step'.extend w) (Nat.zero_le _)
theorem Seen.plain {tail : Key} {y : K}
    (seen : Seen xs prior i ms) (count : Counts prior 0 0) (src : Plain ms y tail) :
    Switching xs y tail i := by
  obtain ⟨u,v,f,rfl,rfl,h₁,h₂,b,p⟩ := src
  unfold Switching
  rw [b,p]
  obtain ⟨first,sum₁⟩ := seen.left.round count _ h₁
  refine ⟨first,?_⟩
  intro above
  refine ⟨sum₁ above,?_,?_⟩
  · constructor
    · intro ready
      have next := seen.right (by rw [Round.length];omega)
      exact (next.left.round (count.extend u) _ h₂).1.1 (by omega)
    intro ready
    have next := seen.right (by rw [Round.length];omega)
    exact (next.left.round (count.extend u) _ h₂).1.2 (by rw [Round.length];omega)
  intro high
  have mid := seen.right (by rw [Round.length];omega)
  rw [Round.length] at mid
  have step := count.extend u
  refine ⟨?_,?_⟩
  · have m := (mid.left.round step _ h₂).2 (by omega)
    exact m
  intro ready
  have last := mid.right (by rw [Round.length];omega)
  exact last.final (step.extend v) (Nat.zero_le _)
end
end FormalProof4FHE.HasteBoots.HayateRustVisibility
