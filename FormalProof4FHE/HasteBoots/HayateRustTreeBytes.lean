module
public import FormalProof4FHE.HasteBoots.HayateRustMessages
public import FormalProof4FHE.HasteBoots.HayateLookupRead

@[expose] public section
/-!
# Child messages at the multiplicative GKR challenges

The parent publishes its registry and multiplicities before the fork.
Inside the child each request index is sent before its two challenges.
A layer posts no new data at alpha, then one cubic per rho and a
single vector of child evaluations at mu.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustTreeBytes

open InputIndexedOracle (Input)
open NativeTranscript (Transcript utf8)
open HayateRustMessages (Note publish printed printed_append Exposed)
open HayateRustFrames (CleanLabel values)
open HayatePayload (fields atSlot child Stream ordinal)
open HayateHistory (Page)
open HayateLeaves (Sextic)
open HayateGkrMessages (coefficients pairs poly kids Sent SentLayer slot)
open HayateMessageBytes (evaluations)
open HayateMessageRead (Supplied)
open HayateProductLayer (Proof)
open HayateProductTree (calls)
open HayateLookupRead (sequenceAt)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000

abbrev Log := List Note

def count (tag : String) (ms : Log) := (printed tag ms).length

theorem count_nil (tag : String) : count tag [] = 0 := rfl
theorem count_skip (tag : String) (ms : Log) : count tag (none::ms) = count tag ms := rfl

theorem count_add (tag t : String) (v : Input) (ms : Log) :
    count tag (publish t v :: ms) =
      (if utf8 t = utf8 tag then 1 else 0) + count tag ms := by
  simp only [count,printed,publish,List.filterMap_cons,HayateRustMessages.select]
  by_cases h : utf8 t = utf8 tag <;> simp [h,Nat.add_comm]

theorem count_join (tag : String) (ms ns : Log) :
    count tag (ms ++ ns) = count tag ms + count tag ns := by
  simp only [count,printed_append,List.length_append]

variable {xs : Stream} {s : Transcript} {z : Page} {i n j k : Nat} {ms ns prior : Log}
    {name : String} {v : Input}

def Seen (xs : Stream) (prior : Log) (i : Nat) (ms : Log) :=
  ∀ (j : Nat) (t : String) (v : Input), CleanLabel t → j ≤ i → ms[j]? = some (publish t v) →
    atSlot xs t (count t prior + count t (ms.take j)) = some v

theorem saw (h : Exposed s ms z i) (init : ∀ t, CleanLabel t → values t s = []) :
    Seen (child z) [] i ms := by
  intro j tag v clean le mem
  have ok := h tag clean
  rw [init tag clean,List.nil_append] at ok
  have len : j < ms.length := (List.getElem?_eq_some_iff.mp mem).choose
  have hit : ms[j] = publish tag v := (List.getElem?_eq_some_iff.mp mem).choose_spec
  have all := List.take_append_drop (j+1) ms
  have eq : ms.take (i+1) = ms.take j ++ publish tag v :: (ms.drop (j+1)).take (i-j) := by
    have a : ms.take (j+1) ++ (ms.drop (j+1)).take (i-j) = ms.take (i+1) := by
      conv => rhs; rw [← all,List.take_append,List.take_of_length_le
        (show (ms.take (j+1)).length ≤ i+1 by simp;omega)]
      rw [List.length_take,Nat.min_eq_left len,show i+1-(j+1) = i-j by omega]
    rw [← a,← List.take_append_getElem len,hit,List.append_assoc,List.singleton_append]
  rw [atSlot,ok,eq,count_nil,Nat.zero_add,printed_append,count,
    List.getElem?_append_right (by rfl),Nat.sub_self]
  simp [printed,publish,HayateRustMessages.select]

theorem Seen.left (h : Seen xs prior i (ms ++ ns)) : Seen xs prior i ms := by
  intro j tag v clean le mem
  have lt : j < ms.length := (List.getElem?_eq_some_iff.mp mem).choose
  have eq := h j tag v clean le (by rw [List.getElem?_append_left lt];exact mem)
  rwa [List.take_append_of_le_length lt.le] at eq

theorem Seen.right (h : Seen xs prior i (ms ++ ns)) (le : ms.length ≤ i) :
    Seen xs (prior ++ ms) (i-ms.length) ns := by
  intro j tag v clean size mem
  have eq := h (ms.length+j) tag v clean (by omega)
    (by rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left];exact mem)
  rw [List.take_append,List.take_of_length_le (by omega),Nat.add_sub_cancel_left,
    count_join,← Nat.add_assoc,← count_join] at eq
  exact eq

theorem Seen.head (h : Seen xs prior i (publish name v :: ms)) (clean : CleanLabel name) :
    atSlot xs name (count name prior) = some v := h 0 name v clean (Nat.zero_le _) rfl

def array (t : String) (v : Fin n → Input) : Log := List.ofFn fun j => publish t (v j)

theorem counted (a t : String) (v : Fin n → Input) :
    count a (array t v) = if utf8 t = utf8 a then n else 0 := by
  induction n with
  | zero => simp [array,count_nil]
  | succ n ih =>
    rw [array,List.ofFn_succ,count_add]
    change _ + count a (array t (fun j : Fin n => v j.succ)) = _
    rw [ih]
    split <;> omega

theorem early (t : String) (v : Fin n → Input) (j : Fin n) :
    count t ((array t v).take j.val) = j.val := by
  have sub : (array t v).take j.val =
      array t (fun k : Fin j.val => v ⟨k.val,by omega⟩) := by
    apply List.ext_getElem
    · simp [array]
    intro k hk hr
    rw [List.getElem_take]
    simp [array]
  rw [sub,counted,ite_eq_left rfl]

theorem Seen.entry {v : Fin n → Input} (h : Seen xs prior i (array name v))
    (clean : CleanLabel name) (j : Fin n) (avail : j.val ≤ i) :
    atSlot xs name (count name prior + j.val) = some (v j) := by
  have e := h j.val name (v j) clean avail (by simp [array])
  rw [early _ _ j] at e
  exact e
abbrev request := "shared lookup challenge request"
abbrev start := "Mult-GKR top evals v1"
abbrev cubic := "Mult-GKR sumcheck poly v1"
abbrev result := "Mult-GKR child evals v1"

abbrev Pairs (n : Nat) := Fin n → Sextic × Sextic
abbrev Messages (k : Nat) := Fin k → Fin 4 → Sextic
def polys (m : Messages k) := array cubic fun i => (poly k i.val).encode (m i)
def top (fit : j < 2^64) (ev : Pairs j) : Log := [publish start ((evaluations j fit).encode ev)]
def level (fit : j < 2^64) (m : Messages k) (ev : Pairs j) : Log :=
  none :: (polys m ++ [publish result ((kids k fit).encode ev)])

def layer (m : Messages k) (ev : Pairs j) : Proof j k :=
  ⟨coefficients ∘ m,pairs ev⟩

inductive Encoded (fit : j < 2^64) :
    ∀ {n : Nat}, HayateProductTree.Path j n → Log → Prop
  | first (v : Pairs j) : Encoded fit (.top (pairs v)) (top fit v)
  | next {k : Nat} {p : HayateProductTree.Path j k} {ms : Log} (v : Pairs j)
      (m : Messages (k+1)) :
      Encoded fit p ms → Encoded fit (.step p (layer m v)) (ms ++ level fit m v)

variable {fit : j < 2^64} {path : HayateProductTree.Path j n} {ev : Pairs j} {m : Messages k}

theorem triangle (n : Nat) :
    n*(n-1)/2 + n = (n+1)*n/2 := by
  have eq : (n+1)*n = n*(n-1)+2*n := by
    cases n
    · rfl
    · simp only [Nat.add_sub_cancel];ring
  omega

theorem Encoded.length (h : Encoded fit path ms) : ms.length = (calls n).length := by
  induction h with
  | first => rfl
  | next v m _ ih =>
    simp only [calls,level,polys,array,HayateProductLayer.budget,List.length_append,
      List.length_cons,List.length_nil,List.length_ofFn,List.length_replicate,ih]
    omega

theorem Encoded.counts (h : Encoded fit path ms) :
    count cubic ms = (n+1)*n/2 ∧ count result ms = n ∧ count request ms = 0 := by
  have r : utf8 result ≠ utf8 cubic := by decide +kernel
  have q : utf8 cubic ≠ utf8 request := by decide +kernel
  have t : utf8 result ≠ utf8 request := by decide +kernel
  induction h with
  | first =>
    simp only [top,count_add,count_nil,ite_eq_right (show utf8 start ≠ utf8 cubic by decide +kernel),
      ite_eq_right (show utf8 start ≠ utf8 result by decide +kernel),
      ite_eq_right (show utf8 start ≠ utf8 request by decide +kernel)]
    decide
  | @next k p ms v m h ih =>
    simp only [level,polys,count_join,count_skip,count_add,counted,count_nil,r,Ne.symm r,q,t,
      ite_true,ite_false,ih.1,ih.2.1,ih.2.2]
    have e := triangle (k+1)
    rw [Nat.add_sub_cancel] at e
    exact ⟨e,trivial,trivial⟩

structure Empty (prior : Log) : Prop where
  top : count start prior = 0
  steps : count cubic prior = 0
  kids : count result prior = 0

theorem Encoded.read (h : Encoded fit path ms) (clear : Empty prior)
    (seen : Seen xs prior i ms) :
    Sent xs fit path i := by
  induction h with
  | first v =>
    rw [Sent]
    have e := seen.head (by unfold CleanLabel; decide +kernel)
    rw [clear.top] at e
    exact ⟨_,e,rfl⟩
  | @next k p ms v m h ih =>
    rw [Sent]
    refine ⟨ih seen.left,?_,?_⟩
    · intro a le
      have j := seen.right (by rw [h.length];omega)
      have tail := j.right (ms := [none]) (ns := polys m ++
          [publish result ((kids (k+1) fit).encode v)]) (by simp only [List.length_singleton,h.length];omega)
      have e := tail.left.entry (name := cubic) (by unfold CleanLabel; decide +kernel)
        a (by simp only [List.length_singleton,h.length];omega)
      rw [count_join,count_join,clear.steps,h.counts.1,count_skip,count_nil] at e
      simp only [Nat.zero_add,Nat.add_zero] at e
      exact ⟨_,e,rfl⟩
    · intro le
      have j := seen.right (by rw [h.length];omega)
      have tail := j.right (ms := [none]) (ns := polys m ++
          [publish result ((kids (k+1) fit).encode v)]) (by simp only [List.length_singleton,h.length];omega)
      have take := tail.right (by simp only [polys,array,List.length_ofFn,List.length_singleton,h.length];omega)
      have e := take.head (by unfold CleanLabel; decide +kernel)
      rw [count_join,count_join,count_join,clear.kids,h.counts.2.1,count_skip,count_nil,
        polys,counted,ite_eq_right (show utf8 cubic ≠ utf8 result by decide +kernel)] at e
      simp only [Nat.zero_add,Nat.add_zero] at e
      exact ⟨_,e,rfl⟩
def prompt (i : Nat) : Log := [publish request (ordinal i),none]
def prompts (i j : Nat) := (List.range' i j).flatMap prompt

theorem size (i j : Nat) : (prompts i j).length = 2*j := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    rw [prompts,List.range'_succ,List.flatMap_cons,List.length_append]
    change 2 + (prompts (i+1) j).length = _
    rw [ih]
    omega

theorem vacant {tag : String} (ne : utf8 request ≠ utf8 tag) (a n : Nat) :
    count tag (prompts a n) = 0 := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [prompts,List.range'_succ,List.flatMap_cons,count_join,prompt,count_add,
      ite_eq_right ne,count_skip,count_nil]
    simp only [Nat.zero_add]
    exact ih (a+1)

theorem labels (h : count request ms = 0) (a n i : Nat) :
    printed request (((prompts a n) ++ ms).take (i+1)) =
      (List.range' a (min n (i/2+1))).map ordinal := by
  induction n generalizing a i with
  | zero =>
    have q := List.take_append_drop (i+1) ms
    rw [count,← q,printed_append,List.length_append] at h
    exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_add_eq_zero_right h)
  | succ n ih =>
    rw [prompts,List.range'_succ,List.flatMap_cons,List.append_assoc]
    have step : min (n+1) (i/2+1) = min n (i/2) + 1 := by omega
    rw [step,List.range'_succ,List.map_cons]
    cases i with
    | zero =>
      simp [prompt,printed,publish,HayateRustMessages.select]
    | succ i =>
      cases i with
      | zero =>
        simp [prompt,printed,publish,HayateRustMessages.select]
      | succ i =>
        have e := ih (a+1) i
        rw [show (i+1+1)/2 = i/2+1 by omega,← e]
        simp only [prompt,List.cons_append,List.nil_append,List.take_succ_cons,
          printed,List.filterMap_cons,publish,HayateRustMessages.select]
        rfl

theorem printed_at (h : Encoded fit path ms)
    (sent : Exposed s (prompts 0 j ++ ms) z i)
    (init : ∀ tag, CleanLabel tag → values tag s = []) :
    fields request (child z) = sequenceAt j i ∧
      (2*j ≤ i → Sent (child z) fit path (i-2*j)) := by
  constructor
  · have clean : CleanLabel request := by unfold CleanLabel;decide +kernel
    rw [sent _ clean,init _ clean,List.nil_append,labels h.counts.2.2,sequenceAt,List.range_eq_range']
  · intro le
    have seen := (saw sent init).right (by rw [size];exact le)
    rw [List.nil_append,size] at seen
    exact h.read ⟨vacant (by decide +kernel) _ _,vacant (by decide +kernel) _ _,
      vacant (by decide +kernel) _ _⟩ seen
theorem Encoded.elsewhere (h : Encoded fit path ms) {tag : String}
    (s₀ : utf8 start ≠ utf8 tag) (s₁ : utf8 cubic ≠ utf8 tag)
    (s₂ : utf8 result ≠ utf8 tag) : count tag ms = 0 := by
  induction h with
  | first =>
    simp only [top,count_add,count_nil,ite_eq_right s₀,Nat.zero_add]
  | next _ _ _ ih =>
    simp only [level,polys,count_join,count_skip,count_add,counted,count_nil,
      s₁,s₂,ite_false,ih,Nat.zero_add]

def Absent (z : Page) :=
  atSlot (child z) "LiftWHIR deferred row layouts v1" 0 = none ∧
  atSlot (child z) "HasteBoots LiftWHIR multi-root v3" 0 = none ∧
  atSlot (child z) "WHIR shared multi-root instance v2" 0 = none

theorem no_opening (h : Encoded fit path ms)
    (sent : Exposed s (prompts 0 j ++ ms) z i)
    (init : ∀ tag, CleanLabel tag → values tag s = []) :
    Absent z := by
  have clear (t : String)
      (ok : CleanLabel t ∧ utf8 request ≠ utf8 t ∧ utf8 start ≠ utf8 t ∧
        utf8 cubic ≠ utf8 t ∧ utf8 result ≠ utf8 t) : atSlot (child z) t 0 = none := by
    obtain ⟨clean,a,b,c,d⟩ := ok
    rw [atSlot,sent t clean,init t clean,List.nil_append]
    have empty : count t (prompts 0 j ++ ms) = 0 := by
      rw [count_join,vacant a,h.elsewhere b c d,Nat.zero_add]
    have total := List.take_append_drop (i+1) (prompts 0 j ++ ms)
    rw [← total,count_join] at empty
    have first := List.length_eq_zero_iff.mp (Nat.eq_zero_of_add_eq_zero_right empty)
    rw [first]; rfl
  exact ⟨clear _ (by unfold CleanLabel;decide +kernel),clear _ (by unfold CleanLabel;decide +kernel),
    clear _ (by unfold CleanLabel;decide +kernel)⟩
end
end FormalProof4FHE.HasteBoots.HayateRustTreeBytes
