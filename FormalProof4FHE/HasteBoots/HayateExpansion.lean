module
public import FormalProof4FHE.HasteBoots.HayateConditions

@[expose] public section
/-!
# Addressed paths for the native leaf codecs

Each step decodes a full hash input and chooses the unique child on
the route to the original leaf. The height in the hash is the distance
from the leaves. A log is accepted exactly when it certifies a chain
of cache entries from the root to that particular raw payload.
-/
namespace FormalProof4FHE.HasteBoots.HayateExpansion

open InputIndexedOracle (Input)
open NativeRootMessage (Digest)
open WhirMultiProof (Cache Pair node node_inj child)
open HayateLeaves (Codec)
open HayateChain (Entries Path Parser Follows present)
open HayatePathCheck (Format)
open HayateDatabase (cache entry)
open Quantum
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 20000

abbrev State := ℕ × ℕ

variable {X P : Type} (enc : X ↪ Input) (e : Codec P)

def parse : Parser State X P
  | (0,i), x => (Function.partialInv (e.encode i) (enc x)).map Sum.inl
  | (h+1,i), x => (Function.partialInv (node (h+1) (i/2^(h+1))) (enc x)).map
      fun p => Sum.inr (child p (i/2^h),h,i)

def format (b : ℕ) : Format X P State Digest (2^b) where
  parse := parse enc e
  root d _ := d
  state _ i := (b,i.val)

theorem leaf {x : X} {i : ℕ} {m : P} (hx : enc x = e.encode i m) :
    parse enc e (0,i) x = some (.inl m) := by
  rw [parse,hx,Function.partialInv_left (e.unique _)]
  rfl

theorem branch {x : X} {i h : ℕ} {p : Pair} (hx : enc x = node (h+1) (i/2^(h+1)) p) :
    parse enc e (h+1,i) x = some (.inr (child p (i/2^h),h,i)) := by
  rw [parse,hx,Function.partialInv_left (node_inj _ _)]
  rfl

def route (old : Cache) (i : ℕ) (m : P) : ℕ → Digest → Prop
  | 0, d => old (e.encode i m) = some d
  | h+1, d => ∃ p, old (node (h+1) (i/2^(h+1)) p) = some d ∧ route old i m h (child p (i/2^h))

variable (D : Database X Digest) {i b : ℕ} {m : P} {d : Digest} {l : Entries X}

theorem decode (ok : Follows (parse enc e) (b,i) d m l)
    (seen : present enc (cache enc D) l) :
    l.length = b+1 ∧ route e (cache enc D) i m b d := by
  induction b generalizing l d with
  | zero =>
    cases ok with
    | @leaf _ x _ _ hx =>
      rw [parse,Option.map_eq_some_iff] at hx
      obtain ⟨v,hv,heq⟩ := hx
      cases heq
      have atLeaf := ((e.unique i).isPartialInv _ _).mp hv
      exact ⟨rfl,by rw [route,atLeaf]; exact seen _ List.mem_cons_self⟩
    | node _ h _ => simp [parse] at h
  | succ h ih =>
    cases ok with
    | leaf _ hx => simp [parse] at hx
    | @node _ x _ _ _ tail _ hx cont =>
      rw [parse,Option.map_eq_some_iff] at hx
      obtain ⟨p,hp,heq⟩ := hx
      have atNode := ((node_inj _ _).isPartialInv _ _).mp hp
      cases heq
      have prev := ih cont (fun z hz => seen _ (List.mem_cons_of_mem _ hz))
      refine ⟨by rw [List.length_cons,prev.1],?_⟩
      rw [route]
      exact ⟨p,by rw [atNode]; exact seen _ List.mem_cons_self,prev.2⟩

theorem expand (ok : route e (cache enc D) i m b d) :
    ∃ p : Path X (b+1), Follows (parse enc e) (b,i) d m p.list ∧
      present enc (cache enc D) p.list := by
  induction b generalizing d with
  | zero =>
    rw [route] at ok
    obtain ⟨x,hx,hD⟩ := (entry _ _ _ _).mp ok
    exact ⟨⟨[(x,d)],le_rfl⟩,.leaf d (leaf enc e hx),by simpa [present,hx] using ok⟩
  | succ h ih =>
    rw [route] at ok
    obtain ⟨p,hp,prev⟩ := ok
    obtain ⟨x,hx,hD⟩ := (entry _ _ _ _).mp hp
    obtain ⟨tail,ht,seen⟩ := ih prev
    refine ⟨⟨(x,d)::tail.list,Nat.succ_le_succ tail.limit⟩,.node d (branch enc e hx) ht,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact (HayateDatabase.atKey enc D x).trans hD
    exact seen z hz

theorem exact_route : route e (cache enc D) i m b d ↔
    ∃ p : Path X (b+1), Follows (parse enc e) (b,i) d m p.list ∧
      present enc (cache enc D) p.list :=
  ⟨expand enc e D,fun ⟨_,ok,seen⟩ => (decode enc e D ok seen).2⟩

end
end FormalProof4FHE.HasteBoots.HayateExpansion
