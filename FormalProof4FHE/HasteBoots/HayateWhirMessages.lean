module
public import FormalProof4FHE.HasteBoots.HayateNativeSubmissions

@[expose] public section
/-!
# Public opening messages, one round at a time

After the k fold draws come the out-of-domain point, coset
indices and shift. The next root must precede the point.
Its evaluation only enters at the coset draw. The terminal
vector only enters after the last k fold draws.
-/
namespace FormalProof4FHE.HasteBoots.HayateWhirMessages

open NativeRootMessage (Digest)
open HayateGoldSix (K)
open HayateProfiles (Tape)
open HayateSumcheck (Claim Messages)
open HayateWhir (Frame)
open HayateWhirScript (Proof)
open HayateWhirPrefix (trim visible)
open HayateSuffix (Layer bits dimensions target)
open HayateReadout (ext)
open HayateDeclarations (depths)
open HayateCandidates (Row)
open HayateAuthenticated (Main Key)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open WhirMultiProof (Cache)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 24000

variable {A : Type} {b k d t n : ℕ} {bs : List Bool}

def atTime (m : ℕ) (x : A) (i : ℕ) := if m ≤ i then some x else none

theorem available {m i : ℕ} {x y : A} (h : atTime m x i = atTime m y i) (ready : m ≤ i) :
    x = y := by
  simpa only [atTime,ite_eq_left ready,Option.some.injEq] using h

def shown (m : Messages k) (i : ℕ) : Messages k := fun j => if j.val ≤ i then m j else 0

def part (k : ℕ) (root : Digest) (y : K) (next : ℕ → A) (i : ℕ) :=
  (atTime k root i,atTime (k+1) y i,atTime (k+3) (next (i - (k+3))) i)

theorem whole (f : Frame b k d t) {i : ℕ} (ready : k ≤ i) : trim f i = f := by
  have eq : (fun j : Fin k => if j.val ≤ i then f.msg j else 0) = f.msg := by
    funext j
    rw [ite_eq_left (j.isLt.le.trans ready)]
  rw [trim,eq]

theorem terminal {f g : Frame b k d t} {x y : Fin 64 → K}
    {l : List Tape} (same : trim f l.length = trim g l.length)
    (eq : atTime k x l.length = atTime k y l.length) (c : Claim) :
    visible (.last f (target x)) c l = visible (.last g (target y)) c l := by
  by_cases ready : k ≤ l.length
  · rw [whole f ready,whole g ready] at same
    rw [same,available eq ready]
  rw [visible,visible,ite_eq_left (lt_of_not_ge ready),ite_eq_left (lt_of_not_ge ready),same]

theorem step {f g : Frame b k d t} {x y : K} {a b' : Digest} {u v : ℕ → A}
    {p q : Proof d bs} {l : List Tape}
    (same : trim f l.length = trim g l.length)
    (eq : part k a x u l.length = part k b' y v l.length)
    (root : a = b' → p.book = q.book)
    (later : a = b' → ∀ tail : List Tape, u tail.length = v tail.length →
      ∀ c, visible p c tail = visible q c tail) (c : Claim) :
    visible (.next f x p) c l = visible (.next g y q) c l := by
  by_cases ready : k ≤ l.length
  · rw [whole f ready,whole g ready] at same
    obtain rfl := same
    obtain ⟨ha,hx,ht⟩ := (Prod.mk.inj eq).imp_right Prod.mk.inj
    have ab := available ha ready
    have h := root ab
    rw [visible,visible,ite_eq_right (not_lt_of_ge ready),ite_eq_right (not_lt_of_ge ready)]
    have len : (l.drop k).length = l.length - k := List.length_drop
    cases hd : l.drop k with
    | nil => simp only [h]
    | cons z rest =>
      rw [hd,List.length_cons] at len
      obtain rfl := available hx (by omega)
      cases rest with
      | nil => simp only [h]
      | cons w rest =>
        cases rest with
        | nil => simp only [h]
        | cons r tail =>
          simp only [List.length_cons] at len
          have et := available ht (by omega)
          rw [show l.length - (k+3) = tail.length by omega] at et
          exact later ab tail et _
  rw [visible,visible,ite_eq_left (lt_of_not_ge ready),ite_eq_left (lt_of_not_ge ready),same]

end
end FormalProof4FHE.HasteBoots.HayateWhirMessages
