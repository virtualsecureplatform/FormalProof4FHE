module
public import FormalProof4FHE.HasteBoots.HayateSwitchPrimeEffect

@[expose] public section
/-! The borrowed allocation in scalar and packed layout. An
aligned four-word access selects one half of a pair. Every update
preserves the opposite half and all other groups. -/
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

abbrev Row := ℕ → Word

def chunk (a : Row) (k : ℕ) : Pack := fun i => a (k+i.val)
def octet (a : Row) (k : ℕ) := two (packed (chunk a k)) (packed (chunk a (k+4)))

def scalarBuffer (n : ℕ) (a : Row) : V := .vector n fun i => Scalar.item (a i)
def wideBuffer (n : ℕ) (a : Row) : V := .vector (n/8) fun i => octet a (8*i)

def lane (k : ℕ) := [k/8,k/4%2]
def outside (a b : Row) (k w : ℕ) := ∀ i, i < k ∨ k+w ≤ i → a i = b i

variable {n k : ℕ} {a b : Row}

theorem chunk_eq {i : ℕ} (eq : ∀ j, i ≤ j → j < i+4 → a j = b j) :
    chunk a i = chunk b i := by
  funext j
  exact eq (i+j.val) (by omega) (by omega)

theorem read1 (h : k < n) : (scalarBuffer n a).select [k] = Scalar.item (a k) := by
  simp [scalarBuffer,Cell.select,Cell.part,h]

theorem store1 (h : k < n) (eq : outside a b k 1) :
    (scalarBuffer n a).replace [k] (Scalar.item (b k)) = scalarBuffer n b := by
  simp only [scalarBuffer,Cell.replace,ite_eq_left h]
  congr 1
  funext j
  split
  · subst j
    rfl
  · rw [eq j (by omega)]

theorem read8 (align : k % 8 = 0) (h : k+8 ≤ n) :
    (wideBuffer n a).select [k/8] = octet a k := by
  simp [wideBuffer,Cell.select,Cell.part,show k/8 < n/8 by omega,show 8*(k/8) = k by omega]

theorem store8 (align : k % 8 = 0) (h : k+8 ≤ n) (eq : outside a b k 8) :
    (wideBuffer n a).replace [k/8] (octet b k) = wideBuffer n b := by
  simp only [wideBuffer,Cell.replace,ite_eq_left (show k/8 < n/8 by omega)]
  congr 1
  funext j
  split
  · rw [show 8*j = k by omega]
  · unfold octet
    rw [chunk_eq (a := a) (b := b) (i := 8*j) (fun i _ _ => eq i (by omega)),
        chunk_eq (a := a) (b := b) (i := 8*j+4) (fun i _ _ => eq i (by omega))]

theorem read4 (align : k % 4 = 0) (full : n % 8 = 0) (h : k+4 ≤ n) :
    (wideBuffer n a).select (lane k) = packed (chunk a k) := by
  simp only [wideBuffer,lane,Cell.select,List.foldl_cons,List.foldl_nil,Cell.part,
    ite_eq_left (show k/8 < n/8 by omega)]
  rcases (show k/4%2 = 0 ∨ k/4%2 = 1 by omega) with c|c
  · rw [c,show 8*(k/8) = k by omega]
    rfl
  · rw [c,octet,show 8*(k/8)+4 = k by omega]
    rfl

theorem two_left (x y z : V) : (two x y).replace [0] z = two z y := by
  simp [two,Cell.replace]
  funext i
  split <;> simp_all

theorem two_right (x y z : V) : (two x y).replace [1] z = two x z := by
  simp [two,Cell.replace]
  funext i
  split_ifs <;> first | rfl | omega

theorem store4 (align : k % 4 = 0) (full : n % 8 = 0) (h : k+4 ≤ n)
    (eq : outside a b k 4) :
    (wideBuffer n a).replace (lane k) (packed (chunk b k)) = wideBuffer n b := by
  unfold wideBuffer lane
  rw [Cell.replace,ite_eq_left (show k/8 < n/8 by omega)]
  congr 1
  funext j
  dsimp only
  split
  · subst j
    rcases (show k/4%2 = 0 ∨ k/4%2 = 1 by omega) with c|c
    · rw [c,show 8*(k/8) = k by omega,octet,two_left,
          chunk_eq (a := a) (b := b) (i := k+4) (fun i _ _ => eq i (by omega))]
      rfl
    · rw [c,octet,two_right,octet,show 8*(k/8)+4 = k by omega,
          chunk_eq (a := a) (b := b) (i := 8*(k/8)) (fun i _ _ => eq i (by omega))]
  · unfold octet
    rw [chunk_eq (a := a) (b := b) (i := 8*j) (fun i _ _ => eq i (by omega)),
        chunk_eq (a := a) (b := b) (i := 8*j+4) (fun i _ _ => eq i (by omega))]

end Prime
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
