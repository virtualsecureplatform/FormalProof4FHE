module
public import FormalProof4FHE.HasteBoots.WhirPbsHonest

@[expose] public section
/-! Track the exact gate interval and linear row count of PBS blocks.
Renumber only multiplication outputs. The original pad offsets stay fixed. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestGateSpan
open WhirPbsEmit (Block join Wire batch bit emit)
open WhirAuxBuilder (Linear MulRow)
open WhirPbsWord (fill)
open WhirOtp (Memory)
open NativeFields (Goldilocks)
noncomputable section

variable {m n : ℕ}

structure Span (b : Block m) (start gates rows : ℕ) : Prop where
  indices : b.mul.map (fun p => p.idx.val) = List.range' start gates
  length : b.rows.length = rows

theorem append {a b : Block m} {s g h r t : ℕ}
    (x : Span a s g r) (y : Span b (s+g) h t) : Span (join a b) s (g+h) (r+t) := by
  constructor
  · simp only [join,List.map_append,x.indices,y.indices]
    simpa only [Nat.one_mul] using (List.range'_append (s := s) (m := g) (n := h) (step := 1))
  · simp only [join,List.length_append,x.length,y.length]

theorem uniform (f : Fin n → Block m) (s g r : ℕ)
    (ok : ∀ i, Span (f i) (s+i.val*g) g r) : Span (batch f) s (n*g) (n*r) := by
  induction n generalizing s with
  | zero => exact ⟨by simp [batch],by simp [batch]⟩
  | succ n ih =>
    have first : Span (f 0) s g r := by simpa using ok 0
    have rest := ih (fun i => f i.succ) (s+g) (by
      intro i
      simpa only [Fin.val_succ,Nat.succ_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
        ok i.succ)
    rw [Nat.succ_mul,Nat.succ_mul,Nat.add_comm _ g,Nat.add_comm _ r]
    have eq : batch f = join (f 0) (batch fun i => f i.succ) := by
      simp only [batch,join,List.ofFn_succ,List.flatMap_cons]
    rw [eq]
    exact append first rest

def hidden : Wire m → ℕ
  | .literal _ => 0
  | .hidden _ _ => 1

def place (s : ℕ) : Wire m → Wire m
  | .literal x => .literal x
  | .hidden ps p =>
    if h : s + 65 ≤ m+1 then
      .hidden (fun i => {ps i with idx := ⟨s+i.val,by omega⟩}) {p with idx := ⟨s+64,by omega⟩}
    else .hidden ps p

private theorem word (x : Linear m) (ps : Fin 64 → MulRow m) (p : MulRow m)
    (s : ℕ) (bits : ∀ i, (ps i).idx.val = s+i.val) (last : p.idx.val = s+64) :
    Span (emit x (.hidden ps p)) s 65 67 := by
  have front : Span (batch fun i => bit (ps i)) s 64 64 := by
    apply uniform (n := 64) _ _ 1 1
    intro i
    exact ⟨by simp [bit,WhirPbsEmit.square,bits,List.range'_succ],rfl⟩
  unfold emit
  refine append front (h := 1) (t := 3) ?_
  exact ⟨by simp [last,List.range'_succ],rfl⟩

theorem placed (a : Memory) (v : Goldilocks) (x : Linear m) (s : ℕ) (w : Wire m)
    (room : s + 65 * hidden w ≤ m+1) :
    Span (emit x (fill a v (place s w))) s (65 * hidden w) (1 + 66 * hidden w) := by
  cases w with
  | literal => exact ⟨rfl,rfl⟩
  | hidden ps p =>
    have h : s + 65 ≤ m+1 := room
    rw [place,dite_eq_left h,fill]
    exact word x _ _ s (fun _ => rfl) rfl

end
end FormalProof4FHE.HasteBoots.WhirHonestGateSpan
