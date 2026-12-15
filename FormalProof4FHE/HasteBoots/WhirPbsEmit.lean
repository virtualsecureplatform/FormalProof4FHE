module
public import FormalProof4FHE.HasteBoots.WhirPbsRelation

@[expose] public section
/-! Emit a patch for a sequence of PBS constraints. Hidden bit gates
square a single cell, so each bit needs just one linear output link. -/
namespace FormalProof4FHE.HasteBoots.WhirPbsEmit
open WhirAuxBuilder
open WhirGateLayout (Circuit)
open WhirRadixRows (Source Linked Equal sub slice)
open WhirPulled (lift)
open WhirGoldFour (K)
noncomputable section

structure Block (m : ℕ) where
  mul : List (MulRow m)
  rows : List (Linear m)

variable {m r k n : ℕ} {c : Circuit r m k}

def Present (c : Circuit r m k) (b : Block m) :=
  (∀ p ∈ b.mul, c.gates p.idx = gate p) ∧
  (∀ x ∈ b.rows, ∃ j, c.equations j = x.row)

def patch (b : Block m) (pos : Fin b.rows.length → Fin r) :
    Patch (Fin b.mul.length) (Fin b.rows.length) r m :=
  ⟨b.mul.get,pos,b.rows.get⟩

theorem installed (b : Block m) (pos : Fin b.rows.length → Fin r)
    (l : WhirMultiplicity.Lookup r m k) (ok : WhirAuxBuilder.Disjoint (patch b pos) l) :
    Present (WhirMultiplicity.circuit (install (patch b pos) l)) b := by
  constructor
  · intro p hp
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp
    exact installed_gate _ _ ok i
  · intro x hx
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hx
    exact ⟨pos j,installed_row _ _ ok j⟩

def join (b d : Block m) : Block m := ⟨b.mul ++ d.mul,b.rows ++ d.rows⟩

theorem split {b d : Block m} (h : Present c (join b d)) : Present c b ∧ Present c d :=
  ⟨⟨fun p hp => h.1 p (List.mem_append_left _ hp),fun x hx => h.2 x (List.mem_append_left _ hx)⟩,
   ⟨fun p hp => h.1 p (List.mem_append_right _ hp),fun x hx => h.2 x (List.mem_append_right _ hx)⟩⟩

def batch (f : Fin n → Block m) : Block m :=
  ⟨(List.ofFn f).flatMap Block.mul,(List.ofFn f).flatMap Block.rows⟩

theorem atIndex {f : Fin n → Block m} (h : Present c (batch f)) (i : Fin n) :
    Present c (f i) := by
  have mem : f i ∈ List.ofFn f := List.mem_ofFn.mpr ⟨i,rfl⟩
  exact ⟨fun p hp => h.1 p (List.mem_flatMap.mpr ⟨_,mem,hp⟩),
    fun x hx => h.2 x (List.mem_flatMap.mpr ⟨_,mem,hx⟩)⟩

def equate (x y : Linear m) : Block m := ⟨[],[sub x y]⟩

theorem equality {x y : Linear m} (h : Present c (equate x y)) : Equal c x y :=
  .inr (h.2 _ List.mem_cons_self)

def square (p : MulRow m) : MulRow m := { p with right := p.left }

def bit (p : MulRow m) : Block m :=
  ⟨[square p],[sub (cell p.left) (output (square p))]⟩

theorem boolean {p : MulRow m} (h : Present c (bit p)) :
    WhirRadixRows.Bit c (cell p.left) :=
  .inr (.inr ⟨square p,h.1 _ List.mem_cons_self,.inl rfl,.inl rfl,.inr (h.2 _ List.mem_cons_self)⟩)

inductive Wire (m : ℕ) where
  | literal (x : NativeFields.Goldilocks)
  | hidden (bits : Fin 64 → MulRow m) (guard : MulRow m)

def word (bits : Fin 64 → MulRow m) : WhirRadixRows.Word m := fun i => cell (bits i).left

def source : Wire m → Source m
  | .literal y => .literal y
  | .hidden bits _ => .hidden (word bits)

def emit (x : Linear m) : Wire m → Block m
  | .literal y => equate x (constant (lift y))
  | .hidden bits p =>
    let w := word bits
    let gap := sub (constant ((4294967295 : ℕ) : K)) (slice w 32 32)
    join (batch fun i => bit (bits i))
      ⟨[p],[sub x (slice w 0 64),sub gap (cell p.left),sub (slice w 0 32) (output p)]⟩

theorem linked {x : Linear m} {w : Wire m} (h : Present c (emit x w)) :
    Linked c x (source w) := by
  cases w with
  | literal y => exact equality h
  | hidden bits p =>
    obtain ⟨s,t⟩ := split h
    exact ⟨.inr (t.2 _ List.mem_cons_self),fun i => boolean (atIndex s i),
      cell p.right,p,t.1 _ List.mem_cons_self,.inr (t.2 _ (by simp)),.inl rfl,
      .inr (t.2 _ (by simp))⟩

theorem hidden_size (x : Linear m) (bits : Fin 64 → MulRow m) (p : MulRow m) :
    let b := emit x (.hidden bits p)
    b.mul.length = 65 ∧ b.rows.length = 67 := by
  have sizes (l : List (Block m)) (h : ∀ b ∈ l, b.mul.length = 1 ∧ b.rows.length = 1) :
      (l.flatMap Block.mul).length = l.length ∧ (l.flatMap Block.rows).length = l.length := by
    induction l with
    | nil => simp
    | cons b l ih =>
      obtain ⟨u,v⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
      obtain ⟨s,t⟩ := h b List.mem_cons_self
      simp [s,t,u,v,Nat.add_comm]
  have eq := sizes (List.ofFn fun i => bit (bits i)) (by
    intro b hb
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
    exact ⟨rfl,rfl⟩)
  simp only [emit,join,batch,List.length_append,eq.1,eq.2,List.length_ofFn]
  exact ⟨rfl,rfl⟩

end
end FormalProof4FHE.HasteBoots.WhirPbsEmit
