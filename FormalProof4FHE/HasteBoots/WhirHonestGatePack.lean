module
public import FormalProof4FHE.HasteBoots.WhirHonestGateSpan

@[expose] public section
/-! Pack mixed literal and hidden digits in the order used by the PBS compiler. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestGatePack
open WhirHonestGateSpan (Span append uniform hidden place placed)
open WhirPbsEmit (Block join Wire batch emit equate)
open WhirPbsCompiler (both finish)
open WhirPbsRows (Key State Ciphertext)
open WhirAuxBuilder (Linear)
open WhirPbsWord (fill)
open WhirOtp (Memory)
open NativeFields (Goldilocks)
noncomputable section

variable {m n l d : ℕ}

def count : {k : ℕ} → (Fin k → Wire m) → ℕ
  | 0, _ => 0
  | _+1, f => hidden (f 0) + count (fun i => f i.succ)

def pack : {k : ℕ} → ℕ → (Fin k → Wire m) → Fin k → Wire m
  | 0, _, _ => Fin.elim0
  | _+1, s, f => Fin.cons (place s (f 0)) (pack (s + 65 * hidden (f 0)) (fun i => f i.succ))

theorem digits (a : Memory) (s : ℕ) (f : Fin n → Wire m) (x : Fin n → Linear m)
    (v : Fin n → Goldilocks) (room : s + 65 * count f ≤ m+1) :
    Span (batch fun i => emit (x i) (fill a (v i) (pack s f i))) s
      (65 * count f) (n + 66 * count f) := by
  induction n generalizing s with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [count] at room ⊢
    have front := placed a (v 0) (x 0) s (f 0) (by omega)
    have rest := ih (s + 65 * hidden (f 0)) (fun i => f i.succ) (fun i => x i.succ)
      (fun i => v i.succ) (by omega)
    have eq (b : Fin (n+1) → Block m) : batch b = join (b 0) (batch fun i => b i.succ) := by
      simp only [batch,join,List.ofFn_succ,List.flatMap_cons]
    rw [eq]
    simp only [pack,Fin.cons_zero,Fin.cons_succ]
    convert append front rest using 1 <;> omega

def pairCount (f : Bool → Fin n → Wire m) := count (f false) + count (f true)

def pair (s : ℕ) (f : Bool → Fin n → Wire m) : Bool → Fin n → Wire m
  | false => pack s (f false)
  | true => pack (s + 65 * count (f false)) (f true)

theorem sides (a : Memory) (s : ℕ) (f : Bool → Fin n → Wire m)
    (x : Bool → Fin n → Linear m) (v : Bool → Fin n → Goldilocks)
    (room : s + 65 * pairCount f ≤ m+1) :
    Span (both fun h i => emit (x h i) (fill a (v h i) (pair s f h i))) s
      (65 * pairCount f) (2*n + 66 * pairCount f) := by
  unfold pairCount at room ⊢
  have left := digits a s (f false) (x false) (v false) (by omega)
  have right := digits a (s + 65 * count (f false)) (f true) (x true) (v true) (by omega)
  unfold both
  convert append left right using 1 <;> first | rfl | omega

private theorem linear (s : ℕ) (f : Fin n → Block m)
    (eq : ∀ i, Span (f i) s 0 1) : Span (batch f) s 0 n := by
  simpa only [Nat.mul_zero,Nat.mul_one] using
    uniform f s 0 1 (by simpa only [Nat.mul_zero,Nat.add_zero] using eq)

theorem outputs (s : ℕ) (x y : Bool → Fin n → Linear m) :
    Span (both fun h i => equate (x h i) (y h i)) s 0 (2*n) := by
  rw [two_mul]
  exact append (linear s _ fun _ => ⟨rfl,rfl⟩) (linear (s+0) _ fun _ => ⟨rfl,rfl⟩)

theorem last [NeZero n] (bits : ℕ) (key : Key n l) (shape : d ≤ n) (w : State m n)
    (out : Ciphertext d) (a : Memory) (s : ℕ) (f : Fin n → Wire m)
    (v : Fin n → Goldilocks) (room : s + 65 * count f ≤ m+1) :
    Span (finish bits key shape w out (fun i => fill a (v i) (pack s f i))) s
      (65 * count f) (n + 66 * count f + (d+1)) := by
  unfold finish
  refine append (digits a s f (fun i => WhirAuxBuilder.scale (-1) (w false i)) v room)
    (h := 0) (append (linear _ _ ?_) (h := 0) (t := 1) ⟨rfl,rfl⟩)
  intro i
  split <;> exact ⟨rfl,rfl⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestGatePack
