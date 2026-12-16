module
public import FormalProof4FHE.HasteBoots.WhirHonestGatePack

@[expose] public section
/-! Lay out the PBS multiplication gates from the length of the actual
control schedule, including when zero rotations are skipped. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestGateLayout
open WhirHonestGateSpan (Span append)
open WhirHonestGatePack (count pack pairCount pair sides outputs last)
open WhirPbsHonest (Wiring layout honest)
open WhirPbsCompiler (rounds compile)
open WhirPbsRelation (Claim schedule)
open WhirPbsRows (State)
open WhirPbsRotation (difference update)
open WhirPbsEmit (source)
open WhirOtp (Memory)
open NativeFields (goldilocksModulus)
open NativeBlindRotation (Controls)
noncomputable section

variable {m n l : ℕ} (w : Wiring m n) (s : ℕ)

def offset : ℕ → ℕ
  | 0 => s
  | j+1 => offset j + 65 * pairCount (w.digits j)

def words (j : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => pairCount (w.digits j) + words (j+1) k

theorem end_offset (j k : ℕ) :
    offset w s (j+k) = offset w s j + 65 * words w j k := by
  induction k generalizing j with
  | zero => simp [words]
  | succ k ih =>
    rw [show j + (k+1) = (j+1)+k by omega,ih,offset,words]
    omega

def allocate (k : ℕ) : Wiring m n :=
  {w with digits := fun j => pair (offset w s j) (w.digits j)
          finalDigits := pack (offset w s k) w.finalDigits}

private theorem path (k : ℕ) (a : Memory) (bits : ℕ)
    (keys : Controls goldilocksModulus n l) (j : ℕ) (x : State m n)
    (b : WhirPbsCompiler.Layout m n)
    (filled : ∀ i, ∃ v : Bool → Fin n → NativeFields.Goldilocks,
      b.digits i = WhirPbsWitness.inputs a v ((allocate w s k).digits i))
    (room : offset w s j + 65 * words w j keys.length ≤ m+1) :
    Span (rounds b bits keys j x).1 (offset w s j) (65 * words w j keys.length)
      (4*n*keys.length + 66 * words w j keys.length) := by
  induction keys generalizing j x with
  | nil => simp only [rounds,List.length_nil,words,Nat.mul_zero]; exact ⟨rfl,rfl⟩
  | cons head rest ih =>
    obtain ⟨key,e⟩ := head
    rw [List.length_cons,words] at room ⊢
    have eq : offset w s (j+1) = offset w s j + 65 * pairCount (w.digits j) := rfl
    have tail := ih (j+1) (b.state j) (by rw [eq]; omega)
    rw [eq] at tail
    obtain ⟨v,hv⟩ := filled j
    have front := sides a (offset w s j) (w.digits j) (difference e x) v (by omega)
    have back := outputs (offset w s j + 65 * pairCount (w.digits j)) (b.state j)
      (update bits key x (fun h i => source (b.digits j h i)))
    rw [rounds]
    dsimp only
    rw [hv] at back ⊢
    convert append front (append back tail) using 1 <;> first | rfl | ring

variable (x : Claim) (src : Wiring m x.n)

def steps :=
  let _ := x.nz
  let front := NativePublic.frontend (n := x.n) x.stride x.input.1 x.input.2
  (schedule src.skipZero (NativePBS.controls x.key front)).length

def total := words src 0 (steps x src) + count src.finalDigits
def gates := 65 * total x src
def rows := 4*x.n*steps x src + x.n + x.d + 1 + 66 * total x src

def wiring := allocate src s (steps x src)

private theorem move {b : WhirPbsEmit.Block m} {i j g r : ℕ}
    (h : Span b i g r) (eq : i = j) : Span b j g r := eq ▸ h

theorem compiled (a : Memory) (room : s + gates x src ≤ m+1) :
    Span (compile x (honest x a (wiring s x src))) s (gates x src) (rows x src) := by
  let _ := x.nz
  let front := NativePublic.frontend (n := x.n) x.stride x.input.1 x.input.2
  let keys := schedule src.skipZero (NativePBS.controls x.key front)
  let start := NativePBS.initial front
  let b := honest x a (wiring s x src)
  let br := rounds b x.brBits keys 0 (WhirPbsRotation.initial start)
  have endEq : offset src s keys.length = s + 65 * words src 0 keys.length := by
    simpa only [Nat.zero_add,offset] using end_offset src s 0 keys.length
  change s + 65 * (words src 0 keys.length + count src.finalDigits) ≤ m+1 at room
  have left := path src s keys.length a x.brBits keys 0 (WhirPbsRotation.initial start) b
    (fun i => ⟨(WhirPbsHonest.trace x.brBits keys start i).1,rfl⟩) (by rw [offset]; omega)
  have right := last x.ksBits x.key.switching x.shape (WhirPbsRotation.bias br.2) x.output
    a (offset src s keys.length) src.finalDigits
    (fun i => (-NativePBS.bias (NativeBlindRotation.run x.brBits keys start) false) i)
    (by rw [endEq]; omega)
  rw [offset] at left
  have atEnd := move right endEq
  change Span _ s (65 * (words src 0 keys.length + count src.finalDigits))
    (4*x.n*keys.length + x.n + x.d + 1 + 66 * (words src 0 keys.length + count src.finalDigits))
  convert append left atEnd using 1 <;> first | rfl | omega

end
end FormalProof4FHE.HasteBoots.WhirHonestGateLayout
