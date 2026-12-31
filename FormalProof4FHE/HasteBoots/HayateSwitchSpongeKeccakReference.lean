module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeKeccakStream
@[expose] public section
/-! An executable SHAKE256 reference for interoperability tests.
Each round materializes all 25 words before the next round reads them.
The stream theorem relates every requested byte to the scalar specification
used in the proof of the extracted vector implementation. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source.Sponge.Keccak
open InputIndexedOracle (Byte)
open Wire
namespace Reference

set_option maxHeartbeats 1200000
set_option maxRecDepth 29000

abbrev Words := _root_.Vector Word 25

def asLane (s : Words) : Lane Word := fun i => s[i.val]

def evalRound (s : Words) (c : ℕ) : Words := _root_.Vector.ofFn (round (asLane s) c)

def evalF (s : Words) := constants.foldl evalRound s

def evalBlock (s : Words) (xs : Bytes) :=
  evalF (_root_.Vector.ofFn fun w => if w.val < 17 then
    s[w.val] ^^^ decode (pageWord xs w.val) else s[w.val])

def absorb (s : Words) (xs : Bytes) : Words :=
  if xs.length < 136 then evalBlock s (pad xs)
  else absorb (evalBlock s (xs.take 136)) (xs.drop 136)
termination_by xs.length
decreasing_by simp only [List.length_drop]; omega

def initial (xs : Bytes) : Words := absorb (_root_.Vector.replicate 25 0) xs

def octet (s : Words) (i : Fin 136) : Byte :=
  encode (s[i.val/8]'(by omega)) ⟨i.val%8,by omega⟩

def pages (s : Words) : ℕ → Bytes
  | 0 => []
  | n+1 => List.ofFn (octet s) ++ pages (evalF s) n

def squeeze (xs : Bytes) (n : ℕ) : Bytes :=
  (pages (initial xs) ((n+135)/136)).take n

theorem round_eq (s : Words) (c : ℕ) : asLane (evalRound s c) = round (asLane s) c := by
  funext i
  exact _root_.Vector.getElem_ofFn i.isLt

theorem fold_eq (s : Words) (cs : List ℕ) :
    asLane (cs.foldl evalRound s) = cs.foldl round (asLane s) := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih => rw [List.foldl_cons,List.foldl_cons,ih,round_eq]

theorem permute_eq (s : Words) : asLane (evalF s) = f1600 (asLane s) := fold_eq s constants

theorem block_eq (s : Words) (xs : Bytes) :
    asLane (evalBlock s xs) = kernel.absorb (asLane s) xs := by
  rw [evalBlock,permute_eq]
  apply congrArg f1600
  funext i
  unfold asLane
  rw [_root_.Vector.getElem_ofFn]
  rfl

theorem absorb_eq (s : Words) (xs : Bytes) :
    asLane (absorb s xs) = paddedState (asLane s) xs := by
  rw [absorb,paddedState]
  split
  · exact block_eq _ _
  rw [absorb_eq,block_eq]
termination_by xs.length
decreasing_by simp only [List.length_drop]; omega

theorem initial_eq (xs : Bytes) : asLane (initial xs) = page xs 0 := by
  rw [initial,absorb_eq,page_zero]
  congr 1
  funext i
  exact _root_.Vector.getElem_replicate i.isLt

theorem length (s : Words) (k : ℕ) : (pages s k).length = k*136 := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => rw [pages,List.length_append,List.length_ofFn,ih]; omega

theorem bytes {s : Words} {xs : Bytes} {p : ℕ} (state : asLane s = page xs p)
    (k i : ℕ) (h : i < (pages s k).length) :
    (pages s k)[i] = output xs (p*136+i) := by
  induction k generalizing s p i with
  | zero => simp [pages] at h
  | succ k ih =>
    simp only [pages] at h ⊢
    by_cases small : i < 136
    · rw [List.getElem_append_left (by simpa using small),List.getElem_ofFn,output]
      have div : (p*136+i)/136 = p := by omega
      have rem : (p*136+i)%136 = i := by omega
      rw [div,← state]
      unfold octet
      have eq : (⟨(p*136+i)%136/8,by omega⟩ : Fin 25) = ⟨i/8,by omega⟩ :=
        Fin.ext (by simp only [rem])
      rw [eq]
      have eq₀ : (⟨(p*136+i)%8,by omega⟩ : Fin 8) = ⟨i%8,by omega⟩ := Fin.ext (by dsimp; omega)
      rw [eq₀]
      rfl
    rw [List.getElem_append_right (by rw [List.length_ofFn]; omega)]
    have step : asLane (evalF s) = page xs (p+1) := by rw [permute_eq,state,page_next]
    rw [ih step]
    congr 1
    rw [List.length_ofFn]
    omega

theorem squeeze_eq (xs : Bytes) (n : ℕ) :
    squeeze xs n = List.ofFn (fun i : Fin n => output xs i.val) := by
  unfold squeeze
  apply List.ext_getElem
  · rw [List.length_take,length,List.length_ofFn]
    omega
  intro i hi _
  rw [List.getElem_take,List.getElem_ofFn]
  have range : i < (pages (initial xs) ((n+135)/136)).length := by
    rw [List.length_take] at hi
    omega
  simpa only [Nat.zero_mul,Nat.zero_add] using bytes (initial_eq xs) _ _ range

theorem hash_eq (xs : Bytes) : squeeze xs 64 = List.ofFn (shake256 xs) := by
  rw [squeeze_eq,digest_eq]

end Reference
end FormalProof4FHE.HasteBoots.HayateSwitch.Source.Sponge.Keccak
