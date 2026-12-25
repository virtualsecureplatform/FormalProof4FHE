module
public import FormalProof4FHE.TFHE.PBSHistoryExcess
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit

variable (s : Setup stock) (t : Twiddles) (w : Sample)
def path (c : Cipher) := trial (withRing s w.1) t w.2.2 c w.2.1

/-- Retain the exact rounded angle, including a possible carry to 2048. -/
abbrev Code := Fin 2048 × (RoundIdx → ℤ)
def code (c : Cipher) : Code :=
  (cell (path s t w c),angle (path s t w c).addr)

theorem same_step (r : RowWords) (a b : AddressData stock)
    (h : angle a = angle b) (hk : a.key = b.key)
    (i : RoundIdx) (old : Stored) (u : Block) :
    Primitive.advance t s (keyErrors r) a i old u =
      Primitive.advance t s (keyErrors r) b i old u := by
  have he := congrFun h i
  unfold angle at he
  have hd : Fourier.digits a i old = Fourier.digits b i old := by
    funext z
    simp only [Fourier.digits,difference,he]
  simp only [Primitive.advance,cmuxStep,backend,Numerical.backend,Library.numerical,
    Library.error,skip,hd,Fourier.digits,difference,he,hk]
  rfl

theorem response_state (x : Cipher) :
    responseAt s t w x = extractCipher ((path s t w x).state w.1 stock.n) := by
  rw [responseAt,Native.accumulator_eq _ _ admissible (by decide +kernel) (by decide +kernel),
    ← (t.library stock).accumulator_eq _ admissible (accuracy t) Projected.allowance,
    Numerical.accumulator_eq]
  rfl

set_option maxHeartbeats 120000 in
theorem same_response (x y : Cipher) (h : code s t w x = code s t w y) :
    responseAt s t w x = responseAt s t w y := by
  rw [response_state,response_state]
  apply congrArg extractCipher
  unfold code at h
  obtain ⟨hc,ha⟩ := Prod.mk.inj h
  refine state_congr w.1 (path s t w x) (path s t w y) rfl hc ?_
  intro i old u
  exact same_step (withRing s w.1) t w.2.2 (path s t w x).addr (path s t w y).addr
    ha (Eq.trans (show (path s t w x).addr.key = s.key from rfl)
      (show s.key = (path s t w y).addr.key from rfl)) i old u

variable (p : ℕ → Bool) (f : ℕ → Cipher)
def history : List Op → List (Bool × Code)
  | [] => []
  | o::os => (logic p (o::os) 0,code s t w (request s t f w os o)) :: history os

theorem old_response (os : List Op) (h : ¬ fails s t p f os w)
    (b : Bool) (x : Cipher) (hx : (b,code s t w x) ∈ history s t w p f os) :
    inside s (responseAt s t w x) b := by
  induction os with
  | nil => simp [history] at hx
  | cons o os ih =>
    rw [history,List.mem_cons] at hx
    rcases hx with he|he
    · obtain ⟨hb,hc⟩ := Prod.mk.inj he
      rw [hb,same_response s t w _ _ hc,← response_eq]
      by_contra hn
      exact h ⟨0,hn⟩
    exact ih (fun ⟨i,hi⟩ => h ⟨i+1,hi⟩) he

theorem new_code (os : List Op) (o : Op) (h : ¬ fails s t p f os w)
    (hf : localFail s t p f os o w) :
    (logic p (o::os) 0,code s t w (request s t f w os o)) ∉ history s t w p f os := by
  intro he
  apply hf.2.2
  unfold ok
  rw [response_eq]
  exact old_response s t w p f os h _ _ he

def chain (d : ℕ) : List Op := List.replicate d (0,0)
theorem chain_step (d : ℕ) : chain (d+1) = (0,0)::chain d := List.replicate_succ

def tag (d : ℕ) :=
  (logic p (chain (d+1)) 0,code s t w (request s t f w (chain d) (0,0)))

def top (d : ℕ) := (logic p (chain d) 0,wires s t f (chain d) w 0)

theorem next_top (d : ℕ) :
    top s t w p f (d+1) =
      ((tag s t w p f d).1,responseAt s t w (request s t f w (chain d) (0,0))) := by
  unfold top tag
  rw [chain_step,response_eq]

theorem recur {d e : ℕ} (h : tag s t w p f d = tag s t w p f e) (k : ℕ) :
    top s t w p f (d+1+k) = top s t w p f (e+1+k) := by
  induction k with
  | zero =>
    rw [Nat.add_zero,Nat.add_zero,next_top,next_top]
    unfold tag at h
    obtain ⟨hb,hc⟩ := Prod.mk.inj h
    exact congrArg₂ Prod.mk hb (same_response s t w (request s t f w (chain d) (0,0))
      (request s t f w (chain e) (0,0)) hc)
  | succ k ih =>
    let step := fun q : Bool × Cipher =>
      (Gate.nand.truth q.1 q.1, responseAt s t w (Native.combine .nand q.2 q.2))
    have he (n : ℕ) : top s t w p f (n+1) = step (top s t w p f n) := by
      rw [next_top]
      unfold tag
      rw [chain_step]
      rfl
    exact (he (d+1+k)).trans ((congrArg step ih).trans (he (e+1+k)).symm)

theorem earlier {d e : ℕ} (h : ¬ fails s t p f (chain e) w) (hle : d ≤ e) :
    ¬ fails s t p f (chain d) w := by
  induction hle with
  | refl => exact h
  | step _ ih =>
    rw [chain_step] at h
    exact ih (fun ⟨i,hi⟩ => h ⟨i+1,hi⟩)

/-- A safe prefix and a return to a previous labeled rotation code certify
every later register, with the original key and no distributional premise. -/
theorem forever {d e : ℕ} (hlt : d < e)
    (hs : ¬ fails s t p f (chain e) w)
    (hr : tag s t w p f d = tag s t w p f e) (m : ℕ) :
    ¬ fails s t p f (chain m) w := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m ≤ e
    · exact earlier s t w p f hs hm
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show e+1 ≤ m by omega)
    have ht := recur s t w p f hr k
    rintro ⟨i,hi⟩
    cases i with
    | zero =>
      have ho : ok s t p f (chain (d+1+k)) w 0 := by
        by_contra hn
        exact ih (d+1+k) (by omega) ⟨0,hn⟩
      apply hi
      change inside s (top s t w p f (e+1+k)).2 (top s t w p f (e+1+k)).1
      rw [← ht]
      exact ho
    | succ i =>
      rw [show e+1+k = e+k+1 by omega,chain_step] at hi
      exact ih (e+k) (by omega) ⟨i,hi⟩

/-- A first error rules out all returns up to and including the failing gate. -/
theorem distinct {m : ℕ} (hp : ¬ fails s t p f (chain m) w)
    (hf : localFail s t p f (chain m) (0,0) w) :
    Set.InjOn (tag s t w p f) (Set.Iic m) := by
  have h : ∀ a b, a < b → b ≤ m → tag s t w p f a ≠ tag s t w p f b := by
    intro a b hab hb he
    have hn := forever s t w p f hab (earlier s t w p f hp hb) he (m+1)
    rw [chain_step] at hn
    exact hn ⟨0,hf.2.2⟩
  intro a ha b hb he
  exact le_antisymm (le_of_not_gt fun hn => h b a hn ha he.symm)
    (le_of_not_gt fun hn => h a b hn hb he)

/-- The last unaccounted case after both methods, written as a local event. -/
def unresolved (os : List Op) (o : Op) :=
  ¬ direct os o ∧ ¬ fails s t p f os w ∧ localFail s t p f os o w ∧
    ¬ test s t p f os o w ∧ ¬ counted s t p f os o w ∧
    (logic p (o::os) 0,code s t w (request s t f w os o)) ∉ history s t w p f os

variable {n : ℕ} (bits : Fin (n+1) → Bool) (v : Batch (n+1))

theorem witness (os : List Op) (h : excess t bits os v) :
    ∃ pre o tail, os = pre ++ (o::tail) ∧
      unresolved (secret v.1) t v.2.2 (Shared.Circuit.source bits)
        (inputs bits v.1 v.2.1) tail o := by
  obtain ⟨⟨hk,hi,hp⟩,he⟩ := h
  have hn : ¬ additional (secret v.1) t (Shared.Circuit.source bits)
      (inputs bits v.1 v.2.1) os v.2.2 := fun ha => he ⟨hk,ha⟩
  clear he
  induction os with
  | nil => exact False.elim hp
  | cons o os ih =>
    rw [additional] at hn
    rw [pending] at hp
    rcases hp with h|⟨hd,_,hs,hf,ht⟩
    · obtain ⟨pre,u,tail,eq,hx⟩ := ih h (not_or.mp hn).1
      exact ⟨o::pre,u,tail,by rw [eq];rfl,hx⟩
    exact ⟨[],o,os,rfl,hd,hs,hf,ht,fun hx => hn (Or.inr ⟨hd,hf,hx⟩),
      new_code _ _ _ _ _ _ _ hs hf⟩

def transient (d : ℕ) :=
  let z := secret v.1
  let l := Shared.Circuit.source bits
  let u := inputs bits v.1 v.2.1
  ∃ m < d, unresolved z t v.2.2 l u (chain m) (0,0) ∧
    Set.InjOn (tag z t v.2.2 l u) (Set.Iic m)

theorem chain_witness (d : ℕ) (h : excess t bits (chain d) v) : transient t bits v d := by
  obtain ⟨pre,o,tail,he,hu⟩ := witness t bits v _ h
  have hall : ∀ a ∈ o::tail, a = ((0,0) : Op) := by
    intro a ha
    have hm : a ∈ chain d := he.symm ▸ List.mem_append_right pre ha
    exact (List.eq_of_mem_replicate hm)
  have ho := hall o List.mem_cons_self
  subst o
  have ht : tail = chain tail.length := by
    symm
    exact (List.eq_replicate_iff.mpr ⟨rfl,fun a h => hall a (List.mem_cons_of_mem _ h)⟩).symm
  have hl := congrArg List.length he
  simp only [chain,List.length_replicate,List.length_append,List.length_cons] at hl
  rw [ht] at hu
  exact ⟨tail.length,by omega,hu,distinct _ _ _ _ _ hu.2.1 hu.2.2.1⟩

theorem chain_count (d : ℕ) : feedbackCount (chain (d+1)) = d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [chain_step,feedbackCount,ih]
    simp [chain]

theorem chain_bound (rows : RowLaws stock) (d : ℕ) (bits₁ : Fin 1 → Bool) :
    (stockLaw rows 1).real (Set.ofPred (failed t bits₁ (chain (d+1)))) ≤
      ((d:ℝ)+1) * (2973/2^53) + d * (4921/2^53) +
        (stockLaw rows 1).real {u | transient t bits₁ u (d+1)} := by
  have hl : (chain (d+1)).length = d+1 := List.length_replicate
  have he := excess_bound t bits₁ rows (chain (d+1)) (by omega) (by omega)
  rw [hl,Nat.cast_succ,chain_count] at he
  refine he.trans (add_le_add_right (measureReal_mono ?_) _)
  exact fun u hu => chain_witness t bits₁ u (d+1) hu

end Circuit
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
