module
public import FormalProof4FHE.HasteBoots.WhirPooledPost

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirPooledPrefix
open InputIndexedOracle MeasureTheory
open WhirHonestNativePublic (Trusted)
open WhirHonestNativeConfig (Context)
open WhirDynamicScript (Salt Bank Slot Op Reply issued bytes invalid bit)
open WhirDynamicGame (Entry Registry Realization Game advance decideReply)
open WhirDynamicLocal (packet decoder outage)
open WhirDynamicBinding (matchesPair)
open WhirDynamicCharge (price fault)
open WhirDynamicTrace (debit Failure)
open WhirHonestAdaptivePlan (value cost)
open WhirMultiFeedback (check)
open WhirMultiInteraction (view)
open WhirMultiObserve (Seen branch)
open WhirMultiComplete (Job)
open WhirMultiRegistration (Public)
open WhirHonestStreamEightyPublic (correct)
open OracleProgram (Program)
open WhirPooledLedger (bill alert fee problem admission)
open WhirPooledAverage (mean unitCost unitRate)
open WhirMultiRead (Tape)
open WhirDynamicScript (Plan)
open scoped Classical
noncomputable section

open WhirDynamicGame (project emit)
open WhirDynamicProject (predicted)
open WhirPooledPost (replace)

variable (t : Trusted) (c : Context) {n : ℕ} (z : Realization n)
    (i : Fin n) (s : Salt) (B : Bank)

local notation "Z" => replace z i s B
local notation "μ" => law.prod law

def clean (g : Game n) (d : Registry n) (W k : ℕ) : Set Tape :=
  {x | alert t c (Z x) i g d W ∧
    ¬ predicted (s,Function.update B s x) (project t c i z g d) k}

def safe (g : Game n) (d : Registry n) (W k : ℕ) :=
  μ (clean t c z i s B g d W k) ≤
    mean μ (fun x => bill t c (Z x) g d W i) * unitRate

variable (b ρ : ENNReal)

def affine (g : Game n) (d : Registry n) (W k : ℕ) :=
  μ (clean t c z i s B g d W k) ≤
    b + mean μ (fun x => bill t c (Z x) g d W i) * ρ

def continuation (G : ℕ) := ∀ (j : Job) (f : Reply → Game n) (d : Registry n)
    (W : ℕ) (plan : Plan), W ≤ G →
    μ {x | let p := packet t c j x.1
           outage t c j p.1 (plan s p) x.2 ∨ WhirPooledPost.loss t c z i s B j f d W x} ≤
      b + mean μ (fun x => 2 + WhirPooledPost.debit t c z i s B j f d W x) * ρ

theorem forward (l : Fin n) (op : Op) (f : Reply → Game n) (d : Registry n) (W k : ℕ)
    (r : Reply) (p k' : ℕ)
    (hr : ∀ x, decideReply t c (Z x l) (d l) op = r)
    (hp : ∀ x, fee t c (Z x l) (d l) op = p)
    (ok : ∀ x, ¬ (l = i ∧ problem t c (Z x l) (d l) op))
    (pred : ∀ x, predicted (s,Function.update B s x)
      (project t c i z (f r) (Function.update d l (advance (d l) op r))) k' →
      predicted (s,Function.update B s x) (project t c i z (.step l op f) d) k)
    (tail : affine t c z i s B b ρ (f r) (Function.update d l (advance (d l) op r)) (W-p) k') :
    affine t c z i s B b ρ (.step l op f) d W k := by
  refine (measure_mono ?_).trans (tail.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (WhirPooledAverage.mono μ ?_) bot_le)))
  · rintro x ⟨h,no⟩
    rw [alert] at h
    simp only [hr x,hp x] at h
    exact ⟨h.2.resolve_left (ok x),fun hit => no (pred x hit)⟩
  · intro x
    rw [bill]
    simp only [hr x,hp x,WhirDynamicTrace.debit]
    split <;> omega

theorem zeroPrediction (u : Slot) (g : WhirDynamicScript.Script) : ¬ predicted u g 0 := by
  induction g with
  | stop => simp [predicted]
  | step op f ih => cases op <;> simp [predicted,ih]

theorem prefixWith (G : ℕ) (post : continuation t c z i s B b ρ G) (g : Game n) (d : Registry n) (W k : ℕ)
    (vacant : d i = none) (lo : W ≤ k) (hi : W ≤ G) :
    affine t c z i s B b ρ g d W k := by
  induction g generalizing d W k with
  | stop =>
    have empty : clean t c z i s B .stop d W k = ∅ := by simp [clean,alert]
    unfold affine
    rw [empty,measure_empty]
    exact zero_le
  | step l op f ih =>
    by_cases eq : l = i
    · subst l
      cases op with
      | submit q =>
        refine forward t c z i s B b ρ i (.submit q) f d W k invalid 1 k
          (by intro x;rw [vacant];rfl) (by intro x;rw [vacant];rfl)
          (by intro x;rw [vacant];simp [problem,fault]) ?_
          (ih _ _ _ _ (by rw [Function.update_self,vacant];rfl) (by omega) (by omega))
        intro x
        simp only [project,ite_true,vacant,emit,predicted]
        exact id
      | query r tag p =>
        by_cases hit : r = s
        · have empty : clean t c z i s B (.step i (.query r tag p) f) d W k = ∅ := by
            apply Set.eq_empty_of_forall_notMem
            rintro x ⟨h,no⟩
            have pos := WhirPooledLedger.positive t c (Z x i) (d i) (.query r tag p)
            have paid := h.1
            apply no
            simp only [project,ite_true,vacant,emit,predicted]
            exact ⟨pos.trans_le (paid.trans lo),Or.inl hit⟩
          unfold affine
          rw [empty,measure_empty]
          exact zero_le
        let w := view (B r) tag
        refine forward t c z i s B b ρ i (.query r tag p) f d W k (bytes (value p w))
          (cost p w + 1) (k-1) ?_ ?_ ?_ ?_
          (ih _ _ _ _ (by rw [Function.update_self,vacant];rfl) (by omega) (by omega))
        · intro x; simp only [replace,Function.update_self,decideReply,Function.update_of_ne hit];rfl
        · intro x; simp only [replace,Function.update_self,fee,price,vacant,admission,Nat.add_zero,
            Function.update_of_ne hit];rfl
        · intro x; rw [vacant];simp [problem,fault]
        · intro x h
          by_cases pos : 0 < k
          · simp only [project,ite_true,vacant,emit,predicted,Function.update_of_ne hit]
            rw [vacant] at h
            exact ⟨pos,Or.inr h⟩
          · have zero : k-1 = 0 := by omega
            rw [zero] at h
            exact (zeroPrediction _ _ h).elim
      | register j plan =>
        have tail := post j f d (W-2) plan (by omega)
        by_cases paid : 2 ≤ W
        · refine (measure_mono ?_).trans (tail.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
            (WhirPooledAverage.mono μ ?_) bot_le)))
          · rintro x ⟨h,_⟩
            simp only [alert,replace,Function.update_self,vacant,fee,price,admission,
              decideReply,advance,issued,problem,true_and] at h
            exact h.2
          · intro x
            simp only [bill,replace,Function.update_self,vacant,fee,price,admission,
              decideReply,advance,issued,WhirDynamicTrace.debit,ite_true,
              show (1:ℕ)+1 = 2 by rfl,min_eq_right paid]
            exact le_rfl
        · have empty : clean t c z i s B (.step i (.register j plan) f) d W k = ∅ := by
            apply Set.eq_empty_of_forall_notMem
            rintro x ⟨h,_⟩
            rw [alert] at h
            exact paid (by simpa only [vacant,fee,price,admission] using h.1)
          unfold affine
          rw [empty,measure_empty]
          exact zero_le
    · refine forward t c z i s B b ρ l op f d W k (decideReply t c (z l) (d l) op)
        (fee t c (z l) (d l) op) k ?_ ?_ (fun _ h => eq h.1) ?_
        (ih _ _ _ _ (by rw [Function.update_of_ne (Ne.symm eq),vacant]) (by omega) (by omega))
      · intro x; simp only [replace,Function.update_of_ne eq]
      · intro x; simp only [replace,Function.update_of_ne eq]
      · intro x; simp only [project,ite_eq_right eq];exact id


theorem prefixBound (g : Game n) (d : Registry n) (W k : ℕ)
    (vacant : d i = none) (lo : W ≤ k) (hi : W ≤ 2^48) :
    safe t c z i s B g d W k := by
  have post : continuation t c z i s B 0 unitRate (2^48) := by
    intro j f d w plan le
    rw [zero_add]
    exact WhirPooledPost.post t c z i s B j f d w plan le
  simpa only [affine,zero_add,safe] using
    prefixWith t c z i s B 0 unitRate _ post g d W k vacant lo hi

end
end FormalProof4FHE.HasteBoots.WhirPooledPrefix
