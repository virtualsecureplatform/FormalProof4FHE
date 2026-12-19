module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionClaims

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionFreeRows

open WhirAuxBuilder (Linear constant cell add scale total)
open WhirRadixRows (sub digit slice)
open WhirPbsEmit (Block Wire source join batch emit equate word)
open WhirPbsCompiler (both Layout rounds finish compile)
open WhirPbsRows (State increment convolution Key)
open WhirPbsRotation (rotation difference update bias)
open WhirPbsRelation (Claim)
open NativeFields (goldilocksModulus)
open NativeBlindRotation (Controls)
noncomputable section

variable {m n l : ℕ}

/-- A row with no dependence on the gate memory. Its constant and
auxiliary coefficients are retained for the other ledger columns. -/
def Independent (x : Linear m) := x.row.gate = []

theorem constFree (c) : Independent (constant (m := m) c) := rfl
theorem cellFree (c) : Independent (cell (m := m) c) := rfl

theorem addFree {x y : Linear m} (h : Independent x) (e : Independent y) :
    Independent (add x y) := by
  simp only [Independent,add,(show x.row.gate = [] from h),(show y.row.gate = [] from e),List.nil_append]

theorem scaleFree (c) {x : Linear m} (h : Independent x) : Independent (scale c x) := by
  simp only [Independent,scale,WhirOtp.scaled,(show x.row.gate = [] from h),List.map_nil]

theorem subFree {x y : Linear m} (h : Independent x) (e : Independent y) :
    Independent (sub x y) := addFree h (scaleFree _ e)

theorem totalFree {f : Fin n → Linear m} (h : ∀ i, Independent (f i)) :
    Independent (total f) := by
  change WhirOtp.joined (fun i => (f i).row.gate) = []
  unfold Independent at h
  simp only [WhirOtp.joined,h]
  exact List.eq_nil_iff_forall_not_mem.mpr fun x hx => by
    obtain ⟨a,ha,hx⟩ := List.mem_flatten.mp hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact List.not_mem_nil hx

def EmptyRows (b : Block m) := b.mul.length = 0 → ∀ x ∈ b.rows, Independent x

theorem joinedFree {a b : Block m} (ha : EmptyRows a) (hb : EmptyRows b) :
    EmptyRows (join a b) := by
  intro empty x hx
  have h : a.mul.length + b.mul.length = 0 := (List.length_append ..).symm.trans empty
  exact (List.mem_append.mp hx).elim (ha (by omega) x) (hb (by omega) x)

theorem batchFree {f : Fin n → Block m} (h : ∀ i, EmptyRows (f i)) : EmptyRows (batch f) := by
  intro empty x hx
  obtain ⟨a,ha,hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  refine h i (List.length_eq_zero_iff.mpr (List.eq_nil_iff_forall_not_mem.mpr ?_)) _ hx
  intro b hb
  have hx' : b ∈ (batch f).mul :=
    List.mem_flatMap.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,hb⟩
  rw [List.length_eq_zero_iff.mp empty] at hx'
  exact List.not_mem_nil hx'

theorem bothFree {f : Bool → Fin n → Block m} (h : ∀ b i, EmptyRows (f b i)) :
    EmptyRows (both f) := joinedFree (batchFree (h false)) (batchFree (h true))

theorem equateFree {x y : Linear m} (h : Independent x) (e : Independent y) :
    EmptyRows (equate x y) := by
  intro _ u hu
  obtain rfl := List.mem_singleton.mp hu
  exact subFree h e

theorem digitFree (w : Wire m) (bits j : ℕ) : Independent (digit (source w) bits j) := by
  cases w with
  | literal _ => exact constFree _
  | hidden bits p =>
    simp only [source,digit,slice]
    refine totalFree fun _ => scaleFree _ ?_
    split
    · exact cellFree _
    · exact constFree _

theorem incrementFree (bits : ℕ) (key : Key n l) (w : Fin n → Wire m) (h : Bool) (i : Fin n) :
    Independent (increment bits key (fun t => source (w t)) h i) :=
  totalFree fun _ => totalFree fun _ => scaleFree _ (digitFree _ _ _)

theorem emitFree {x : Linear m} (h : Independent x) (w : Wire m) : EmptyRows (emit x w) := by
  cases w with
  | literal _ => exact equateFree h (constFree _)
  | hidden b p =>
    intro empty
    rw [(WhirPbsEmit.hidden_size x b p).1] at empty
    contradiction

def StateFree (w : State m n) := ∀ b i, Independent (w b i)

theorem differenceFree (e : ℕ) {w : State m n} (h : StateFree w) :
    StateFree (difference e w) := by
  intro b i
  refine subFree ?_ (h b i)
  unfold rotation
  refine totalFree fun j => ?_
  dsimp only
  split_ifs
  · exact h _ _
  · exact constFree _
  · exact scaleFree _ (h _ _)
  · exact constFree _

theorem biasFree {w : State m n} (h : StateFree w) : StateFree (bias w) := by
  intro b i
  unfold bias
  split
  · exact addFree (h _ _) (constFree _)
  · exact h _ _

theorem roundsFree (u : Layout m n) (a : ∀ j, StateFree (u.state j))
    (bits : ℕ) (ks : Controls goldilocksModulus n l) (j : ℕ) (w : State m n)
    (h : StateFree w) :
    EmptyRows (rounds u bits ks j w).1 ∧ StateFree (rounds u bits ks j w).2 := by
  induction ks generalizing j w with
  | nil =>
    exact ⟨fun _ _ hx => False.elim (List.not_mem_nil hx),h⟩
  | cons key ks ih =>
    obtain ⟨key,e⟩ := key
    rw [rounds]
    obtain ⟨rest,last⟩ := ih (j+1) _ (a j)
    refine ⟨joinedFree (bothFree fun b i => emitFree (differenceFree e h b i) _)
      (joinedFree (bothFree ?_) rest),last⟩
    intro b i
    exact equateFree (a j b i) (addFree (h _ _)
      (addFree (incrementFree bits _ (u.digits j true) b i)
        (incrementFree bits _ (u.digits j false) b i)))

theorem finishFree {d : ℕ} [NeZero n] (bits : ℕ) (key : Key n l) (fit : d ≤ n)
    {w : State m n} (h : StateFree w) (out : WhirPbsRows.Ciphertext d) (src : Fin n → Wire m) :
    EmptyRows (finish bits key fit w out src) := by
  have inc := incrementFree bits key src
  unfold finish
  dsimp only
  refine joinedFree (batchFree fun i => emitFree (scaleFree _ (h _ i)) _)
    (joinedFree (batchFree ?_) (equateFree (addFree (inc _ _) (h _ _)) (constFree _)))
  intro i
  split <;> exact equateFree (inc _ _) (constFree _)

theorem compileFree (x : Claim) (u : Layout m x.n) (a : ∀ j, StateFree (u.state j)) :
    EmptyRows (compile x u) := by
  let _ := x.nz
  let f := NativePublic.frontend (n := x.n) x.stride x.input.1 x.input.2
  let ks := WhirPbsRelation.schedule u.skipZero (NativePBS.controls x.key f)
  obtain ⟨h,t⟩ := roundsFree u a x.brBits ks 0 (WhirPbsRotation.initial (NativePBS.initial f))
    (fun _ _ => constFree _)
  exact joinedFree h (finishFree _ _ _ (biasFree t) _ _)

theorem honestFree (x : Claim) (a : WhirOtp.Memory) (w : WhirPbsHonest.Wiring m x.n) :
    EmptyRows (compile x (WhirPbsHonest.honest x a w)) :=
  compileFree x _ (fun _ _ _ => cellFree _)

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionFreeRows
