module
public import FormalProof4FHE.HasteBoots.WhirGroundAgreement

@[expose] public section
/-! Exact agreement probabilities after observing arbitrary subsets of
the shared WHIR query bytes, including through digest aliases. -/
namespace FormalProof4FHE.HasteBoots.WhirPartialQueries
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirLogSelection (Trace seen)
open WhirPreludeCases (tape)
open WhirAuxFinish (cell)
open NativeAtomicIndexLaw (blocks blocks_apply)
open CanonicalByteMask (low)
open OracleSpec OracleComp
open scoped Classical
noncomputable section

abbrev Word := Fin 8 → Byte

variable {t : ℕ}

def assemble (ok : Fin t → Word → Prop) :
    {d : Fin t → Word // ∀ i, ok i (d i)} ≃ ((i : Fin t) → {x : Word // ok i x}) where
  toFun d i := ⟨d.val i,d.property i⟩
  invFun d := ⟨fun i => (d i).val,fun i => (d i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem product (ok : Fin t → Word → Prop) :
    Pr{let d ← $ᵗ (Fin t → Word)}[∀ i, ok i (d i)] =
      ∏ i, Pr{let a ← $ᵗ Word}[ok i a] := by
  simp only [SampleableType.prEvent_uniformSample,← Fintype.card_subtype]
  rw [Fintype.card_congr (assemble ok),Fintype.card_pi,Fintype.card_fun,Nat.cast_prod,
    ENNReal.prod_div_distrib (fun _ _ _ _ _ => Or.inr (by finiteness)),
    Finset.prod_const,Finset.card_univ,Nat.cast_pow]

theorem low_eq (bits : ℕ) (a b : Word) (same : ∀ j : Fin 8, 8*j.val < bits → a j = b j) :
    low bits a = low bits b := by
  apply Fin.ext
  change CanonicalByteMask.decode a % 2^bits = CanonicalByteMask.decode b % 2^bits
  rw [CanonicalByteMask.decode_eq_sum,CanonicalByteMask.decode_eq_sum,
    Finset.sum_nat_mod,Finset.sum_nat_mod (f := fun i : Fin 8 => (b i).val * 256^i.val)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : 8*i.val < bits
  · rw [same i h]
  have dvd : 2^bits ∣ (256 : ℕ)^i.val := by
    rw [show (256 : ℕ) = 2^8 by decide,← pow_mul]
    exact pow_dvd_pow _ (le_of_not_gt h)
  rw [Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right dvd _),
    Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right dvd _)]

def coord (x : Input) (i : Fin t) (j : Fin 8) : Coordinate := .inl (x,8*i.val+j.val)

def fill (l : Trace) (x : Input) (i : Fin t) (a : Word) : Word :=
  fun j => if coord x i j ∈ seen l then tape l (coord x i j) else a j

theorem restore (l : Trace) (x : Input) (i : Fin t) (w : World) :
    blocks t (block (OraclePosterior.override (seen l) (tape l) w) x 0 (t*8)) i =
      fill l x i (blocks t (block w x 0 (t*8)) i) := by
  funext j
  simp only [blocks_apply,block,shake,Nat.zero_add,OraclePosterior.override,fill,coord]

variable (bits : ℕ) (good : Finset (Fin (2^bits))) (l : Trace) (x : Input)

def chance (i : Fin t) :=
  Pr{let a ← $ᵗ Word}[low bits (fill l x i a) ∈ good]

def weight (count : ℕ) := ∏ i : Fin count, chance bits good l x i

def agrees (count : ℕ) : Set World :=
  {w | ∀ i, NativeIndexRequest.typedDraws bits count (block w x 0 (count*8)) i ∈ good}

theorem posterior (count : ℕ) :
    law (cell l ∩ agrees bits good x count) = law (cell l) * weight bits good l x count := by
  let e := fun a => ∀ i, NativeIndexRequest.typedDraws bits count a i ∈ good
  have meas : MeasurableSet (agrees bits good x count) :=
    (block_measurable x 0 (count*8)) (Set.to_countable {a | e a}).measurableSet
  rw [cell,OraclePosterior.assignment_event _ _ _ meas]
  congr 1
  let ok := fun (i : Fin count) (a : Word) => low bits (fill l x i a) ∈ good
  have eq : OraclePosterior.override (seen l) (tape l) ⁻¹' agrees bits good x count =
      {w | ∀ i, ok i (blocks count (block w x 0 (count*8)) i)} := by
    ext w
    apply forall_congr'
    intro i
    unfold ok
    rw [← restore]
    simp only [NativeIndexRequest.typedDraws,show ∀ a, blocks count a i = fun j =>
      a ⟨8*i.val+j.val,by have := i.isLt; have := j.isLt; omega⟩ from
        fun a => funext (blocks_apply count a i)]
  change law (OraclePosterior.override (seen l) (tape l) ⁻¹' agrees bits good x count) = _
  rw [eq,WhirGroundLaw.raw count x (fun a => ∀ i, ok i (blocks count a i))]
  exact (SampleableType.prEvent_uniformSample_equiv (blocks count) (fun d => ∀ i, ok i (d i))).trans
    (product ok)

def fresh (i : Fin t) := ∀ j : Fin 8, 8*j.val < bits → coord x i j ∉ seen l

def fixed (i : Fin t) := ∀ j : Fin 8, 8*j.val < bits → coord x i j ∈ seen l

def fraction := (good.card : ENNReal) / 2^bits

theorem fresh_chance (fits : bits ≤ 64) (i : Fin t) (h : fresh bits l x i) :
    chance bits good l x i = fraction bits good := by
  have eq (a : Word) : low bits (fill l x i a) = low bits a :=
    low_eq _ _ _ fun j m => ite_eq_right (h j m)
  unfold chance
  simp only [eq]
  rw [CanonicalByteMask.uniform_low bits 8 fits (fun k => k ∈ good),
    SampleableType.prEvent_uniformSample,Fintype.card_fin]
  have f : Finset.univ.filter (fun k => k ∈ good) = good := by ext; simp
  rw [f,Nat.cast_pow,Nat.cast_ofNat]
  rfl

theorem fixed_chance (i : Fin t) (h : fixed bits l x i) :
    chance bits good l x i =
      if low bits (fun j => tape l (coord x i j)) ∈ good then 1 else 0 := by
  have eq (a : Word) : low bits (fill l x i a) = low bits (fun j => tape l (coord x i j)) :=
    low_eq _ _ _ fun j m => ite_eq_left (h j m)
  unfold chance
  simp only [eq]
  split
  next yes => exact (prEvent_eq_one_iff _ _).mpr (fun _ _ => yes)
  next no => exact prEvent_eq_zero_of_forall_not _ _ (fun _ => no)

def freeCount (count : ℕ) := (Finset.univ.filter (fresh bits l x (t := count))).card

theorem bound (fits : bits ≤ 64) (count : ℕ) :
    weight bits good l x count ≤ fraction bits good ^ freeCount bits l x count := by
  let f := fun i : Fin count => if fresh bits l x i then fraction bits good else 1
  have eq : ∏ i, f i = fraction bits good ^ freeCount bits l x count := by
    unfold f freeCount
    rw [Finset.prod_ite]
    simp
  rw [← eq]
  apply Finset.prod_le_prod
  intro i _
  unfold f
  split
  next h => exact (fresh_chance bits good l x fits i h).le
  next => exact prEvent_le_one _

theorem exact_small (small : bits ≤ 8) (count : ℕ) :
    weight bits good l x count =
      if ∀ i : Fin count, ¬fresh bits l x i →
          low bits (fun j => tape l (coord x i j)) ∈ good
      then fraction bits good ^ freeCount bits l x count else 0 := by
  have known (i : Fin count) (h : ¬fresh bits l x i) : fixed bits l x i := by
    unfold fresh at h
    push Not at h
    obtain ⟨j,hj,m⟩ := h
    intro k hk
    have eq : k = j := Fin.ext (by omega)
    exact eq.symm ▸ m
  rw [weight,← Finset.prod_filter_mul_prod_filter_not Finset.univ (fresh bits l x)]
  split
  next all =>
    have one : ∏ i : Fin count with ¬fresh bits l x i, chance bits good l x i = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      have h := (Finset.mem_filter.mp hi).2
      rw [fixed_chance bits good l x i (known i h),ite_eq_left (all i h)]
    rw [one,mul_one,freeCount,← Finset.prod_const]
    exact Finset.prod_congr rfl fun i hi =>
      fresh_chance bits good l x (by omega) i (Finset.mem_filter.mp hi).2
  next h =>
    push Not at h
    obtain ⟨i,m,no⟩ := h
    have zero : ∏ j : Fin count with ¬fresh bits l x j, chance bits good l x j = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i,m⟩)
      rw [fixed_chance bits good l x i (known i m),ite_eq_right no]
    rw [zero,mul_zero]

end
end FormalProof4FHE.HasteBoots.WhirPartialQueries
