import FormalProof4FHE.LWE.GSWOneCircularUnaryHintComparison

/-! # Genuine hints outside a small set of pairs -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.UnaryHint
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open ActiveSet (Full)
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux rounds)
open IntervalTriangle (Table)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open PairSyndrome (hint cut)
open SingleHint (Fits read)

open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate GSWQuadraticPreimage
open IntervalCover.Circuit.Gates.Decode (queryPoly)

open SingleHint (Tests Admissible)
open FixedBlock (remaining)

/-! ## Keeping the genuine hint whenever an endpoint is fixed -/

section
variable (k : ℕ)
local notation "d" => aux k
local notation "I" => Fin (aux k)
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Ks" => Bits (aux k)
local notation "Rows" => Bits (Nat.choose (aux k) 2)

variable {u v : ℕ} (e : Fin u ⊕ Fin v ≃ Fin (aux k)) (b : Bits v)
local notation "key" x:arg => Restriction.join e Bool (x,b)
local notation "Form" => Bits (aux k) → Bits (Nat.choose (aux k) 2)

def outside : Finset I := Finset.univ.image (fun j : Fin v ↦ e (.inr j))

theorem count_outside : (outside k e).card = v := by
  have hi : Function.Injective (fun j : Fin v ↦ e (.inr j)) := by
    intro i j h
    exact Sum.inr.inj (e.injective h)
  rw [outside,Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin]

theorem constant_outside {i : I} (hi : i ∈ outside k e) :
    ∃ z, ∀ x, (key x) i = z := by
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
  exact ⟨b j,fun _ ↦ by simp [Restriction.join]⟩

def faces (U : Finset I) : Form := fun s c ↦
  if (Half.pair c).1 ∈ U ∨ (Half.pair c).2 ∈ U then cut k s c else s (Half.pair c).1

theorem local_bit : Unary k e b (faces k (outside k e)) := by
  intro c
  obtain ⟨i,j,h,rfl⟩ := Triangle.covers c
  simp only [faces,cut,Half.pair_rank]
  by_cases hi : i ∈ outside k e
  · obtain ⟨r,hr⟩ := constant_outside k e b hi
    exact ⟨j,fun z ↦ r ^^ z,fun x ↦ by simp [hi,hr x]⟩
  by_cases hj : j ∈ outside k e
  · obtain ⟨r,hr⟩ := constant_outside k e b hj
    exact ⟨i,fun z ↦ z ^^ r,fun x ↦ by simp [hj,hr x]⟩
  exact ⟨i,id,fun x ↦ by simp [hi,hj]⟩

theorem exact (U : Finset I) (s : Ks) (t : Rows) (c : Col) :
    marks k (faces k U) s t c =
      if c ∈ remaining U then t c ^^ s (Half.pair c).1 else hint k s t c := by
  obtain ⟨i,j,h,rfl⟩ := Triangle.covers c
  change (t _ ^^ faces k U s _) = _
  simp only [faces,FixedBlock.stays,cut,Half.pair_rank,HintCycles.entry]
  by_cases hi : i ∈ U <;> by_cases hj : j ∈ U <;> simp [hi,hj]

theorem omitted (s : Ks) (t : Rows) : (Finset.univ.filter fun c ↦
    marks k (faces k (outside k e)) s t c ≠ hint k s t c).card ≤ u.choose 2 := by
  have he : d = u+v := by simpa using (Fintype.card_congr e).symm
  refine (Finset.card_le_card (show _ ⊆ remaining (outside k e) from ?_)).trans_eq ?_
  · intro c hc
    by_contra hn
    exact (Finset.mem_filter.mp hc).2 (by rw [exact,ite_eq_right hn])
  rw [FixedBlock.number,count_outside,show d-v = u by omega]

end

/-! ## A complete hint with a vanishing fraction of modified entries -/

section
local notation "Joint" i:arg => Bits (Nat.choose (aux i) 2) → Table i → ProbComp Bool

open Tangent.Clique.Direct.Flip.Original (size size_eq)
local notation "two" => OuterLWE.Secure FreeSet.index FixedBlock.left
local notation "Frame" i:arg v:arg => Fin (FixedBlock.left i) ⊕ Fin v ≃ Fin (aux i)
local notation "Form" i:arg => Bits (aux i) → Bits (Nat.choose (aux i) 2)

def reduced (i : ℕ) : Form i :=
  if h : FixedBlock.left i ≤ aux i then faces i (outside i (BlockLWE.coords h)) else cut i

theorem count : ∀ᶠ i in atTop, ∀ s t,
    (rounds i)^2 * (Finset.univ.filter fun c ↦
      marks i (reduced i) s t c ≠ hint i s t c).card ≤ (aux i).choose 2 := by
  filter_upwards [FreeSet.ready,BlockLWE.fits] with i hi hd
  intro s t
  rw [reduced,dite_eq_left hd]
  have hr := hi.2.1
  have he := FixedBlock.count_bound i hr
  rw [FixedBlock.counts i hr] at he
  exact (Nat.mul_le_mul_left _ (omitted i (BlockLWE.coords hd) s t)).trans he

theorem secure (hl : two) (P : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ i v, ∀ (e : Frame i v) (b : Bits v) (C : Form i), Unary i e b C →
        ∀ D : Joint i, Fits i D (P.eval i) → ∀ h, errorAt i e b C D h ≤ δ i := by
  obtain ⟨δ,_,hn,hc⟩ := OuterLWE.uniform_cost FreeSet.index FixedBlock.left hl
    (queryPoly (FirstMask.budget P))
  exact ⟨δ,hn,fun i _ e b _ hg _ hd h ↦ finite i e b P hg hd h (hc i)⟩

theorem covered (hl : two) (P : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ᶠ i in atTop, ∀ D : Joint i, Fits i D (P.eval i) →
        |view i (reduced i) D - SingleHint.uniform i D| ≤ δ i := by
  obtain ⟨δ,hn,hc⟩ := secure hl P
  refine ⟨δ,hn,?_⟩
  filter_upwards [BlockLWE.fits] with i hi
  intro D hd
  rw [reduced,dite_eq_left hi]
  refine bound i (BlockLWE.coords hi) fun b h ↦ ?_
  exact hc i _ _ b _ (local_bit i _ b) D hd h

def Near (D : Tests) := negligible (fun i ↦ ENNReal.ofReal
  |SingleHint.real i (D i) - view i (reduced i) (D i)|)

theorem equivalent (hl : two) (P : Polynomial ℕ) (D : Tests) (hd : Admissible P D) :
    SingleHint.Near D ↔ Near D := by
  obtain ⟨δ,hn,hc⟩ := covered hl P
  rw [← SingleHint.equivalent (BlockLWE.regular_of_left hl) P D hd]
  refine ActiveSet.negligible_iff hn ?_
  filter_upwards [hc] with i hi
  unfold SingleHint.loss
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_cancel_left]
  exact hi (D i) (hd i)

theorem compiled (hl : two) (P : Polynomial ℕ) (F : Observers) (hf : Small F P) :
    DigitSlice.Secure noise F ↔ Near (fun i ↦ read i (IntervalTriangle.observer i (F i))) :=
  (SingleHint.compiled (BlockLWE.regular_of_left hl) P F hf).trans
    (equivalent hl (FirstMask.budget (NativeTriangle.budget P)) _
      (fun i ↦ SingleHint.build i _ (IntervalTriangle.efficient i P _ (hf i))))

theorem full_iff (hl : two) : Full ↔ ∀ (P : Polynomial ℕ) (F : Observers), Small F P →
    Near (fun i ↦ read i (IntervalTriangle.observer i (F i))) :=
  ⟨fun hs P F hf ↦ (compiled hl P F hf).mp (hs P F hf),
    fun hs P F hf ↦ (compiled hl P F hf).mpr (hs P F hf)⟩

theorem private_iff (hl : two) : SignedError.Private ↔
    ∀ (P : Polynomial ℕ) (D : Tests), Admissible P D → Near D := by
  rw [SingleHint.private_iff (BlockLWE.regular_of_left hl)]
  exact ⟨fun hs P D hd ↦ (equivalent hl P D hd).mp (hs P D hd),
    fun hs P D hd ↦ (equivalent hl P D hd).mpr (hs P D hd)⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.UnaryHint
