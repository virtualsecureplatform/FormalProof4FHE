import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftEliminate

/-! # A local six-pair comparison on the original fresh key -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "K" => real (native k) N (publicSamples k) (fresh k)
local notation "U" => ideal (native k) N (publicSamples k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
local notation "AType" => Mask k
local notation "Z" => zero (native k) N (publicSamples k) (fresh k)
local notation "noise" => ProbComp.sampleIID M (fresh k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "Q" => StoredParity.signal (native k) (publicSamples k)
local notation "R" => ZMod (modulus k)
local notation "W" => (2 : ZMod (modulus k)) ^ cutoff k


local notation "E" => allBits k
local notation "sig" => Triangle.signal (q := modulus k) 0
local notation "V" => Vertices k
local notation "Piv" => Edges k

local notation "I" => Fin (dimension k)
local notation "entry" => Orbit.scalar (allBits k)

def anchors (hk : 7 ≤ k) : Anchors N :=
  have hn := large k hk
  ⟨⟨0,by omega⟩,⟨1,by omega⟩,⟨2,by omega⟩,
    by intro h; have := congrArg Fin.val h; simp at this,
    by intro h; have := congrArg Fin.val h; simp at this,
    by intro h; have := congrArg Fin.val h; simp at this⟩

abbrev Move (j : ℕ) := {w : Edges j // ∀ hk : 7 ≤ j, Local j (anchors j hk) w}

instance : Nonempty (Move k) := ⟨⟨0,fun _ ↦ local_zero _ _⟩⟩

def alter (z : Piv) (D : ViewObserver k) := moved k D (0,expand k z)

noncomputable def impact (D : ViewObserver k) (w : Piv) :=
  |Sketch.accept (K >>= alter k w D) - Sketch.accept (K >>= D)|

noncomputable def test (D : ViewObserver k) (z : Piv) :=
  Leakage.gap k (adjusted k z) (readout k D)

theorem test_eq (D : ViewObserver k) (z : Piv) :
    test k D z = Sketch.accept (K >>= alter k z D) - Sketch.accept (U >>= D) := by
  have he : adjusted k z = Q + phase k (0,expand k z) := by
    funext s
    simp [adjusted,phase]
  have hm : Sketch.accept (U >>= alter k z D) = Sketch.accept (U >>= D) := by
    unfold Sketch.accept
    rw [PartialSearch.event,PartialSearch.event]
    simp only [ideal,expectation_map]
    change mean k (readout k (moved k D (0,expand k z))) = mean k (readout k D)
    rw [read_moved,mean_add]
  rw [← hm,← key_law,alter,read_moved,test,he,Leakage.gap,Leakage.gap]
  exact congrArg (expectation _) (funext (translated_center k _ _ _)).symm

theorem test_step (D : ViewObserver k) (z w : Piv) :
    |test k D (z+w) - test k D z| = impact k (alter k z D) w := by
  rw [test_eq,test_eq,sub_sub_sub_cancel_right,impact]
  have he : alter k (z+w) D = alter k w (alter k z D) := by
    funext v
    simp only [alter,moved,unpack,readView_storeTranscript,map_add,add_assoc,
      Prod.mk_add_mk,add_zero]
    rw [add_comm (expand k w)]
  rw [he]

theorem test_zero (D : ViewObserver k) :
    test k D 0 = Leakage.gap k Q (readout k D) := by
  have he : adjusted k 0 = Q := by funext s; simp [adjusted]
  rw [test,he]

theorem finite_change (hk : 7 ≤ k) (D : ViewObserver k) {ε : ℝ}
    (h : ∀ z (w : Move k), impact k (alter k z D) w.val ≤ ε) :
    |change k D| ≤ (((N*N:ℕ):ℝ)+1) * ε := by
  rw [change,← test_zero,score,abs_sub_comm]
  change |(𝔼 z : Balanced k, test k D z.val) - test k D 0| ≤ _
  rw [← Finset.expect_const (s := Finset.univ (α := Balanced k)) Finset.univ_nonempty
    (test k D 0),← Finset.expect_sub_distrib]
  apply (Finset.abs_expect_le _ _).trans
  apply Finset.expect_le Finset.univ_nonempty
  intro z _
  have ht (x y) (hy : Local k (anchors k hk) y) :
      |test k D (x+y) - test k D x| ≤ ε := by
    rw [test_step]
    exact h x ⟨y,fun _ ↦ hy⟩
  simpa only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin] using
    eliminate k (anchors k hk) (test k D) ht Finset.univ z (by simp)

open Tangent.Clique.Direct.Flip.Original (size size_eq)

theorem translated_size {B : Polynomial ℕ} {O : ∀ j, ViewObserver j}
    (ho : Small O B) (z : ∀ j, Edges j) :
    Small (fun j ↦ alter j (z j) (O j)) (queryPoly B) := by
  intro j
  rw [query_eval]
  obtain ⟨J,inst,p,f,hn,ht,hf,he⟩ := IntervalCover.Circuit.Gates.Decode.translated
    (native j) (publicSamples j) (show modulus j = 2^width j by unfold modulus; rfl)
    (ho j) (0,expand j (z j))
  exact ⟨J,inst,p,f,hn,ht,fun i ↦ (hf i).budget (Nat.le_succ _),he⟩

def LocalSecurity : Prop :=
  ∀ (B : Polynomial ℕ) (O : ∀ j, ViewObserver j), Small O B →
    ∀ w : ∀ j, Move j, negligible (fun j ↦ ENNReal.ofReal (impact j (O j) (w j).val))

theorem of_local (hs : LocalSecurity) : Stable := by
  intro B O ho
  let F := fun j (p : Edges j × Move j) ↦ impact j (alter j p.1 (O j)) p.2.val
  choose a _ ha using fun j ↦ Finset.exists_max_image Finset.univ (F j) Finset.univ_nonempty
  have ht := hs _ _ (translated_size ho (fun j ↦ (a j).1)) (fun j ↦ (a j).2)
  refine negligible_of_eventuallyLE ?_ (negligible_polynomial_mul ht (size*size+1))
  filter_upwards [Filter.eventually_ge_atTop 7] with j hj
  have he := finite_change j hj (O j) (ε := F j (a j))
    (fun z w ↦ ha j (z,w) (Finset.mem_univ _))
  apply (ENNReal.ofReal_le_ofReal he).trans
  rw [show ((↑(dimension j * dimension j):ℝ) + 1) =
    (((dimension j * dimension j + 1 : ℕ)) : ℝ) by simp,
    ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,Polynomial.eval_add,
    Polynomial.eval_one,Polynomial.eval_mul,size_eq]

theorem of_pseudo (hp : Pseudorandom) : LocalSecurity := by
  intro B O ho w
  have ha := (pseudo_iff.mp hp) _ _ (translated_size ho (fun j ↦ (w j).val))
  have hb := (pseudo_iff.mp hp) _ _ ho
  refine negligible_of_le ?_ (negligible_ofReal_add ha hb)
  intro j
  apply ENNReal.ofReal_le_ofReal
  have hz : test j (O j) (w j).val = Leakage.gap j
      (StoredParity.signal (native j) (publicSamples j))
      (readout j (alter j (w j).val (O j))) := by
    rw [alter,read_moved,test,Leakage.gap,Leakage.gap]
    apply congrArg (expectation _)
    funext s
    rw [translated_center]
    simp [adjusted,phase,centered]
  rw [impact,← sub_sub_sub_cancel_right _ _ (Sketch.accept
    (ideal (native j) (dimension j) (publicSamples j) >>= O j)),← test_eq,← key_law,hz]
  exact abs_sub _ _

theorem circular_iff_local (hl : Hard dimension) : Circular ↔ LocalSecurity :=
  ⟨fun hc ↦ of_pseudo (pseudorandom_of_oneWay ((circular_iff_oneWay hl).mp hc)),
    fun h ↦ (circular_iff hl).mpr (of_local h)⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice
