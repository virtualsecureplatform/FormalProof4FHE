import FormalProof4FHE.LWE.GSWOneCircularSparseSignsSecurity

/-! # Projected overlap labels chosen at each fixed response -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.BodyLabels
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (noise)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FreeSet (aux)

open LabeledProjection (Simulates)
open OuterLWE (value)
open IntervalDepth (costAt residue)
open NativeParity (offset offset_run)
open NativeSketch (centered)
open NativeTag (OnMasks Local)
open NativeFixedBody (test)
open NativeHints (record)

/-! ## Overlap counts on the part of the secret left by a label -/

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "d" => aux k
local notation "w" => width (FreeSet.index k)
local notation "Rows" => Finset (Fin (dimension k))
local notation "Ks" => Bits (dimension k)
local notation "β" => (1/2:ℝ)^width (FreeSet.index k)

/-- The label fixes the key off a set of at most r positions. The set
may itself be determined by the label. -/
def Room (r l : ℕ) := l * (r+1)^d * 2^(2*w) ≤ 2^N

theorem energy {r : ℕ} {J : Type} [Fintype J] (pick : Ks → J) (U : J → Rows)
    (t : J → Ks) (hu : ∀ j, (U j).card ≤ r)
    (he : ∀ s i, i ∉ U (pick s) → s i = t (pick s) i)
    (hc : Room k r (Fintype.card J)) :
    ProjectionTest.Energy k id pick d β := by
  intro C f hf
  let a (s : Ks) (j : Fin d) : Fin (r+1) :=
    ⟨SeedBudget.common k (U (pick s)) s (C j),
      Nat.lt_succ_of_le ((SeedBudget.bounded k _ _ _).trans (hu _))⟩
  let v (l : J × (Fin d → Fin (r+1))) (j : Fin d) : Fin (N+1) :=
    ⟨min N ((l.2 j).val + SeedBudget.common k (U l.1)ᶜ (t l.1) (C j)),by omega⟩
  have hv (s : Ks) : BinaryAux.code C (id s) = v (pick s,a s) := by
    funext j
    apply Fin.ext
    simp only [BinaryAux.code,id,a,v,← SeedBudget.split k _ _ _ _ (he s),
      min_eq_right (BinaryAux.overlap_le s (C j))]
  simp only [hv]
  refine LocalReserve.selection w (fun s ↦ (pick s,a s))
    (fun i s ↦ f i.1 (v i) (id s))
    (fun _ ↦ LocalReserve.unit _ (hf _ _) _ Function.injective_id) ?_
  simpa only [Room,Bits,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] using hc

def Space (r l : ℕ) := l * (r+1)^d * 2^(2*w) ≤ 2^r

theorem packed {r l : ℕ} {U : Rows} (hr : r ≤ U.card)
    {J : Type} [Fintype J] (hj : Fintype.card J ≤ l) (hs : Space k r l) :
    Room k r (Fintype.card (NativeHints.Label k U × J)) := by
  have ht : U.card ≤ N := by simpa only [Finset.card_univ,Fintype.card_fin] using
    (Finset.card_le_univ U)
  simp only [Room,Fintype.card_prod,NativeHints.Label,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_coe,Finset.card_compl,Fintype.card_fin]
  rw [mul_assoc _ _ ((r+1)^d),mul_assoc]
  refine (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left hr N))
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hj)).trans hs)).trans ?_
  rw [← pow_add,Nat.sub_add_cancel (hr.trans ht)]

end

/-! ## Matching the centered mask test after conditioning on a response -/

section
variable (k : ℕ)
local notation "g" => native k
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "µ" => noise k
local notation "Y" => Affine.Body k
local notation "Rows" => Finset (Fin (dimension k))
local notation "I" => Fin (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "Ks" => Bits (dimension k)
local notation "fee" => IntervalFifteen.price k
local notation "Phase" => Bits (dimension k) → Affine.Body k
local notation "Flow" => Bits (dimension k) → Equiv.Perm (Affine.Body k)
local notation "Gate" P:arg => Polynomial.eval k (NativeFixedBody.budget P)

/-- After choosing a base response, the label determines an affine phase
and a representative for the centered test on the masks. -/
def Fits (F : offer) (C : Phase) (B : Flow) (b : Y) :=
  ∃ (r : ℕ) (J : Type) (_ : Fintype J) (pick : Ks → J) (U : J → Rows) (t : J → Ks)
    (z : J → Obs) (x : J → Y), Room k r (Fintype.card J) ∧
    (∀ j, (U j).card ≤ r) ∧ (∀ s i, i ∉ U (pick s) → s i = t (pick s) i) ∧
    ∀ s, C s + b - B s b = offset s (z (pick s)) ∧
      centered k F (B s b) = centered k F (x (pick s))

theorem local_fits {r l : ℕ} (hs : Space k r l)
    (F : offer) (C : Phase) (B : Flow) (b : Y) (hf : Local k r l F C B b) :
    Fits k F C B b := by
  obtain ⟨U,hu,J,_,hj,a,A,v,x,h⟩ := hf
  obtain ⟨T,hT,ht⟩ := Finset.exists_subset_card_eq hu
  let enc (i : NativeHints.Label k T × J) := record k U (NativeHints.restore k T i.1)
  let pick (s : Ks) := (record k T s,a s)
  have same (s : Ks) : enc (pick s) = record k U s := by
    funext i
    exact NativeHints.outside k T s (fun hi ↦ (Finset.mem_compl.mp i.property) (hT hi))
  refine ⟨r,NativeHints.Label k T × J,inferInstance,pick,fun _ ↦ T,
    fun i ↦ NativeHints.restore k T i.1,
    fun i ↦ (-A (enc i) i.2,v (enc i) i.2),fun i ↦ x (enc i) i.2,
    packed k ht.ge hj hs,fun _ ↦ ht.le,fun s i hi ↦ (NativeHints.outside k T s hi).symm,?_⟩
  intro s
  simp only [same]
  refine ⟨?_,(h s).2⟩
  rw [(h s).1]
  simp [offset,pick,vecMul_neg,add_comm]

theorem per_body (P : Polynomial ℕ) {ε : ℝ}
    (hc : ∀ D : offer, Mixture wire D (Gate P) → Simulates k D ε)
    (p : I) (F : offer) (hf : OnMasks k F (P.eval k)) (C : Phase) (B : Flow)
    (b : Y) (h : Fits k F C B b) :
    (𝔼 s, costAt k µ p F C B b s) ≤ fee ε := by
  obtain ⟨r,J,_,pick,U,t,z,x,hr,hu,he,hh⟩ := h
  choose g' u hg hu' using hf
  let D := fun j ↦ test k p b (u (x j)) (g' (x j))
  have ha := LabeledProjection.translated_bound k id pick (energy k pick U t hu he hr)
    D (fun j ↦ hc _ (NativeFixedBody.gates k P _ (hg (x j)) p b _)) z
  refine le_trans (le_of_eq (Finset.expect_congr rfl ?_)) ha
  intro s _
  unfold costAt
  rw [(hh s).1,IntervalDepth.change_test k µ p F _ s _ _ _ _ ((hh s).2.trans (hu' _))]
  rw [value,offset_run]
  simp only [id,D,NativeFixedBody.ideal_eq,residue,IntervalDepth.observe]

end

end FormalProof4FHE.LWE.GSWOneCircular.BodyLabels
