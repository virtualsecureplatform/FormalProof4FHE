import FormalProof4FHE.LWE.GSWOneCircularSwitch
import FormalProof4FHE.LWE.GSWOneCircularComplementGame

/-! # Public reflections on the original stored GSW key -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch
open Restriction GSWSelfKey GSWSampling Prediction Extrapolate Orbit GSWQuadraticPreimageGSW
  GSWStoredSecurityView GSWMixedStoredView

variable {q n d : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
  (e : Fin d ⊕ Fin (n-d) ≃ Fin n)
local notation "Edge" => Triangle.Index d
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n M
local notation "Mat" => Masks q n M
local notation "V" => (Fin M → ZMod q)
local notation "Q" => Restriction.internal e g p

def tag : Fin M → Option (Triangle.Index d × ZMod q) :=
  Fin.addCases (fun _ ↦ none) fun c ↦
    match (fullLayout g n).coordinate c with
    | none => none
    | some j => match e.symm (encryptedIndex g c), e.symm j with
      | .inl i, .inl l => if h : i ≠ l then some (Triangle.slot i l h, (fullLayout g n).weight c)
        else none
      | _, _ => none

theorem read (z : Pivots q d) (j : Fin M) :
    Orbit.spread e g p z j = (match tag g p e j with
      | none => 0
      | some (u,w) => w * z u) := by
  refine Fin.addCases (m := p) (n := columns g n) (fun _ ↦ ?_) (fun c ↦ ?_) j
  · simp [Orbit.spread, tag]
  cases hc : (fullLayout g n).coordinate c with
  | none => simp [Orbit.spread,tag,hc]
  | some i =>
    cases he : e.symm (encryptedIndex g c) <;> cases hi : e.symm i <;>
      simp [Orbit.spread,tag,hc,Orbit.scalar,he,hi]
    split <;> simp

theorem inside (s : Bits d) (b : Bits (n-d)) (j : Fin M) (u : Edge) (w : ZMod q)
    (h : tag g p e j = some (u,w)) :
    Direct.signal g p (join e Bool (s,b)) ∅ j = Q s j := by
  revert h
  refine Fin.addCases (m := p) (n := columns g n) (fun _ ↦ ?_) (fun c ↦ ?_) j
  · simp [tag]
  intro h
  cases hc : (fullLayout g n).coordinate c with
  | none => simp [tag,hc] at h
  | some i =>
    cases he : e.symm (encryptedIndex g c) <;> cases hi : e.symm i <;>
      simp [tag,hc,he,hi] at h
    by_cases hx : i = encryptedIndex g c
    · subst i
      simp [he] at h hi
      grind
    rw [Flip.clean_pair g p _ c i hc hx]
    simp [Restriction.internal, Layout.cross, quadratic,hc,hx,dotProduct,mulVec,mul_ite,
      binaryEmbed,Restriction.hidden,join,he,hi]

variable (a : Flags d)

def desc (j : Fin M) : Option (Fin n × ZMod q) :=
  match tag g p e j with
  | none => none
  | some (u,w) => if a u then some (e (.inl (Half.pair u).1),w) else none

def deltaRow (v : Option (Fin n × ZMod q)) (i : Fin n) : ZMod q :=
  match v with
  | some (r,w) => if i = r then w else 0
  | none => 0

local notation "E" => desc g p e a

def update (X : Raw) : Raw :=
  (fun i j ↦ Flip.reflect (E j) (X.1 i j) + deltaRow (E j) i,
    fun j ↦ Flip.reflect (E j) (X.2 j))

def publicMap (X : StoredView g n p) :=
  storeTranscript g (update g p e a (readView g (maskingView g X)))

def maskPerm : Equiv.Perm Mat :=
  Function.Involutive.toPerm
    (f := fun A i j ↦ Flip.reflect (E j) (A i j) + deltaRow (E j) i) (by
      intro A
      ext i j
      cases h : E j <;> simp [h,deltaRow,Flip.reflect])

theorem phase_update (s : Bits d) (b : Bits (n-d)) (j : Fin M) :
    let r := join e Bool (s,b)
    Flip.reflect (E j) (Direct.signal g p r ∅ j) -
      dotProduct (binaryEmbed r) (deltaRow (E j)) =
      Direct.signal g p r ∅ j - Q s j + gamePhase a g p e s j := by
  dsimp only
  have hz : Q s j = Orbit.spread e g p (products (fun _ ↦ false) s) j :=
    congrFun (genuine_phase g p e s).symm j
  cases h : tag g p e j with
  | none => simp [desc,h,hz,gamePhase,read,Flip.reflect,deltaRow,dotProduct]
  | some x =>
    obtain ⟨u,w⟩ := x
    rw [inside g p e s b j u w h, sub_self, zero_add, hz]
    cases ha : a u
    · simp [desc,h,ha,gamePhase,read,Flip.reflect,deltaRow,dotProduct,products]
    cases hi : s (Half.pair u).1 <;> cases hj : s (Half.pair u).2 <;>
      simp [desc,h,ha,gamePhase,read,Flip.reflect,deltaRow,dotProduct,products,
        binaryEmbed,join,hi,hj]

def observe (D : Observer g n p) (s : Bits d) (b : Bits (n-d)) (X : Raw) :=
  liftObserver g n p D (X.1, X.2 + Direct.signal g p (join e Bool (s,b)) ∅ -
    Q s + gamePhase a g p e s)

theorem transform (D : Observer g n p) (s : Bits d) (b : Bits (n-d)) (A : Mat) (f : V) :
    let r := join e Bool (s,b)
    let A' := maskPerm g p e a A
    Direct.observe g p (D ∘ publicMap g p e a) r ∅ (A,vecMul (binaryEmbed r) A + f) =
      observe g p e a D s b (A',vecMul (binaryEmbed r) A' + fun j ↦ Flip.reflect (E j) (f j)) := by
  simp only [Direct.observe, Function.comp_apply, liftObserver, publicMap,
    readView_storeTranscript, observe]
  apply congrArg D
  apply congrArg (storeTranscript g)
  refine Prod.ext rfl ?_
  funext j
  have h := phase_update g p e a s b j
  dsimp only at h
  have hp (i : Fin n) : (maskPerm g p e a A) i j =
      Flip.reflect (E j) (A i j) + deltaRow (E j) i := rfl
  simp only [update, Pi.add_apply, Pi.sub_apply, vecMul, dotProduct, hp, mul_add,
    Finset.sum_add_distrib]
  cases hc : (E j).isSome <;> simp [Flip.reflect,hc,dotProduct,mul_neg] at h ⊢ <;>
    linear_combination h

variable (D : Observer g n p) (R rounds : ℕ)
local notation "U" => UniformInterval.draw q R
local notation "W" => UniformInterval.sample q R rounds

theorem law (s : Bits d) (b : Bits (n-d)) :
    let r := join e Bool (s,b)
    score (Twin.fixed U M r) (Direct.observe g p (D ∘ publicMap g p e a) r ∅) =
      score (Twin.fixed U M r) (observe g p e a D s b) := by
  dsimp only
  unfold score
  apply congrArg ENNReal.toReal
  apply probOutput_congr rfl
  simp only [Twin.fixed, bind_assoc, pure_bind, transform]
  let P := maskPerm g p e a
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross P P.bijective]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  have he : evalDist ((fun f j ↦ Flip.reflect (E j) (f j)) <$> ProbComp.sampleIID M U) =
      evalDist (ProbComp.sampleIID M U) := by
    rw [ProbComp.sampleIID, FiniteProduct.map_fin_mOfFn _ _ (fun j ↦ Flip.reflect (E j))]
    exact FiniteProduct.evalDist_fin_mOfFn_congr _ _ _ fun j ↦ Flip.symmetry R _
  have hr := SharedRandomness.evalDist_bind_eq_of_evalDist_eq he
    (fun f ↦ observe g p e a D s b (P A, vecMul (binaryEmbed (join e Bool (s,b))) (P A) + f))
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] at hr
  exact hr

theorem normalized (χ : ProbComp (ZMod q)) :
    accept g p D e χ (gamePhase a g p e) =
      𝔼 s, 𝔼 b, score (Twin.fixed χ M (join e Bool (s,b))) (observe g p e a D s b) := by
  have he : evalDist (Restriction.game e g p χ D (gamePhase a g p e)) = evalDist (do
      let s ← $ᵗ Bits d
      let b ← $ᵗ Bits (n-d)
      Twin.fixed χ M (join e Bool (s,b)) >>= observe g p e a D s b) := by
    simp only [Restriction.game, Restriction.reduce, Twin.fixed, bind_assoc, pure_bind]
    refine evalDist_bind_congr' _ fun s ↦ ?_
    rw [rotate]
    refine evalDist_bind_congr' _ fun b ↦ ?_
    let L := (masks (q := q) (m := M) e).trans (Equiv.subRight (Restriction.shift e g p b))
    conv_rhs => rw [← split_draw L]
    refine evalDist_bind_congr' _ fun A ↦ ?_
    rw [evalDist_bind_bind_swap]
    refine evalDist_bind_congr' _ fun B ↦ ?_
    refine evalDist_bind_congr' _ fun f ↦ ?_
    have hz : (offset (join e Bool (s,b)) ∅ : Fin n → ZMod q) = 0 := by
      ext; simp [offset]
    have hq : Layout.cross g n p 0 = 0 := by
      funext j
      unfold Layout.cross
      refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) j <;> simp <;> rfl
    rw [extend_eq, observe, Direct.signal, hz, hq, sub_zero]
    simp only [L, Equiv.trans_apply, Equiv.subRight_apply, Restriction.internal]
    congr 3
    abel
  unfold accept score
  rw [probOutput_congr rfl he]
  simp only [BlockBinary.probOutput_bind_uniform_fintype_toReal,Fintype.expect_eq_sum_div_card]

theorem genuine_score (χ : ProbComp (ZMod q)) :
    score (real g n p χ) D =
      𝔼 s, 𝔼 b, score (Twin.fixed χ M (join e Bool (s,b)))
        (Direct.observe g p D (join e Bool (s,b)) ∅) := by
  have h := normalized g p e (fun _ ↦ false) D χ
  have he (s : Bits d) (b : Bits (n-d)) :
      observe g p e (fun _ ↦ false) D s b =
        Direct.observe g p D (join e Bool (s,b)) ∅ := by
    funext x
    simp only [observe, Direct.observe, genuine_phase, sub_add_cancel]
  have hh : gamePhase (fun _ ↦ false) g p e = Q := funext (genuine_phase g p e)
  simp only [accept, hh, he] at h
  unfold score
  rw [← probOutput_congr rfl (Restriction.full e g p χ D)]
  exact h

theorem transfer :
    |score (real g n p W) (D ∘ publicMap g p e a) -
      accept g p D e W (gamePhase a g p e)| ≤ 2 * ((M:ℝ) * (1/2:ℝ)^rounds) := by
  rw [genuine_score g p e, normalized, ← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun s _ ↦ ?_)
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun b _ ↦ ?_)
  rw [two_mul]
  refine (abs_sub_le _ (score (Twin.fixed U M (join e Bool (s,b)))
    (Direct.observe g p (D ∘ publicMap g p e a) (join e Bool (s,b)) ∅)) _).trans
    (add_le_add (Flip.score_distance R rounds _ _) ?_)
  rw [law, abs_sub_comm]
  exact Flip.score_distance R rounds _ _

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch
