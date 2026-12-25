module
public import FormalProof4FHE.HasteBoots.WhirEtaCounting
public import FormalProof4FHE.HasteBoots.WhirStoppedCache
public import FormalProof4FHE.HasteBoots.WhirAuthenticatedChain

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirEtaTransfer
open WhirGoldFour (K)
open WhirEtaAgreement WhirEtaCounting WhirOodBinding
open WhirAuxLinear (combine trap count)
open WhirBooleanRows (weight decode)
open WhirAgreement (matchesAt)
open WhirCosetEvaluation (domain)
open WhirPriorScalars (View Request Ready rate)
open WhirSharedSumcheck (etaTag)
open WhirSharedMachine (history shared)
open NativeRootMessage (Digest)
open WhirMultiProof (Cache)
open InputIndexedOracle NativeTranscript Polynomial MeasureTheory Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000

structure Frame where
  xs : Fin (2^17) → K
  distinct : Function.Injective xs
  words : Rows K (2^17)
  weights : ℕ → K
  claims : Fin 5 → K

section
variable {F : Type} [Field F] [Fintype F]

def gaps (w : ℕ → F) (c : Fin 5 → F) (p : Witness F) :=
  fun j => weight 15 w (p j) - c j

def extra (w : ℕ → F) (c : Fin 5 → F) (p : Witness F) :=
  univ.filter (trap (gaps w c p))

theorem unbatch (w : ℕ → F) (c : Fin 5 → F) (p : Witness F) (z : F)
    (outside : z ∉ extra w c p) (ok : weight 15 w (join p z) = combine c z) :
    ∀ j, weight 15 w (p j) = c j := by
  have eq : combine (gaps w c p) z = 0 := by
    simp only [combine,gaps,mul_sub,sum_sub_distrib,sub_eq_zero]
    simpa only [join,← smul_eq_C_mul,map_sum,map_smul,smul_eq_mul,combine] using ok
  unfold extra at outside
  rw [mem_filter,not_and] at outside
  have clean := outside (mem_univ _)
  exact fun j => sub_eq_zero.mp (WhirAuxLinear.recover (gaps w c p) z clean eq j)

omit [Fintype F] in
theorem dot_eq {d : ℕ} (p : F[X]) (a w : ℕ → F) (rep : ∀ j < 2^d, decode d p.coeff j = a j) :
    weight d w p = WhirSharedSumcheck.dot (2^d) a w := by
  change WhirBooleanRows.dot d (decode d p.coeff) w = _
  apply sum_congr rfl
  intro i hi
  rw [rep i (mem_range.mp hi)]

omit [Field F] in
theorem filter_size (P : F → Prop) [DecidablePred P] (e : Finset F) (n : ℕ) (le : e.card < n)
    (out : ∀ x ∉ e, ¬ P x) : (univ.filter P).card ≤ n := by
  refine (card_le_card ?_).trans le.le
  intro x hx
  by_contra h
  exact out x h (mem_filter.mp hx).2

end

def Solved (f : Frame) :=
  ∃ r : Witness K, (∀ j, (r j).natDegree < 2^15) ∧
    initial.A ≤ (univ.filter fun i => ∀ j, (r j).eval (f.xs i) = f.words j i).card ∧
    ∀ j, weight 15 f.weights (r j) = f.claims j

def Good (f : Frame) (z : K) :=
  ∀ p : K[X], p.natDegree < 2^15 → initial.A ≤ (matchesAt f.xs (batch f.words z) p).card →
    weight 15 f.weights p = combine f.claims z → Solved f

def bad (f : Frame) (z : K) := ¬ Good f z

theorem good_count (f : Frame) : (univ.filter (bad f)).card ≤ 2^85 := by
  obtain ⟨e,sz,h⟩ := auxiliary f.xs f.words f.distinct (extra f.weights f.claims)
    (fun r => count (gaps f.weights f.claims r))
  apply filter_size _ e _ sz
  intro z he hn
  apply hn
  intro p dp many eq
  obtain ⟨r,dr,er,exactSet,out⟩ := h z he p (by omega) many
  change p = join r z at er
  rw [er] at eq
  refine ⟨r,fun j => by have := dr j; omega,?_,unbatch _ _ _ _ out eq⟩
  refine many.trans (card_le_card ?_)
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,(exactSet i).mp (mem_filter.mp hi).2⟩

def Linked (f : Frame) (z : K) (x : Node 15) :=
  (∃ e : Fin (2^(x.root.b+x.root.k)) ≃ Fin (2^17),
    (∀ i, domain x.root.w (x.root.b+x.root.k) i = f.xs (e i)) ∧
    ∀ i, x.root.flat i = batch f.words z (e i)) ∧
  initial.A ≤ x.root.cert.A ∧ x.state.size = 2^15 ∧
  x.state.weight = f.weights ∧ x.state.sigma = combine f.claims z

theorem transfer {f : Frame} {z : K} {x : Node 15}
    (ok : Good f z) (link : Linked f z x) (done : x.ok) : Solved f := by
  obtain ⟨⟨e,pts,letters⟩,le,sz,wt,claim⟩ := link
  obtain ⟨i,near,corr⟩ := done
  let a := row x.root i
  let p := polynomial 15 a
  have dp := degree 15 a
  have rep := represents_poly 15 a
  apply ok p dp
  · unfold Root.near at near
    refine (le.trans near).trans ?_
    rw [← card_image_of_injective _ e.injective]
    apply card_le_card
    intro j hj
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hj
    have eq := (mem_filter.mp hl).2
    rw [pts,letters,value_eq dp rep] at eq
    exact mem_filter.mpr ⟨mem_univ _,eq⟩
  · change WhirSharedSumcheck.dot x.state.size a x.state.weight = x.state.sigma at corr
    rw [sz,wt,claim] at corr
    exact (dot_eq (d := 15) p a f.weights rep).trans corr

variable {S R : Type} (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)
    {r g : ℕ} (profile : Digest) (plan : Fin r → Request) (frame : Input → Cache → View r → Frame)

def snapshot (pre : Input) (v : View r) (u : World) :=
  frame pre (WhirStoppedCache.frozenCache step start q
    (WhirRowSearch.streamKey profile etaTag pre) u) v

theorem numeric : rate q (2^85) ≤ (q : ENNReal) * (1 / 2^170) := by
  have nz : 0 < WhirParameters.goldExt4Size := by decide +kernel
  unfold rate
  apply mul_le_mul_of_nonneg_left _ bot_le
  rw [ENNReal.div_le_iff (by positivity) (by finiteness),mul_comm (1 / 2^170 : ENNReal),
    ← mul_div_assoc,mul_one]
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness))]
  exact_mod_cast (show (2^85)*2^170 ≤ WhirParameters.goldExt4Size by decide +kernel)

theorem charged :
    ∃ exc : Set World, law exc ≤ (q : ENNReal) * (1 / 2^170) ∧
      ∀ u ∉ exc, ∀ pre post z,
        WhirGamma.completed profile etaTag pre post z (shared u) (history step q start u).2 →
        ∀ v, Ready profile pre plan u v → Good (snapshot step start q profile frame pre v u) z := by
  obtain ⟨e,sz,h⟩ := WhirStoppedCache.charge step start q profile etaTag plan
    (fun pre c v => bad (frame pre c v)) (2^85) (fun pre c v => good_count (frame pre c v))
  exact ⟨e,sz.trans (numeric q),fun u out pre post z done v ready =>
    not_not.mp (h u out pre post z done v ready)⟩
open WhirMultiProof (BaseProof GroupProof mixed rows)
open WhirFoldTransfer (layout)

def grouped (c : Config 15 2 13 106 g) (ctx : Digest) (base : Fin 4 → BaseProof 2)
    (mask : GroupProof 4 2) (w : ℕ → K) (claims : Fin 5 → K) : Frame where
  xs := domain c.w 17
  distinct := by
    simpa using WhirCosetEvaluation.injective (b := 17) (k := 0)
      (w := c.w) WhirGoldFour.two (by decide) (by decide) c.half
  words := fun j i => rows base mask ctx 15 ((layout 15 2).symm i).1 ((layout 15 2).symm i).2 j
  weights := w
  claims := claims

theorem grouped_link (c : Config 15 2 13 106 g) (ctx : Digest) (base : Fin 4 → BaseProof 2)
    (mask : GroupProof 4 2) (w : ℕ → K) (claims : Fin 5 → K) (z : K)
    (threshold : initial.A ≤ c.cert.A) (state : WhirSharedSumcheck.State K)
    (sz : state.size = 2^15) (wt : state.weight = w) (sum : state.sigma = combine claims z) :
    Linked (grouped c ctx base mask w claims) z
      ⟨c.src (mixed base mask ctx z),state⟩ :=
  ⟨⟨Equiv.refl _,fun _ => rfl,fun _ => rfl⟩,threshold,sz,wt,sum⟩


theorem sound (cfg : Auxiliary S R q g)
    (slots : Fin 8 → WhirAuthenticatedChain.Slot S R) (hq : q ≤ 2^128) :
    ∃ exc : Set World, law exc ≤
        ((q : ENNReal) * (1 / 2^168 + 1 / 2^381) + ((q+1 : ℕ) : ENNReal) * (1 / 2^128))
          + (q : ENNReal) * (1 / 2^170) ∧
      ∀ u ∉ exc, WhirAuthenticatedChain.All step start q slots u ∧
        ∀ pre post z, WhirGamma.completed profile etaTag pre post z (shared u) (history step q start u).2 →
        ∀ v, Ready profile pre plan u v → ∀ x,
          Linked (snapshot step start q profile frame pre v u) z x →
          Chain step start q cfg u x → Solved (snapshot step start q profile frame pre v u) := by
  obtain ⟨e,sz,h⟩ := WhirAuthenticatedChain.auxiliary step start q slots cfg le_rfl hq
  obtain ⟨t,bt,ht⟩ := charged step start q profile plan frame
  refine ⟨e ∪ t,(measure_union_le _ _).trans (add_le_add sz bt),?_⟩
  intro u out
  obtain ⟨auth,ok⟩ := h u (fun he => out (.inl he))
  refine ⟨auth,?_⟩
  intro pre post z done v ready x link path
  exact transfer (ht u (fun he => out (.inr he)) pre post z done v ready) link (ok x path)

end
end FormalProof4FHE.HasteBoots.WhirEtaTransfer
