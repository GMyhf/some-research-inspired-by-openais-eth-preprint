import Paper7.AlgebraPermissionReceiverFeatures
import Paper7.AlgebraPermissionJointPrice

/-! A record has a real sender on one physical side and possibly many
base-coordinate outputs on the other. Its public linear readout shares the
same actual row features. The original common CNF restriction prices every
record at its own cut, including the equal-weight decision minor. -/
namespace Paper7.ReceiverPhysical
open Finset CopyCuts FinitePrecision ReceiverCells ReceiverFeatures
open scoped Classical BigOperators
variable {N K k v:ℕ} {Q J A R L F:Type} [Field L] {C:Q→Port N K→Bool}
abbrev Side (C:Q→Port N K→Bool) (q:Q) (b:Bool):={i:Port N K//C q i=b}→Bool

structure Record (C:Q→Port N K→Bool) (L:Type) where
  cut:Q
  count:ℕ
  sizes:Fin count→ℕ
  precision:ℕ
  caps:List ℕ
  coordinates:ℕ
  sender:Side C cut true→Box sizes
  output:Box sizes→Side C cut false→Fin coordinates→Word precision
  legal:∀y i,Staged sizes caps precision (fun x=>output x y i)
  scale:Fin coordinates→L

variable (b:Record C L)
abbrev Keys:=Feature b.sizes (depthOfSchedule b.caps) b.precision
noncomputable def representative (a:Side C b.cut true) (y:Side C b.cut false) (i:Fin b.coordinates):ℤ:=
  ∑m:Keys b,basis (b.sender a) m*amplitude (fun x y=>b.output x y i) m y

omit [Field L] in
theorem correct (a:Side C b.cut true) (y:Side C b.cut false) (i:Fin b.coordinates):
    (representative b a y i:Word b.precision)=b.output (b.sender a) y i:=
  represents _ (fun z=>staged_local (b.legal z i)) _ _

noncomputable def readout (x:Port N K→Bool):L:=
  ∑i,b.scale i*(representative b (fun p=>x p.val) (fun p=>x p.val) i:L)

noncomputable def term (m:Keys b):Term C L where
  atCut:=b.cut
  scale:=1
  yes a:=(basis (b.sender a) m:L)
  no y:=∑i,b.scale i*(amplitude (fun x y=>b.output x y i) m y:L)

theorem expansion (x:Port N K→Bool):(∑m:Keys b,work C (term b m) x)=readout b x:=by
  unfold readout work term representative
  simp only [one_mul,Int.cast_sum,Int.cast_mul,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro m _;ring

omit [Field L] in
theorem capacity (hp:0<b.precision):Fintype.card (Keys b)≤
    2^(b.count*(depthOfSchedule b.caps+1))*(b.count+b.precision-1).choose b.count:=by
  simpa using feature_count b.sizes (depthOfSchedule b.caps) b.precision hp

variable [Fintype J] (B:J→Record C L)
abbrev All:=(j:J)×Keys (B j)
noncomputable def terms (t:All B):Term C L:=term (B t.1) t.2

theorem grouped (x:Port N K→Bool):(∑t:All B,work C (terms B t) x)=∑j,readout (B j) x:=by
  rw [Fintype.sum_sigma];exact sum_congr rfl (fun j _=>expansion (B j) x)

theorem budget (m:Q→ℕ):(∑t:All B,1/(2:ℚ)^m (terms B t).atCut)=
    ∑j,(Fintype.card (Keys (B j)):ℚ)/(2:ℚ)^m (B j).cut:=by
  rw [Fintype.sum_sigma]
  simp [terms,term,div_eq_mul_inv]

variable [CommRing R] [Field F] (s:WordRestriction.Source N k K v A) (orient:Fin k→Bool)
  (cost:Q→ℕ) (width:∀q,cost q≤k)
  (balanced:∀q,(cost q:ℚ)≤|BangCore.dot (AnalysisSplit.vec (SixFactors.owner s C false) (SixFactors.owner s C true) q) (BangCore.bitSign ∘ orient)|)
  (root:Fin N) (large:2≤N) (φ:R→+*L) (ψ:R→+*F) (inj:Function.Injective φ)
  (O:(Port N K→Bool)→R) (row:∀x,φ (O x)=∑j,readout (B j) x)

include width balanced large inj row in
theorem original:
    (((2:F)=0)→(∀x,ψ (O x)=(countCNF root x:F))→
      1≤∑j,(Fintype.card (Keys (B j)):ℚ)/2^cost (B j).cut) ∧
    ((∀x,countCNF root x≤1→ψ (O x)=(countCNF root x:F))→
      1/(k+1:ℚ)≤∑j,(Fintype.card (Keys (B j)):ℚ)/2^cost (B j).cut):=by
  have eqn (x):= (row x).trans (grouped B x).symm
  have w (t:All B):=width (terms B t).atCut
  constructor
  · intro two accurate
    rw [←budget]
    exact TwoPrices.rank_one k _ w (SixFactors.count s orient cost balanced root large φ ψ inj O (terms B) eqn two accurate)
  · intro accurate
    rw [←budget]
    exact TwoPrices.promise_one k _ w (SixFactors.decision s orient cost balanced root large φ ψ inj O (terms B) eqn accurate)

#print axioms correct
#print axioms expansion
#print axioms capacity
#print axioms original
end Paper7.ReceiverPhysical
