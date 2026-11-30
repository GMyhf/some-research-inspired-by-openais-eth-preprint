import Paper7.AlgebraPermissionReceiverHosts
import Paper7.AlgebraEuclideanNetwork

/-! A public linear observable of several coordinates shares the row
space of their horizontally concatenated matrix. Its rank-one terms may
be mixed with separately justified models on other physical cuts. -/
namespace Paper7.PermissionMixedForm
open Finset CopyCuts
open scoped Classical BigOperators
variable {X Y V F L:Type} [Field F] [Field L]

structure Form (X Y L:Type) where
  capacity:ℕ
  left:X→Fin capacity→L
  right:Fin capacity→Y→L

def value (b:Form X Y L) (x:X) (y:Y):L:=∑i,b.left x i*b.right i y

noncomputable def fromRank [Fintype X] [Fintype Y] (M:Matrix X Y F) (n:ℕ) (h:M.rank≤n):Form X Y F:=
  let ex:=EuclideanCuts.rank_factors M n h
  ⟨n,ex.choose,ex.choose_spec.choose⟩

theorem fromRank_value [Fintype X] [Fintype Y] (M:Matrix X Y F) (n:ℕ) (h:M.rank≤n) (x:X) (y:Y):
    value (fromRank M n h) x y=M x y:=by
  exact congrFun (congrFun (EuclideanCuts.rank_factors M n h).choose_spec.choose_spec x) y

def observable {n:ℕ} (b:Form X (Y×Fin n) F) (φ:F→+*L) (scale:Fin n→L):Form X Y L:=
  ⟨b.capacity,fun x m=>φ (b.left x m),fun m y=>∑i,scale i*φ (b.right m (y,i))⟩

theorem readout {n:ℕ} (b:Form X (Y×Fin n) F) (φ:F→+*L) (scale:Fin n→L) (x:X) (y:Y):
    value (observable b φ scale) x y=∑i,scale i*φ (value b x (y,i)):=by
  simp only [value,observable,map_sum,map_mul,mul_sum];rw [sum_comm];apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro m _;ring

variable {N K k v:ℕ} {Q J A R:Type} {C:Q→Port N K→Bool}
structure Record (C:Q→Port N K→Bool) (L:Type) where
  cut:Q
  form:Form (ReceiverPhysical.Side C cut true) (ReceiverPhysical.Side C cut false) L

def result (b:Record C L) (x:Port N K→Bool):L:=value b.form (fun p=>x p.val) (fun p=>x p.val)

def atKey (b:Record C L) (i:Fin b.form.capacity):Term C L where
  atCut:=b.cut
  scale:=1
  yes x:=b.form.left x i
  no y:=b.form.right i y

variable [Fintype J] (B:J→Record C L)
abbrev Keys:=(j:J)×Fin (B j).form.capacity
def term (t:Keys B):Term C L:=atKey (B t.1) t.2

theorem expansion (x:Port N K→Bool):(∑t:Keys B,work C (term B t) x)=∑j,result (B j) x:=by
  rw [Fintype.sum_sigma];simp [result,value,term,atKey,work]

theorem budget (m:Q→ℕ):(∑t:Keys B,1/(2:ℚ)^m (term B t).atCut)=∑j,((B j).form.capacity:ℚ)/(2:ℚ)^m (B j).cut:=by
  rw [Fintype.sum_sigma];simp [term,atKey,div_eq_mul_inv]

variable [CommRing R] {H:Type} [Field H] (s:WordRestriction.Source N k K v A) (orient:Fin k→Bool)
  (m:Q→ℕ) (width:∀q,m q≤k)
  (balanced:∀q,(m q:ℚ)≤|BangCore.dot (AnalysisSplit.vec (SixFactors.owner s C false) (SixFactors.owner s C true) q) (BangCore.bitSign ∘ orient)|)
  (root:Fin N) (large:2≤N) (φ:R→+*L) (ψ:R→+*H) (inj:Function.Injective φ)
  (out:(Port N K→Bool)→R) (row:∀x,φ (out x)=∑j,result (B j) x)

include width balanced large inj row in
theorem original:
    (((2:H)=0)→(∀x,ψ (out x)=(countCNF root x:H))→1≤∑j,((B j).form.capacity:ℚ)/2^m (B j).cut) ∧
    ((∀x,countCNF root x≤1→ψ (out x)=(countCNF root x:H))→1/(k+1:ℚ)≤∑j,((B j).form.capacity:ℚ)/2^m (B j).cut):=by
  have eqn (x):=(row x).trans (expansion B x).symm
  have w (t:Keys B):=width (term B t).atCut
  constructor
  · intro two accurate;rw [←budget];exact TwoPrices.rank_one k _ w (SixFactors.count s orient m balanced root large φ ψ inj out (term B) eqn two accurate)
  · intro accurate;rw [←budget];exact TwoPrices.promise_one k _ w (SixFactors.decision s orient m balanced root large φ ψ inj out (term B) eqn accurate)

include width balanced large inj row in
theorem decision_minor (accurate:∀x,countCNF root x≤1→ψ (out x)=(countCNF root x:H)):
    (k.choose (k/2):ℚ)/2^k≤∑j,((B j).form.capacity:ℚ)/2^m (B j).cut:=by
  have eqn (x):=(row x).trans (expansion B x).symm
  have w (t:Keys B):=width (term B t).atCut
  rw [←budget]
  exact TwoPrices.normalize _ k _ w (SixFactors.decision s orient m balanced root large φ ψ inj out (term B) eqn accurate)

#print axioms decision_minor
#print axioms fromRank_value
#print axioms readout
#print axioms original
end Paper7.PermissionMixedForm
