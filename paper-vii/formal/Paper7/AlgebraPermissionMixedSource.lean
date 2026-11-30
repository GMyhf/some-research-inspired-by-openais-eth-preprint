import Paper7.AlgebraPermissionMixedModels

/-! All legal receiver models can coexist on the two printed layouts. The
record precision, scalar ring, number of observed coordinates, cut, and
coefficient field can all vary with the record. Its integral representatives
are fixed before correctness of the combined observable is requested. -/
namespace Paper7.PermissionMixedSource
open Finset CopyCuts PermissionMixedForm PermissionMixedModels
open scoped Classical BigOperators
variable {N K k v:ℕ} {Q J A L:Type} [Field L] [Fintype J] {C:Q→Port N K→Bool}
variable (q:J→Q) (b n:J→ℕ) (O W D:J→Type) [∀j,CommRing (O j)] [∀j,Field (D j)]
  (red:∀j,O j→W j) (emb:∀j,O j→+*D j) (join:∀j,D j→+*L)
  (obs:∀j,ReceiverPhysical.Side C (q j) true→(ReceiverPhysical.Side C (q j) false×Fin (b j))→W j)
  (models:∀j,Represents (red j) (emb j) (obs j) (n j)) (weight:∀j,Fin (b j)→L)
abbrev Data:=∀j,Matrix (ReceiverPhysical.Side C (q j) true) (ReceiverPhysical.Side C (q j) false×Fin (b j)) (O j)

def line (M:Data (C:=C) q b O) (x:Port N K→Bool):L:=∑j,∑i,weight j i*join j (emb j (M j (fun p=>x p.val) ((fun p=>x p.val),i)))

include models in
theorem build:
    ∃M:Data (C:=C) q b O,(∀j x y,red j (M j x y)=obs j x y) ∧ ∃B:J→Record C L,
      (∀j,(B j).cut=q j ∧ (B j).form.capacity=n j) ∧ ∀x,(∑j,result (B j) x)=line q b O D emb join weight M x:=by
  choose M precise f size evaluates using models
  let B:J→Record C L:=fun j=>⟨q j,observable (f j) (join j) (weight j)⟩
  refine ⟨M,precise,B,fun j=>⟨rfl,size j⟩,?_⟩
  intro x;unfold line;apply sum_congr rfl;intro j _
  exact (readout (f j) (join j) (weight j) _ _).trans (by simp only [evaluates];rfl)

variable {R H:Type} [CommRing R] [Field H] (s:WordRestriction.Source N k K v A) (orient:Fin k→Bool)
  (m:Q→ℕ) (width:∀z,m z≤k)
  (balanced:∀z,(m z:ℚ)≤|BangCore.dot (AnalysisSplit.vec (SixFactors.owner s C false) (SixFactors.owner s C true) z) (BangCore.bitSign ∘ orient)|)
  (root:Fin N) (large:2≤N)

include models width balanced large in
theorem original:
    ∃M:Data (C:=C) q b O,(∀j x y,red j (M j x y)=obs j x y) ∧
    ∀(φ:R→+*L) (ψ:R→+*H) (_:Function.Injective φ) (out:(Port N K→Bool)→R)
      (_:∀x,φ (out x)=line q b O D emb join weight M x),
      (((2:H)=0)→(∀x,ψ (out x)=(countCNF root x:H))→1≤∑j,(n j:ℚ)/2^m (q j)) ∧
      ((∀x,countCNF root x≤1→ψ (out x)=(countCNF root x:H))→(k.choose (k/2):ℚ)/2^k≤∑j,(n j:ℚ)/2^m (q j)):=by
  obtain ⟨M,precise,B,info,eval_⟩:=build q b n O W D red emb join obs models weight
  refine ⟨M,precise,?_⟩
  intro φ ψ inj out row
  have formula (x):= (row x).trans (eval_ x).symm
  have h:=PermissionMixedForm.original B s orient m width balanced root large φ ψ inj out formula
  have sharp:=PermissionMixedForm.decision_minor B s orient m width balanced root large φ ψ inj out formula
  have cap:∀j,(B j).form.capacity=n j:=fun j=>(info j).2
  have cut:∀j,(B j).cut=q j:=fun j=>(info j).1
  simpa only [cap,cut] using And.intro h.1 sharp

#print axioms build
#print axioms original
end Paper7.PermissionMixedSource
