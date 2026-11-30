import Paper7.AlgebraBridgeOrdinaryPadded
import Paper7.AlgebraPermissionBridgeQuery

/-! Physically concatenate two ordinary endpoint-query graphs, with
one new forward connector and no oracle invocation. Every output
matrix bit and both shifted endpoints are generated from the files. -/
noncomputable section
namespace Paper7.PermissionBridgeOrdinary.CoreQuery
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers
open PermissionBridgeQuery (Query)

def graph (p:Query):GraphFile:=⟨p.n,p.graph⟩
def arc (p:Query):ArcQuery:=⟨graph p,p.start,p.last⟩
def raw (p:Query):Word:=(arc p).raw
def source (p:Query×Query):Word:=pair (raw p.1) (raw p.2)

def mixed (p q:Query) (i j:ℕ):Bool:=
  (graph p).atNat i j ||
    (decide (p.n ≤ i ∧ p.n ≤ j) && (graph q).atNat (i-p.n) (j-p.n)) ||
    decide (i=p.last.val ∧ j=p.n+q.start.val)

theorem mixed_sum (p q:Query) (x y:Fin p.n⊕Fin q.n):
    mixed p q (finSumFinEquiv x).val (finSumFinEquiv y).val=PermissionBridgeQuery.connect p q x y:=by
  rcases x with i|i <;>rcases y with j|j
  · change mixed p q i.val j.val=p.graph i j
    have h:¬(p.n ≤ i.val ∧ p.n ≤ j.val):=by have:=i.isLt;omega
    have b:¬(i.val=p.last.val ∧ j.val=p.n+q.start.val):=by have:=j.isLt;omega
    simp only [mixed,h,b,decide_false,Bool.false_and,Bool.or_false,GraphFile.atNat_in]
    rfl
  · change mixed p q i.val (p.n+j.val)=decide (i=p.last ∧ j=q.start)
    have h:¬(p.n ≤ i.val ∧ p.n ≤ p.n+j.val):=by have:=i.isLt;omega
    have off:(graph p).atNat i.val (p.n+j.val)=false:=GraphFile.atNat_out_right _ _ _ (by change p.n ≤ _;omega)
    simp only [mixed,off,h,decide_false,Bool.false_and,Bool.false_or,Nat.add_left_cancel_iff,Fin.val_inj]
  · change mixed p q (p.n+i.val) j.val=false
    have h:¬(p.n ≤ p.n+i.val ∧ p.n ≤ j.val):=by have:=j.isLt;omega
    have b:¬(p.n+i.val=p.last.val ∧ j.val=p.n+q.start.val):=by have:=p.last.isLt;omega
    have off:(graph p).atNat (p.n+i.val) j.val=false:=GraphFile.atNat_out_left _ _ _ (by change p.n ≤ _;omega)
    simp only [mixed,off,h,b,decide_false,Bool.false_and,Bool.false_or]
  · change mixed p q (p.n+i.val) (p.n+j.val)=q.graph i j
    have h:p.n ≤ p.n+i.val ∧ p.n ≤ p.n+j.val:=by omega
    have b:¬(p.n+i.val=p.last.val ∧ p.n+j.val=p.n+q.start.val):=by have:=p.last.isLt;omega
    have off:(graph p).atNat (p.n+i.val) (p.n+j.val)=false:=GraphFile.atNat_out_left _ _ _ (by change p.n ≤ _;omega)
    simp only [mixed,off,h,b,decide_false,Bool.false_or,
      Bool.or_false,Nat.add_sub_cancel_left,GraphFile.atNat_in]
    rfl

theorem mixed_exact (p q:Query) (i j:Fin (p.n+q.n)):
    mixed p q i.val j.val=(PermissionBridgeQuery.append p q).graph i j:=by
  have h:=mixed_sum p q (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
  simpa only [Equiv.apply_symm_apply,PermissionBridgeQuery.append] using h

theorem appended_graph:Computes source (fun p=>(graph (PermissionBridgeQuery.append p.1 p.2)).raw):=by
  have original_:Computes source source:=(copy source).computes
  have size:N source (fun p=>p.1.n+p.2.n):=
    plus original_.first.first.first original_.second.first.first
  apply GraphFile.write source (fun p=>graph (PermissionBridgeQuery.append p.1 p.2)) size
  let A:=Σp:Query×Query,Fin (p.1.n+p.2.n)×Fin (p.1.n+p.2.n)
  let ctx:=fun p:A=>pair (source p.1) (pair (tally p.2.1.val) (tally p.2.2.val))
  have file:Computes ctx ctx:=(copy ctx).computes
  have n:N ctx (fun p=>p.1.1.n):=file.first.first.first.first
  have row:N ctx (fun p=>p.2.1.val):=file.second.first
  have col:N ctx (fun p=>p.2.2.val):=file.second.second
  have left:=GraphFile.read_nat ctx (fun p=>graph p.1.1) file.first.first.first
    (fun p=>p.2.1.val) (fun p=>p.2.2.val) row col
  have right:=GraphFile.read_nat ctx (fun p=>graph p.1.2) file.first.second.first
    (fun p=>p.2.1.val-p.1.1.n) (fun p=>p.2.2.val-p.1.1.n) (minus row n) (minus col n)
  have active:Computes ctx (fun p=>[decide (p.1.1.n ≤ p.2.1.val ∧ p.1.1.n ≤ p.2.2.val)]):=by
    apply (and_ (negate (lt_ row n)) (negate (lt_ col n))).congr
    intro p
    apply congrArg (fun b=>[b])
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,not_lt]
  have bridge:Computes ctx (fun p=>[decide (p.2.1.val=p.1.1.last.val ∧ p.2.2.val=p.1.1.n+p.1.2.start.val)]):=by
    apply (and_ (equals row file.first.first.second.second)
      (equals col (plus n file.first.second.second.first))).congr
    intro p;simp only [Bool.decide_and,arc]
  apply (or_ (or_ left (and_ active right)) bridge).congr
  intro p
  exact congrArg (fun b=>[b]) (mixed_exact p.1.1 p.1.2 p.2.1 p.2.2)

theorem original:Computes source (fun p=>raw (PermissionBridgeQuery.append p.1 p.2)):=by
  have src:Computes source source:=(copy source).computes
  have last_:N source (fun p=>p.1.n+p.2.last.val):=
    plus src.first.first.first src.second.second.second
  exact appended_graph.both (src.first.second.first.both last_)

end Paper7.PermissionBridgeOrdinary.CoreQuery
#print axioms Paper7.PermissionBridgeOrdinary.CoreQuery.mixed_exact
#print axioms Paper7.PermissionBridgeOrdinary.CoreQuery.original
