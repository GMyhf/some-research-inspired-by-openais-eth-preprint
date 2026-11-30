import Paper7.OrdinaryMenuBaselineOrdinals

/-! An old wire has its original literal/variable endpoints. Every new
wire has a unary left endpoint and one right endpoint shared by the two
ports of its unit. This computes the actual full left and right indices
from the CNF and any one public seat coordinate. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.Layout
open SourceSeats SourceFormula SourceFilling SourceHost NativeNetwork NativePackets MarkerHost
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical MainUniform.Numbers
open scoped Classical
attribute [local irreducible] Prints Computes
set_option maxHeartbeats 550000
def graph(q:Layout):=MarkerHost.host q.baseGraph_ (MarkedSeats.blocks q.a 64 q.h) q.a
abbrev variableOrder(q:Layout):=OrdinaryMenuPublic.rows (h:=q.h) (sideOwner q.p.F) (rows q.p) (cols q.p) q.variables
abbrev clauseOrder(q:Layout):=OrdinaryMenuPublic.cols (h:=q.h) (sideOwner q.p.F) (rows q.p) (cols q.p) (places q.p)
def leftID(v:Site):=(variableOrder v.1).name.symm (v.1.graph.left (actualWire v))
def rightID(v:Site):=(clauseOrder v.1).name.symm (v.1.graph.right (actualWire v))

theorem endpoint (q:Layout)(z:q.graph.E):
    let e:=q.allNames.name.symm z
    ((clauseOrder q).name.symm (q.graph.right z)).val=e.val/2 ∧
    ((variableOrder q).name.symm (q.graph.left z)).val=
      if h:e.val<M0 q.p then (LiteralFiles.left q.p ⟨e.val,h⟩).val else s0 q.p+(e.val-M0 q.p):=by
  rcases z with (⟨p,b⟩|⟨v,b⟩)|⟨v,b⟩
  · let u:=(places q.p).name.symm p
    have e:((q.allNames.name.symm (.inl (.inl (p,b)))).val)=b.toNat+2*u.val:=by
      rw [Order.inLeft]
      exact baseOriginal q.p p b
    have d:(b.toNat+2*u.val)/2=u.val:=by cases b <;>simp [Nat.add_mul_div_left]
    have fit:b.toNat+2*u.val<M0 q.p:=by have p:=u.isLt;change u.val<length_ q.p at p;cases b <;>simp [M0] <;>omega
    have inv:=oldDecode q.p p b fit
    dsimp only;rw [e,d,dif_pos fit];constructor
    · rfl
    · unfold LiteralFiles.left
      rw [inv]
      change (q.variables.name.symm (sideOwner q.p.F (p,b))).val=_
      exact congrArg Fin.val (twoRows (sideOwner q.p.F (p,b)))
  · let m:=(fill q.p).added.name.symm v
    have e:((q.allNames.name.symm (.inl (.inr (v,b)))).val)=M0 q.p+(b.toNat+2*m.val):=by
      rw [Order.inLeft]
      exact baseAdded q.p v b
    have div_:(M0 q.p+(b.toNat+2*m.val))/2=length_ q.p+m.val:=by
      unfold M0;cases b <;>simp only [Bool.toNat_false,Bool.toNat_true] <;>omega
    dsimp only;rw [e,dif_neg (by omega),div_];constructor
    · rfl
    · change s0 q.p+(((fill q.p).added.prod Order.bool).name.symm (v,b)).val = _
      rw [Order.prodBit];omega
  · let m:=q.markedNames.name.symm v
    have e:((q.allNames.name.symm (.inr (v,b))).val)=baselineWidth q.p+(b.toNat+2*m.val):=by
      exact (Order.inRight q.baselineNames_ (q.markedNames.prod Order.bool) (v,b)).trans (congrArg (baselineWidth q.p+·) (Order.prodBit q.markedNames v b))
    have width_:baselineWidth q.p=M0 q.p+q.fresh*2:=rfl
    have div_:(baselineWidth q.p+(b.toNat+2*m.val))/2=length_ q.p+q.fresh+m.val:=by
      rw [width_];unfold M0;cases b <;>simp only [Bool.toNat_false,Bool.toNat_true] <;>omega
    have outside:¬baselineWidth q.p+(b.toNat+2*m.val)<M0 q.p:=by omega
    dsimp only;rw [e,dif_neg outside,div_];constructor
    · rfl
    · change q.baseV+((q.markedNames.prod Order.bool).name.symm (v,b)).val=_
      rw [Order.prodBit,width_];unfold baseV;omega

theorem right_file:Num site (fun v=>(rightID v).val):=by
  apply (Capped.totalize (quot number.computes (const site 2) (fun _=>by decide))).congr
  exact fun v=>congrArg tally ((endpoint v.1 (actualWire v)).1).symm
theorem left_file:Num site (fun v=>(leftID v).val):=by
  let f:=fun v:Site=>v.1.p
  let limit:Num site (fun v=>M0 (f v)):=(copy site).first.then_ (wires_.reindex f)
  let test:=fun v:Site=>decide ((id_ v).val<M0 v.1.p)
  apply chooseOn site _ test (Capped.totalize (lt_ number.computes limit.computes))
  · let S:={v:Site//test v=true}
    let old(v:S):End:=⟨v.val.1.p,⟨(id_ v.val).val,of_decide_eq_true v.property⟩⟩
    have raw_:Prints (site∘(Subtype.val:S→Site)) (half∘old):=
      ((copy site).first.both number).reindex Subtype.val
    apply (raw_.then_ (leftName.reindex old)).congr;intro v;apply congrArg tally
    exact ((endpoint v.val.1 (actualWire v.val)).2.trans (dif_pos (of_decide_eq_true v.property))).symm
  · let S:={v:Site//test v=false}
    let count:=((copy site).first.then_ (old_size.reindex f))
    apply ((Capped.totalize (plus count.computes (minus number.computes limit.computes))).reindex (Subtype.val:S→Site)).congr
    intro v;apply congrArg tally
    exact ((endpoint v.val.1 (actualWire v.val)).2.trans (dif_neg (of_decide_eq_false v.property))).symm
end Paper7.OrdinaryMenuPublic.LiteralFiles.Layout
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.endpoint
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.left_file
