import Paper7.WordMemoryCachedAIGGate

/-! The exact standard-library cached full-adder carry is six logical
AND insertions or cache queries. All complemented references, hits and
sharing have the same numerical indices as their source counterparts. -/
namespace Paper7.WordSimulation.Bitonic.PublicAIG
open Std Std.Sat Std.Tactic.BVDecide.BVExpr.bitblast
variable {α : Type} [DecidableEq α] [Hashable α]

def negate (p : Pin):Pin:=(p.1,!p.2)
theorem flip (G : AIG α) (r : G.Ref):pin (r.flip true)=negate (pin r):=by cases r with | mk g v h=>cases v <;>rfl
theorem negative (G : AIG α) (r : G.Ref):pin r.not=negate (pin r):=flip ..
theorem cast_ {G H : AIG α} (r : G.Ref) (h:G.decls.size≤H.decls.size):pin (r.cast h)=pin r:=rfl
theorem and_state (G : AIG α) (a : AIG.BinaryInput G):graph (G.mkGateCached a).aig=((graph G).andGate (pin a.lhs) (pin a.rhs)).1:=
  congrArg Prod.fst (and_gate G a)
theorem and_result (G : AIG α) (a : AIG.BinaryInput G):pin (G.mkGateCached a).ref=((graph G).andGate (pin a.lhs) (pin a.rhs)).2:=
  congrArg Prod.snd (and_gate G a)

def Graph.xor (G : Graph α) (l r : Pin):Graph α×Pin:=
  let u:=G.andGate l r
  let v:=u.1.andGate (negate l) (negate r)
  v.1.andGate (negate u.2) (negate v.2)
def Graph.or (G : Graph α) (l r : Pin):Graph α×Pin:=
  let t:=G.andGate (negate l) (negate r)
  (t.1,negate t.2)
def Graph.carry (G : Graph α) (l r cin : Pin):Graph α×Pin:=
  let x:=G.xor l r
  let a:=x.1.andGate x.2 cin
  let b:=a.1.andGate l r
  b.1.or a.2 b.2

theorem xor_gate (G : AIG α) (a : AIG.BinaryInput G):output (G.mkXorCached a)=(graph G).xor (pin a.lhs) (pin a.rhs):=by
  simp only [AIG.mkXorCached,and_gate,and_state,and_result,negative,cast_,AIG.BinaryInput.invert,AIG.BinaryInput.cast,flip,Graph.xor]
theorem or_gate (G : AIG α) (a : AIG.BinaryInput G):output (G.mkOrCached a)=(graph G).or (pin a.lhs) (pin a.rhs):=by
  simp only [AIG.mkOrCached,output,negative,and_state,and_result,AIG.BinaryInput.invert,flip,Graph.or]
theorem xor_state (G : AIG α) (a : AIG.BinaryInput G):graph (G.mkXorCached a).aig=((graph G).xor (pin a.lhs) (pin a.rhs)).1:=
  congrArg Prod.fst (xor_gate G a)
theorem xor_result (G : AIG α) (a : AIG.BinaryInput G):pin (G.mkXorCached a).ref=((graph G).xor (pin a.lhs) (pin a.rhs)).2:=
  congrArg Prod.snd (xor_gate G a)
theorem full_carry (G : AIG α) (l r cin : G.Ref):
    output (mkFullAdderCarry G ⟨l,r,cin⟩)=(graph G).carry (pin l) (pin r) (pin cin):=by
  simp only [mkFullAdderCarry,or_gate,AIG.mkAndCached,and_state,and_result,xor_state,xor_result,cast_,Graph.carry]

end Paper7.WordSimulation.Bitonic.PublicAIG
#print axioms Paper7.WordSimulation.Bitonic.PublicAIG.full_carry
