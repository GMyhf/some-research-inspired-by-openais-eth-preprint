import Paper7.FourCloneMomentCubeForms

/-! The Boolean assignments that satisfy all selected old equality
columns are in actual bijection with one bit per protected clone and
all remaining independent old column wires. -/
noncomputable section
namespace Paper7.FourCloneMoment.FreeBits
open scoped Classical BigOperators
variable {E I:Type} [DecidableEq I] (owner:E→Option I) (pick:I→E) (at_:∀i,owner (pick i)=some i)
abbrev Outside:={e:E//owner e=none}
def fixed (left:Outside owner→Bool) (e:E):Bool:=if h:owner e=none then left ⟨e,h⟩ else false
def extract (left:Outside owner→Bool) (right:I→Bool) (e:E):Bool:=(owner e).elim (fixed owner left e) right
theorem linked (left:Outside owner→Bool) (right:I→Bool) (e:E):
    extract owner left right e=Cube.spin (owner e) (fixed owner left e) right:=rfl
def Agrees (x:E→Bool):Prop:=∀e i,owner e=some i→x e=x (pick i)
def chart:((Outside owner→Bool)×(I→Bool))≃{x:E→Bool//Agrees owner pick x} where
  toFun z:=⟨extract owner z.1 z.2,fun e i eq_=>by simp [extract,eq_,at_ i]⟩
  invFun x:=(fun u=>x.val u.val,fun i=>x.val (pick i))
  left_inv z:=by
    apply Prod.ext <;>funext u
    · simp [extract,fixed,u.property]
    · simp [extract,at_]
  right_inv x:=by
    apply Subtype.ext;funext e
    cases eq_:owner e with
    | none=>simp [extract,fixed,eq_]
    | some i=>simpa [extract,fixed,eq_] using (x.property e i eq_).symm
variable [Fintype E] [Fintype I] {R:Type} [AddCommMonoid R]
include at_ in
theorem sum (f:(E→Bool)→R) (zero:∀x,¬Agrees owner pick x→f x=0):
    (∑x,f x)=∑z:Outside owner→Bool,∑b:I→Bool,f (extract owner z b):=by
  classical
  rw [←Fintype.sum_subtype_add_sum_subtype (Agrees owner pick) f]
  have none:(∑v:{x:E→Bool//¬Agrees owner pick x},f v.val)=0:=Finset.sum_eq_zero (fun x _=>zero x.val x.property)
  rw [none,add_zero,←(chart owner pick at_).sum_comp,Fintype.sum_prod_type];rfl
end Paper7.FourCloneMoment.FreeBits
#print axioms Paper7.FourCloneMoment.FreeBits.sum
