import Paper7.WordMemoryCachedAIGNot
import Paper7.WordMemoryCachedAIGAtoms

/-! Exact numeric construction of the original cached unsigned
comparison, down to its complete declaration array and output polarity. -/
namespace Paper7.WordSimulation.Bitonic.PublicAIG
open Std Std.Sat Std.Tactic.BVDecide Std.Tactic.BVDecide.BVExpr.bitblast
variable {α : Type} [DecidableEq α] [Hashable α]

def walk (l r : ℕ→Pin) (i : ℕ) : ℕ→(Graph α×Pin)→Graph α×Pin
  | 0,s=>s
  | n+1,s=>walk l r (i+1) n (s.1.carry (l i) (r i) s.2)

theorem carry_loop (G : AIG α) (L R : G.RefVec w) (ci : G.Ref) (i : ℕ)
    (l r : ℕ→Pin) (left_:∀j (hj:j<w),pin (L.get j hj)=l j) (right_:∀j (hj:j<w),pin (R.get j hj)=r j):
    output (mkOverflowBit.go G L R i ci)=walk l r i (w-i) (graph G,pin ci):=by
  rw [mkOverflowBit.go];split
  next live=>
    let e:=mkFullAdderCarry G ⟨L.get i live,R.get i live,ci⟩
    have le:G.decls.size≤e.aig.decls.size:=AIG.LawfulOperator.le_size (f:=mkFullAdderCarry) ..
    have leftNext (j : ℕ) (small:j<w):pin ((L.cast le).get j small)=l j:=by rw [AIG.RefVec.get_cast,cast_,left_]
    have rightNext (j : ℕ) (small:j<w):pin ((R.cast le).get j small)=r j:=by rw [AIG.RefVec.get_cast,cast_,right_]
    have eq:output e=(graph G).carry (l i) (r i) (pin ci):=by rw [show output e=_ from full_carry ..,left_,right_]
    rw [show w-i=w-(i+1)+1 by omega,walk]
    exact (carry_loop e.aig (L.cast le) (R.cast le) e.ref (i+1) l r leftNext rightNext).trans (congrArg (walk l r (i+1) (w-(i+1))) eq)
  next stop=>rw [show w-i=0 by omega];rfl
termination_by w-i

def negResult (a : Graph α×Pin):Graph α×Pin:=(a.1,negate a.2)
theorem inverted (e : AIG.Entrypoint α):output (e.aig.mkNotCached e.ref)=negResult (output e):=Prod.ext rfl (negative ..)

theorem ult (G : AIG α) (L R : G.RefVec w) (l r : ℕ→Pin)
    (left_:∀j (hj:j<w),pin (L.get j hj)=l j) (right_:∀j (hj:j<w),pin (R.get j hj)=r j):
    output (BVPred.mkUlt G ⟨L,R⟩)=negResult (walk l (negate ∘ r) 0 w (graph G,(0,true))):=by
  let e:=blastNot G R
  obtain ⟨same,neg⟩:=not_vector G R
  have le:G.decls.size≤e.aig.decls.size:=AIG.LawfulVecOperator.le_size (f:=blastNot) ..
  have p (j : ℕ) (h:j<w):pin ((L.cast le).get j h)=l j:=by rw [AIG.RefVec.get_cast,cast_,left_]
  have q (j : ℕ) (h:j<w):pin (e.vec.get j h)=(negate ∘ r) j:=(neg j h).trans (congrArg negate (right_ j h))
  let cin:=e.aig.mkConstCached true
  let result:=mkOverflowBit e.aig ⟨w,⟨L.cast le,e.vec⟩,cin⟩
  have inside:=carry_loop e.aig (L.cast le) e.vec cin 0 l (negate ∘ r) p q
  change output result=walk l (negate ∘ r) 0 (w-0) (graph e.aig,(0,true)) at inside
  change e.aig=G at same;rw [Nat.sub_zero,same] at inside
  exact (inverted result).trans (congrArg negResult inside)

end Paper7.WordSimulation.Bitonic.PublicAIG
#print axioms Paper7.WordSimulation.Bitonic.PublicAIG.ult
