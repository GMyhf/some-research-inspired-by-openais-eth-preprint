import Paper7.QuadraticVerifierPhysicalChild
import Paper7.QuadraticVerifierPhysicalStatus

namespace Paper7.QuadraticVerifier.RankReduction.Physical
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Cuboid Interpreter

def rect (S W b : Term k):Grid k:=⟨b,.constant 1,S,W⟩
def endRect (S W b : Term k):=b.plus (S.times W)
def writeRect (S W b : Term k) (F : Formula (k+3)):Family k:=(table (rect S W b) F).compile (endRect S W b)

theorem array (S W b : Term k) (F : Formula (k+3)) (v : Fin k→ℕ) (m : ℤ→Bool) (f : ℕ→ℕ→Bool)
    (all_:∀mem : ℤ→Bool,agree (b.eval v) m mem→∀r<S.eval v,∀j<W.eval v,
      F.Yields (env v 0 r j) mem (b.eval v+r*W.eval v+j) (f r j)):
    let out:=rows 0 m ((writeRect S W b F).rows v)
    (∀r<S.eval v,∀j<W.eval v,out (b.eval v+r*W.eval v+j:ℕ)=f r j) ∧ agree (b.eval v) out m:=by
  let g:=rect S W b
  have fits:stop g v≤(endRect S W b).eval v:=by
    change b.eval v+1*(S.eval v*W.eval v)≤_;rw [Nat.one_mul];exact Nat.le_of_eq (by simp [endRect,Term.plus,Term.eval,Bin.eval,Term.times_value])
  have res:=independent g F v (endRect S W b) m (fun _=>f) fits (by
    intro mem prior t ht r hr j hj
    have zero:t=0:=by change t<1 at ht;omega
    subst t
    simpa only [g,rect,index,Nat.zero_mul,Nat.add_zero] using all_ mem prior r hr j hj)
  exact ⟨fun r hr j hj=>by simpa only [g,rect,index,Nat.zero_mul,Nat.add_zero] using res.1 0 (by change 0<1;decide) r hr j hj,res.2⟩

def childPattern (M S src e : Term k):Formula (k+3):=
  let N:=M.plus (.constant 1)
  child M.up.up.up S.up.up.up e.up.up.up (rowAt N.up.up.up src.up.up.up (level k)) (column k)

def generateChild (M S src e dest : Term k):Family k:=writeRect S (widthT M) dest (childPattern M S src e)

theorem actual_child (M S src e dest : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (qs E : List (Poly (n+1)))
    (dim:M.eval v=n) (size:S.eval v=qs.length) (same:qs.length=E.length)
    (source:Bank m (dest.eval v) (src.eval v) qs) (result:Bank m (dest.eval v) (e.eval v) E):
    let out:=rows 0 m ((generateChild M S src e dest).rows v)
    (∀r<qs.length,∀j<polyCells n,out (dest.eval v+r*polyCells n+j:ℕ)=childByte E (entry qs r) j) ∧ agree (dest.eval v) out m:=by
  let N:=M.plus (.constant 1)
  have dv:N.eval v=n+1:=by change M.eval v+1=n+1;rw [dim]
  have W:(widthT M).eval v=polyCells n:=(width_value M v).trans (congrArg polyCells dim)
  have path:=array S (widthT M) dest (childPattern M S src e) v m (fun r j=>childByte E (entry qs r) j) (by
    intro mem prior r hr j hj
    let V:=env v 0 r j
    let bound:=dest.eval v+r*(widthT M).eval v+j
    have later:dest.eval v≤bound:=by dsimp [bound];omega
    have ri:r<qs.length:=hr.trans_eq size
    have rb:Stored mem bound (src.eval v+r*polyCells (n+1)) (entry qs r):=by
      have old:=lift_stored (source ⟨r,ri⟩) prior later
      simpa only [entry,List.getElem?_eq_getElem ri,Option.getD_some] using old
    have loc: (rowAt N.up.up.up src.up.up.up (level k)).eval V=src.eval v+r*polyCells (n+1):=by
      rw [row_value,show src.up.up.up.eval V=src.eval v from raised ..,show N.up.up.up.eval V=N.eval v from raised ..,
        show (level k).eval V=r from (selections ..).2.1,dv]
    have read_:=child_value M.up.up.up S.up.up.up e.up.up.up (rowAt N.up.up.up src.up.up.up (level k)) (column k) V mem bound E (entry qs r)
      (by rw [show e.up.up.up.eval V=e.eval v from raised ..];exact lift_bank result prior later)
      (loc ▸ rb) ((raised ..).trans dim) ((raised ..).trans (size.trans same))
      (by rw [show (column k).eval V=j from (selections ..).2.2];exact hj.trans_eq W)
    simpa only [childPattern,V,(selections v 0 r j).2.2] using read_)
  rw [W,size] at path;exact path

end Paper7.QuadraticVerifier.RankReduction.Physical
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.actual_child

