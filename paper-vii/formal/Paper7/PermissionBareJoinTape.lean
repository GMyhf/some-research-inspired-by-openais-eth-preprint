import Paper7.NativeBinaryCopy
import Paper7.AlgebraPermissionExposedWriting

/-! Export the self-delimiting original signed input followed by an
exact computed window. The two copies run on actual RAM above the
source and window and preserve internal zero payload bits. -/
namespace Paper7.PermissionBareJoinTape
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat NativeBinary

def output (s n:Term k):Term k:=s.plus n
def program (l s n:Term k):Family k:=let p:=output s n
  .seq (copyTemplate l (.constant 0) p) (copyTemplate n s (p.plus l))

theorem copied (l s n:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (enough:l.eval v≤s.eval v):
    view (rows 0 m ((program l s n).rows v)) ((output s n).eval v) (l.eval v+n.eval v)=
      view m 0 (l.eval v)++view m (s.eval v) (n.eval v):=by
  let L:=l.eval v;let S:=s.eval v;let N:=n.eval v;let p:=S+N
  let mid:=rows 0 m (copyRows L 0 p);let out:=rows 0 mid (copyRows N S (p+L))
  have left_:view mid p L=view m 0 L:=copy_value _ _ _ _ (Or.inl (by dsimp [p,L,S,N];omega))
  have right_:view out (p+L) N=view mid S N:=copy_value _ _ _ _ (Or.inl (by dsimp [p];omega))
  have leftSaved:view out p L=view mid p L:=by
    apply view_congr;intro i hi;exact copy_other N S (p+L) (p+i) mid (Or.inl (by omega))
  have rightSaved:view mid S N=view m S N:=by
    apply view_congr;intro i hi;exact copy_other L 0 p (S+i) m (Or.inl (by dsimp [p];omega))
  simp only [program,Family.rows,rows_append,copy_template,Term.plus,Term.eval,Bin.eval,output]
  change view out p (L+N)=_
  rw [view_append,leftSaved,left_,right_,rightSaved]

end Paper7.PermissionBareJoinTape
#print axioms Paper7.PermissionBareJoinTape.copied
