import Paper7.PermissionRecordChunkRows
import Paper7.PermissionFixedGateNumbers

/-! Read both real operand fields and the binary arity tag of one
six-header-bit circuit record. The produced truth rows use unique
chronological phases and exactly one namespace of variables. -/
namespace Paper7.PermissionFixedRecordGate
open PermissionRecordChunks PermissionRecordChunkRows PermissionFixedPhaseBytes
open CircuitLanguages.Preparation CountCompiler.GateCNF ExplicitGate
open PermissionFixedGateNumbers NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
def termPath (w i x:Term d):Term d:=chooseTerm x w x ((w.plus (i.plus (.constant 1))).plus (x.minus w))
theorem term_path (w i x:Term d) (v:Fin d→ℕ):
    (termPath w i x).eval v=path (w.eval v) (i.eval v) (x.eval v):=by
  rw [termPath,term_choice];unfold path;split <;> simp [Term.plus,Term.minus,Term.eval,Bin.eval,Nat.add_assoc]
def num (H p j:Term d):=(p.times (H.plus (.constant 1))).plus (j.plus (.constant 1))
theorem numerical (H p j:Term d) (v:Fin d→ℕ):(num H p j).eval v=p.eval v*(H.eval v+1)+j.eval v+1:=by
  simp [num,Term.times_value,Term.plus,Term.eval,Bin.eval,Nat.add_assoc]
def testIndex (t:Term d) (x y:Bool):=chooseTerm t (.constant 1) (.constant 0) (chooseTerm t (.constant 2)
    (.constant x.toNat) (.constant (2*x.toNat+y.toNat)))
def tag (o:Record):=if o.t then 2 else if o.u then 1 else 0
def value_ (o:Record) (j:Fin 4):=[o.a,o.b,o.c,o.d][j.val]'j.isLt
def truthIndex (o:Record) (x y:Bool):Fin 4:=
  ⟨if o.t then 2*x.toNat+y.toNat else if o.u then x.toNat else 0,by cases o.t <;> cases o.u <;> cases x <;> cases y <;> decide⟩
theorem true_index (o:Record) (x y:Bool):value_ o (truthIndex o x y)=truth o x y:=by
  obtain ⟨t,u,a,b,c,d,X,Y⟩:=o;cases t <;>cases u <;>cases x <;>cases y <;>rfl
theorem tested (t:Term d) (v:Fin d→ℕ) (o:Record) (x y:Bool) (ht:t.eval v=tag o):
    (testIndex t x y).eval v=(truthIndex o x y).val:=by
  rw [testIndex,term_choice,term_choice,ht];obtain ⟨g,u,a,b,c,d,X,Y⟩:=o;cases g <;> cases u <;>cases x <;>cases y <;>rfl
def truthAddr (base t:Term d) (x y:Bool):=(base.plus (.constant 2)).plus (testIndex t x y)
def one (bw H w i X Y phase base t:Term d) (x y:Bool):Chunk d:=
  clause bw [(num H (termPath w i X) phase,sign (!x)),
    (num H (termPath w i Y) (phase.plus (.constant 1)),sign (!y)),
    (num H (w.plus i) (phase.plus (.constant 2)),.bit (truthAddr base t x y) id)]
def names_ (w i:ℕ) (o:Record) (x y:Bool):DefinitionalCNF.Clause ℕ:=
  [(path w i o.x,!x),(path w i o.y,!y),(w+i,truth o x y)]
theorem one_row (bw H w i X Y phase base t:Term d) (x y:Bool) (v:Fin d→ℕ) (m:ℤ→Bool) (N:ℕ) (o:Record)
    (fields:X.eval v=o.x ∧ Y.eval v=o.y ∧ t.eval v=tag o)
    (access:base.eval v+6≤N) (raw:∀j:Fin 4,m (base.eval v+2+j.val:ℕ)=value_ o j)
    (fits:∀u∈[path (w.eval v) (i.eval v) o.x,path (w.eval v) (i.eval v) o.y,w.eval v+i.eval v],
       u*(H.eval v+1)+phase.eval v+3<2^bw.eval v):
    Spells m N (one bw H w i X Y phase base t x y) v
      (row (bw.eval v) (label (H.eval v) (phase.eval v) (names_ (w.eval v) (i.eval v) o x y))):=by
  let a:=path (w.eval v) (i.eval v) o.x;let b:=path (w.eval v) (i.eval v) o.y;let z:=w.eval v+i.eval v
  have sa:=fits a (List.mem_cons_self ..);have sb:=fits b (by simp [b]);have sz:=fits z (by simp [z])
  have pos:(truthAddr base t x y).eval v=base.eval v+2+(truthIndex o x y).val:=by
    simp only [truthAddr,Term.plus,Term.eval,Bin.eval,tested t v o x y fields.2.2]
  have hit:(truthAddr base t x y).eval v<N:=by rw [pos];have h:=(truthIndex o x y).isLt;omega
  have bn:m ((truthAddr base t x y).eval v)=truth o x y:=by rw [pos,raw,true_index]
  have emitted:=Spells.bit (raw:=m) (N:=N) (truthAddr base t x y) id v hit
  rw [bn] at emitted
  unfold one
  change Spells _ _ (clause _ _) _ (row _ [(a*(H.eval v+1)+phase.eval v+0+1,!x),
    (b*(H.eval v+1)+phase.eval v+1+1,!y),(z*(H.eval v+1)+phase.eval v+2+1,truth o x y)])
  apply written
  refine .cons ⟨?_,by omega,fixed ..⟩ (.cons ⟨?_,by omega,fixed ..⟩ (.cons ⟨?_,by omega,emitted⟩ .nil))
  · rw [numerical,term_path,fields.1]
  · rw [numerical,term_path,fields.2.1];change b*_+(phase.eval v+1)+1=_;omega
  · rw [numerical];change z*_+(phase.eval v+2)+1=_;omega

#print axioms one_row
end Paper7.PermissionFixedRecordGate
