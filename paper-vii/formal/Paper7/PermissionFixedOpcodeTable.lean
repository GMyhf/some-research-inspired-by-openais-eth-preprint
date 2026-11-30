import Paper7.AlgebraPermissionExposedVerdictGrid
import Paper7.CircuitLanguageResidueDeclared
import Paper7.AlgebraPermissionFixedInterpreter

/-! The fixed interpreter reads its compact original description.
A real row program compares every original MSB-first program field
with the bounded opcode candidates, preserving all original bits. -/
namespace Paper7.PermissionFixedOpcodeTable
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter BooleanTree NativeBinary
open CircuitLanguages.Preparation ResidueVerdict PermissionExposedBlockRun
def limit_ (S:Term d):=((Term.constant 2).plus S).plus (S.times S)
def after (S B:Term d):=((S.plus (.constant 1)).times B).plus S
def base (S B:Term d):=(after S B).plus (limit_ S)
def grid (S B:Term d):Cuboid.Grid d:=⟨base S B,S.plus (.constant 1),.constant 1,limit_ S⟩
def cell (S B:Term d):Family (d+3):=
  let bk:=(base S B).up.up.up;let j:=Cuboid.column d;let k:=Cuboid.tick d
  ResidueDeclared.code bk j (k.times B.up.up.up) B.up.up.up (grid S B).dest
def program (S B:Term d):=PermissionExposedVerdictGrid.program (grid S B) (cell S B)
def size (s:ℕ):=2+s+s*s
def start (s w:ℕ):=(s+1)*w+s+size s
def source (s w:ℕ) (m:ℤ→Bool) (j:ℕ):Bool:=
  decide (ResidueSlices.number m ((j/size s)*w) w=j%size s)
theorem values (S B:Term d) (v:Fin d→ℕ):
    (limit_ S).eval v=size (S.eval v) ∧ (base S B).eval v=start (S.eval v) (B.eval v):=by
  simp only [limit_,base,after,Term.times_value,Term.plus,Term.eval,Bin.eval,size,start,and_self]
theorem computed (S B:Term d) (v:Fin d→ℕ) (m:ℤ→Bool):
    let s:=S.eval v;let w:=B.eval v;let A:=start s w;let Q:=size s
    let r:=rows 0 m ((program S B).rows v)
    agree A r m ∧ ∀i≤s,∀c<Q,r (A+i*Q+c:ℕ)=decide (ResidueSlices.number m (i*w) w=c):=by
  let s:=S.eval v;let w:=B.eval v;let A:=start s w;let Q:=size s;let g:=grid S B
  obtain ⟨cq,bq⟩:=values S B v
  have gt:g.times.eval v=s+1:=rfl
  have gl:g.levels.eval v=1:=rfl
  have gw:g.width.eval v=Q:=cq
  have gb:g.base.eval v=A:=bq
  have val_:Provides A A ((s+1)*Q) (program S B) v m (source s w m):=by
    have cells:=PermissionExposedVerdictGrid.computed A g (cell S B) v m (source s w m) gb.ge (by
      intro i hi l hl j hj;have z:l=0:=by omega
      subst l
      let p:=Cuboid.env v i 0 j
      have up (x:Term d):x.up.up.up.eval p=x.eval v:=Cuboid.raised ..
      obtain ⟨iv,_,jv⟩:=Cuboid.selections v i 0 j
      have row:(Cuboid.tick d).eval p=i:=iv;have col:(Cuboid.column d).eval p=j:=jv
      have n_:(base S B).up.up.up.eval p=A:=(up ..).trans bq
      have field:((Cuboid.tick d).times B.up.up.up).eval p=i*w:=by rw [Term.times_value,row,up]
      have fits:i*w+w≤A:=by
        have cmp:=Nat.mul_le_mul_right w (show i+1≤s+1 by omega);rw [Nat.succ_mul] at cmp;dsimp [A,start];omega
      have key:=ResidueDeclared.result (base S B).up.up.up (Cuboid.column d) ((Cuboid.tick d).times B.up.up.up) B.up.up.up g.dest p m
        (by rw [field,up,n_];exact fits) (by rw [col,n_];dsimp [A,start,Q] at *;omega)
        (by rw [Cuboid.destination,gb,n_];unfold Cuboid.index;omega)
      have e:Cuboid.index 0 (g.levels.eval v) (g.width.eval v) i 0 j=i*Q+j:=by simp only [Cuboid.index,gl,gw,zero_add,zero_mul,one_mul,Nat.add_zero]
      have pos:0<Q:=by dsimp [Q,size];omega
      have div_:(i*Q+j)/Q=i:=by rw [Nat.mul_comm i Q,Nat.mul_add_div pos,Nat.div_eq_of_lt (hj.trans_eq gw),Nat.add_zero]
      have mod_:(i*Q+j)%Q=j:=by rw [Nat.mul_comm i Q,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (hj.trans_eq gw)]
      simpa only [cell,g,p,n_,col,field,up,e,source,div_,mod_,s,w,Q] using key)
    simpa only [gt,gl,gw,gb,Nat.one_mul] using cells
  obtain ⟨tab,old⟩:=val_ m (fun _ _=>rfl)
  refine ⟨old,?_⟩;intro i hi c hc
  change i≤s at hi;change c<Q at hc
  have range_:i*Q+c<(s+1)*Q:=by have p:=Nat.mul_le_mul_right Q (show i+1≤s+1 by omega);rw [Nat.succ_mul] at p;omega
  have pos:0<Q:=by dsimp [Q,size];omega
  have out:=tab _ range_
  have div_:(i*Q+c)/Q=i:=by rw [Nat.mul_comm i Q,Nat.mul_add_div pos,Nat.div_eq_of_lt hc,Nat.add_zero]
  have mod_:(i*Q+c)%Q=c:=by rw [Nat.mul_comm i Q,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hc]
  change _=decide (ResidueSlices.number m (((i*Q+c)/Q)*w) w=(i*Q+c)%Q) at out
  rw [div_,mod_] at out
  simpa only [Nat.add_assoc] using out

#print axioms computed
end Paper7.PermissionFixedOpcodeTable
