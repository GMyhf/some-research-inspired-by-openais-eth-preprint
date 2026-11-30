import Paper7.NativeHermiteExpression

namespace Paper7.NativeHermiteMachine
open WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

theorem Recipe.computed (P:Recipe k) (d:Term k) (v:Fin k→ℕ) (s₀ s:ℕ→ℤ) (B:ℕ)
    (z:s₀ 0=0) (o:s₀ 1=1) (two:2≤B) (room:B≤d.eval v)
    (sources:P.Legal v B) (raw:Preserves s₀ s B):
    let out:=integerRun ((P.program d).rows v) s
    Preserves s out (d.eval v) ∧ out (d.eval v)=P.value v s₀:=by
  induction P generalizing s with
  | read i=>
    have one:=gate (i.eval v) 0 (d.eval v) 0 s
    refine ⟨one.1,one.2.trans ?_⟩
    change s (i.eval v)+s 0=s₀ (i.eval v)
    rw [raw (i.eval v) sources,raw 0 (by omega),z,add_zero]
  | binary op a b ia ib=>
    let u:=integerRun ((a.program (addi d 1)).rows v) s
    let t:=integerRun ((b.program (addi d 2)).rows v) u
    let D:=d.eval v
    have one:=ia (addi d 1) v s (by change B≤D+1;omega) sources.1 raw
    have ru:Preserves s₀ u B:=trans_keep raw one.1 (by change B≤D+1;omega)
    have two_:=ib (addi d 2) v u (by change B≤D+2;omega) sources.2 ru
    have left_:t (D+1)=a.value v s₀:=(two_.1 (D+1) (by change D+1<D+2;omega)).trans one.2
    have right_:t (D+2)=b.value v s₀:=two_.2
    have done_:=gate (D+1) (D+2) D op t
    simp only [program,Family.rows,appended]
    refine ⟨?_,done_.2.trans (congrArg₂ (operation op) left_ right_)⟩
    intro i hi;exact (done_.1 i hi).trans ((two_.1 i (by change i<D+2;omega)).trans (one.1 i (by change i<D+1;omega)))
  | equals x y a b ia ib=>
    dsimp only [program,Family.rows,value,Legal] at sources ⊢
    by_cases eq_:x.eval v=y.eval v
    · rw [if_pos eq_] at sources;rw [if_pos eq_,if_pos eq_];exact ia d v s room sources raw
    · rw [if_neg eq_] at sources;rw [if_neg eq_,if_neg eq_];exact ib d v s room sources raw
  | fold mode n item ih=>
    let D:=d.eval v;let ix:ℕ:=if mode then 1 else 0
    let first:=integerRun [⟨ix,0,D,0⟩] s
    let f:=fun i=>item.value (extend v i) s₀
    let pieces:=fun i=>((item.program (addi d.up 1)).rows (extend v i))++[⟨D,D+1,D,combining mode⟩]
    have one:=gate ix 0 D 0 s
    have start:first D=neutral mode:=by
      apply one.2.trans;change s ix+s 0=neutral mode
      rw [raw 0 (by omega),z,add_zero]
      cases mode
      · exact (raw 0 (by omega)).trans z
      · exact (raw 1 (by omega)).trans o
    have step_ (i:ℕ) (hi:i<n.eval v) (t:ℕ→ℤ) (keep:Preserves s₀ t B):
        let out:=integerRun (pieces i) t
        Preserves t out D ∧ out D=operation (combining mode) (t D) (f i):=by
      let now:=integerRun ((item.program (addi d.up 1)).rows (extend v i)) t
      have loc:(addi d.up 1).eval (extend v i)=D+1:=by change d.up.eval (extend v i)+1=_;rw [Term.lifted]
      have inside:=ih (addi d.up 1) (extend v i) t (by rw [loc];omega) (sources i hi) keep
      rw [loc] at inside
      have out:=gate D (D+1) D (combining mode) now
      change Preserves t (integerRun (_++_) t) D ∧ _
      rw [appended]
      exact ⟨fun j hj=>(out.1 j hj).trans (inside.1 j (by omega)),
        out.2.trans (congrArg₂ (operation (combining mode)) (inside.1 D (by omega)) inside.2)⟩
    have last_:=gather (n:=n.eval v) mode f pieces s₀ first room (trans_keep raw one.1 room) start step_
    have lists:((program (.fold mode n item) d).rows v)=[⟨ix,0,D,0⟩]++(List.range (n.eval v)).flatMap pieces:=by
      simp only [program,getWord,Family.rows,pieces,addi,Term.plus,Term.eval,Bin.eval,Term.lifted,D,ix]
    rw [lists,appended]
    exact ⟨trans_keep one.1 last_.1 le_rfl,last_.2⟩

end Paper7.NativeHermiteMachine
#print axioms Paper7.NativeHermiteMachine.Recipe.computed
