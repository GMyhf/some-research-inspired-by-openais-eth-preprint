import Paper7.QuadraticVerifierPhysicalStages

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Layout
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource

def marked (m : ℤ→Bool) (n s : ℕ):ℕ→List Shot→Prop
  | _,[]=>True
  | p,h::hs=>Seen m n s p h ∧ marked m n s (p+1) hs
def iteration (N S : Term k):Family (k+1):=step N.up S.up (last k)
def jobs (N S : Term k) (v : Fin k→ℕ) (p left : ℕ):List Row:=(List.range' p left).flatMap (fun j=>(iteration N S).rows (CounterCode.Stmt.Emitter.extend v j))
def complete (N S : Term k):Family k:=.seq (.each N (iteration N S)) (endStage N S)
def suffix (N S : Term k) (v : Fin k→ℕ) (p left : ℕ):=jobs N S v p left++(endStage N S).rows v

theorem jobs_zero (N S : Term k) (v : Fin k→ℕ) (p : ℕ):suffix N S v p 0=(endStage N S).rows v:=rfl
theorem jobs_next (N S : Term k) (v : Fin k→ℕ) (p n : ℕ):suffix N S v p (n+1)=
    (iteration N S).rows (CounterCode.Stmt.Emitter.extend v p)++suffix N S v (p+1) n:=by
  simp only [suffix,jobs,List.range'_succ,List.flatMap_cons,List.append_assoc]

theorem executed (N S : Term k) (v : Fin k→ℕ) (full s : ℕ) (big:N.eval v=full) (rows_:S.eval v=s)
    (n p : ℕ) (qs : List (Poly n)) (old : ℤ→Bool) (size:qs.length=s) (total:p+n=full)
    (initial:Bank old (gaussian full s p) (input full s p) qs):
    let out:=rows 0 old (suffix N S v p n)
    marked out full s p (history n qs) ∧ agree (input full s p) out old:=by
  induction n generalizing p old with
  | zero=>
    have eq:p=full:=by omega
    rw [eq] at initial ⊢
    have final:=final_value N S v old qs full s big rows_ size initial
    exact ⟨⟨final.1,trivial⟩,final.2⟩
  | succ n ih=>
    let V:=CounterCode.Stmt.Emitter.extend v p
    let body:=(iteration N S).rows V;let m:=rows 0 old body
    have first:=step_value N.up S.up (last k) V old qs p full s ((Term.lifted ..).trans big) ((Term.lifted ..).trans rows_)
      (last_value ..) size total initial
    let E:=sortedRows qs.length qs;let cs:=childRows E qs
    have clen:cs.length=s:=by simp only [cs,childRows,List.length_map,size]
    have data:Bank m (gaussian full s (p+1)) (input full s (p+1)) cs:=by
      dsimp only [cs,E];rw [size];exact first.child
    have later:=ih (p+1) cs m clen (by omega) data
    have observed:Seen (rows 0 m (suffix N S v (p+1) n)) full s p ⟨n+1,qs⟩:=first.obs.retain later.2
    have final:agree (input full s p) (rows 0 m (suffix N S v (p+1) n)) old:=fun i hi=>
      (later.2 i (hi.trans_le (start_le ..))).trans (first.saved i hi)
    rw [jobs_next,Flat.rows_append]
    exact ⟨⟨observed,later.1⟩,final⟩

theorem computed (N S : Term k) (v : Fin k→ℕ) (qs : List (Poly n)) (old : ℤ→Bool) (dim:N.eval v=n) (size:S.eval v=qs.length)
    (initial:Bank old (qs.length*polyCells n) 0 qs):
    marked (rows 0 old ((complete N S).rows v)) n qs.length 0 (history n qs):=by
  have G:gaussian n qs.length 0=qs.length*polyCells n:=by simp [gaussian,input]
  have source:input n qs.length 0=0:=by simp [input]
  have start:=executed N S v n qs.length dim size n 0 qs old rfl (Nat.zero_add _) (by rwa [G,source])
  simpa only [complete,Family.rows,suffix,jobs,dim,List.range_eq_range'] using start.1

end Paper7.QuadraticVerifier.RankReduction.Physical.Layout
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Layout.computed

