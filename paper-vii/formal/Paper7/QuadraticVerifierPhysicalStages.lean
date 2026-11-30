import Paper7.QuadraticVerifierPhysicalLayout

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Layout
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter

structure Seen (m : ℤ→Bool) (n s p : ℕ) (h : Shot):Prop where
  bank : Bank m (input n s (p+1)) (result n s p h.n) h.e
  marker : ∀i<s+2,m (flags n s p+i:ℕ)=h.tag i

theorem Seen.retain {m old : ℤ→Bool} {n s p : ℕ} {h : Shot} (saved:agree (input n s (p+1)) m old)
    (prior:Seen old n s p h):Seen m n s p h:=by
  refine ⟨lift_bank prior.bank (fun _ hi=>(saved _ hi).symm) le_rfl,?_⟩
  intro i hi;have bound:flags n s p+i < input n s (p+1):=by rw [←output];omega
  exact (saved _ bound).trans (prior.marker i hi)

theorem slice (m : ℤ→Bool) (n s p : ℕ) (h : Shot) (dim:h.n≤n) (size:h.source.length=s) (limit : ℕ)
    (bank:Bank m limit (result n s p h.n) h.e) (tag:∀i<s+2,m (flags n s p+i:ℕ)=h.tag i):Seen m n s p h:=by
  refine ⟨?_,tag⟩;intro i j hj
  have len:h.e.length=s:=(row_count _ _ le_rfl).trans size
  exact ⟨result_lt _ _ _ _ _ _ dim (i.isLt.trans_eq len) hj,(bank i j hj).2⟩

structure Moved (m old : ℤ→Bool) (full s p : ℕ) (qs : List (Poly (n+1))):Prop where
  child : Bank m (gaussian full s (p+1)) (input full s (p+1)) (childRows (sortedRows s qs) qs)
  obs : Seen m full s p ⟨n+1,qs⟩
  saved : agree (input full s p) m old

theorem step_value (N S x : Term k) (v : Fin k→ℕ) (old : ℤ→Bool) (qs : List (Poly (n+1))) (p full s : ℕ)
    (full_:N.eval v=full) (rows_:S.eval v=s) (at_:x.eval v=p) (size:qs.length=s) (dim:p+(n+1)=full)
    (initial:Bank old (gaussian full s p) (input full s p) qs):
    Moved (rows 0 old ((step N S x).rows v)) old full s p qs:=by
  let M:=N.minus (x.plus (.constant 1));let D:=M.plus (.constant 1)
  have mv:M.eval v=n:=by change N.eval v-(x.eval v+1)=n;rw [full_,at_];omega
  have dv:D.eval v=n+1:=by change M.eval v+1=n+1;rw [mv]
  have src:(inputT N S x).eval v=input full s p:=by rw [input_eq,full_,rows_,at_]
  have G:(gaussT N S x).eval v=gaussian full s p:=by rw [gauss_eq,full_,rows_,at_]
  have T:(flagsT N S x).eval v=flags full s p:=by rw [flags_eq,full_,rows_,at_]
  have end_:(nextT N S x).eval v=input full s (p+1):=by rw [next_eq,full_,rows_,at_]
  have before_:n+1≤full:=by omega
  have result_:(lastBank D S (gaussT N S x)).eval v=result full s p (n+1):=by rw [lastBank_eq,G,rows_,dv];rfl
  have E: (scratch D S (gaussT N S x)).eval v≤(flagsT N S x).eval v:=by rw [scratch_eq,G,rows_,dv,T];exact enough _ _ _ _ before_
  have M_: (markEnd S (flagsT N S x)).eval v=(nextT N S x).eval v:=by
    change (flagsT N S x).eval v+S.eval v+2=(nextT N S x).eval v
    rw [T,rows_,end_,output]
  have close:=phase_value M S (inputT N S x) (gaussT N S x) (flagsT N S x) (nextT N S x) v old qs mv (rows_.trans size.symm)
    (by rw [src,G,size];exact before _ _ _ _ before_) E M_.le (by rw [src,G];exact initial)
  have mixed:=close.mixed;change Bank _ _ ((lastBank D S (gaussT N S x)).eval v) _ at mixed
  rw [result_] at mixed
  have data:=close.children;rw [end_,size] at data
  have limit:(endRect S (widthT M) (nextT N S x)).eval v≤gaussian full s (p+1):=by
    simp only [endRect,Term.plus,Term.eval,Bin.eval,Term.times_value,width_value,end_,rows_,mv]
    exact before _ _ _ _ (by omega)
  refine ⟨grow data limit,slice _ _ _ _ ⟨n+1,qs⟩ before_ size _ mixed ?_,?_⟩
  · intro i hi;have h:=close.tags i (by rwa [size]);rw [T] at h;exact h
  · intro i hi;apply close.saved i;rw [G];exact hi.trans_le (Nat.le_add_right ..)

theorem final_value (N S : Term k) (v : Fin k→ℕ) (old : ℤ→Bool) (qs : List (Poly 0)) (full s : ℕ)
    (big:N.eval v=full) (rows_:S.eval v=s) (len:qs.length=s)
    (initial:Bank old (gaussian full s full) (input full s full) qs):
    let out:=rows 0 old ((endStage N S).rows v)
    Seen out full s full ⟨0,qs⟩ ∧ agree (input full s full) out old:=by
  have src:(inputT N S N).eval v=input full s full:=by rw [input_eq,big,rows_]
  have G:(gaussT N S N).eval v=gaussian full s full:=by rw [gauss_eq,big,rows_]
  have T:(flagsT N S N).eval v=flags full s full:=by rw [flags_eq,big,rows_]
  let D:Term k:=.constant 0
  have e:(lastBank D S (gaussT N S N)).eval v=result full s full 0:=by rw [lastBank_eq,G,rows_];rfl
  have cl:=close_value D S (inputT N S N) (gaussT N S N) (flagsT N S N) v old qs rfl (rows_.trans len.symm)
    (by rw [src,G,len];exact before _ _ _ _ (Nat.zero_le _))
    (by rw [scratch_eq,G,rows_,T];exact enough _ _ _ _ (Nat.zero_le _))
    (by rw [src,G];exact initial)
  have result_:=cl.mixed;rw [e] at result_
  refine ⟨slice _ _ _ _ ⟨0,qs⟩ (Nat.zero_le _) len _ result_ ?_,?_⟩
  · intro i hi;have h:=cl.tags i (by rwa [len]);rw [T] at h;exact h
  · intro i hi;apply cl.saved i;rw [G];exact hi.trans_le (Nat.le_add_right ..)

end Paper7.QuadraticVerifier.RankReduction.Physical.Layout
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Layout.step_value
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Layout.final_value

