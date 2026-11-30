import Paper7.NativeDfsLagrangeCells

noncomputable section
namespace Paper7.NativeDfsLagrange
open NativeDfsRing WordSimulation.MultiTape CounterCode.Stmt.Emitter Polynomial Finset
open scoped Polynomial BigOperators
variable {R:Type} [CommRing R]

theorem end_value (e w ell N d i c:ℕ) (nt dt it ct:Term h) (v:Fin h→ℕ) (x y:ℕ→R)
    (nn:nt.eval v=N) (dd:dt.eval v=d) (ii:it.eval v=i) (cc:ct.eval v=c) (hi:i<N) (hc:c<d+1):
    Means e w ell v (model e w ell N d x y) (addr N d i (N+1) c) (endCell nt dt it ct) (entry e w ell N x y i (N+1) c):=by
  let m:=model e w ell N d x y;let lim:=addr N d i (N+1) c;let ok:=Means e w ell v m lim
  let yn:=Expr.load (srcY nt it)
  have yl:(srcY nt it).eval v=2+N+i:=by change 2+nt.eval v+it.eval v=_;rw [nn,ii]
  have yy:ok yn (y i):=by
    have b:2+N+i<base N:=by unfold base;omega
    apply Means.read (yl ▸ b.trans_le (base_le ..));rw [yl];exact y_model _ _ _ _ _ x y i hi
  have col {j:Term h} {s:ℕ} (jj:j.eval v=s) (hs:s<d+1):
      ok (.load (atT nt dt it nt j)) (if s=0 then denom x i N else (numer x i N).coeff (s-1)):=by
    have loc:(atT nt dt it nt j).eval v=addr N d i N s:=by rw [location,nn,dd,ii,jj]
    have g:=page_read (e:=e) (w:=w) (ell:=ell) v x y loc (by omega) hs (earlier (c:=c) hs (Nat.lt_succ_self N))
    rw [entry,if_neg (by omega:N≠N+1)] at g;exact g
  have last_:(offset nt 1).eval v=N+1:=congrArg (·+1) nn
  have z:ok zcell 0:=zero_read ..
  unfold endCell;rw [entry,if_pos rfl]
  by_cases c0:c=0
  · rw [if_pos c0];apply Means.yes (a:=ct) (b:=.constant 0) (cc.trans c0)
    have den:=col (j:=Term.constant 0) (s:=0) rfl (by omega)
    exact yy.multiplied ((show ok (.load (atT nt dt it nt (.constant 0))) (denom x i N) from den).inverted z)
  · rw [if_neg c0,sum_range_succ]
    apply Means.no (by change ct.eval v≠0;rw [cc];exact c0)
    have weightAddr:(atT nt dt it (offset nt 1) (.constant 0)).eval v=addr N d i (N+1) 0:=by rw [location,nn,dd,ii,last_];rfl
    have before_:addr N d i (N+1) 0<addr N d i (N+1) c:=by unfold addr;omega
    have weight:=page_read (e:=e) (w:=w) (ell:=ell) v x y weightAddr (by omega) (by omega) before_
    rw [entry,if_pos rfl,if_pos rfl] at weight
    have coeff:=col cc hc;rw [if_neg c0] at coeff
    apply Means.added _ (weight.multiplied coeff)
    by_cases i0:i=0
    · rw [show (∑s∈range i, (y s * inverseWord e w ell (denom x s N)) * (numer x s N).coeff (c-1))=0 from by rw [i0,range_zero,sum_empty]]
      exact Means.yes (ii.trans i0) z
    · apply Means.no (by change it.eval v≠0;rw [ii];exact i0)
      have pr:(prev it).eval v=i-1:=congrArg (·-1) ii
      have oldAddr:(atT nt dt (prev it) (offset nt 1) ct).eval v=addr N d (i-1) (N+1) c:=by rw [location,nn,dd,pr,last_,cc]
      have old:=page_read (e:=e) (w:=w) (ell:=ell) v x y oldAddr (by omega) hc
        (prior_point (i:=i) (k:=N+1) (c:=c) (by omega) hc (by omega))
      rw [entry,if_pos rfl,if_neg c0,show i-1+1=i from by omega] at old
      exact old
end Paper7.NativeDfsLagrange
#print axioms Paper7.NativeDfsLagrange.end_value
