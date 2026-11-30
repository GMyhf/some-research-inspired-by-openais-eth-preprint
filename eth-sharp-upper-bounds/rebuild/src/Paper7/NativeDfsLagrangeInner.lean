import Paper7.NativeDfsLagrangeCells

noncomputable section
namespace Paper7.NativeDfsLagrange
open NativeDfsRing WordSimulation.MultiTape CounterCode.Stmt.Emitter Polynomial Finset
open scoped Polynomial BigOperators
variable {R:Type} [CommRing R]

theorem inner_value (e w ell N d i k c:ℕ) (nt dt it kt ct:Term h) (v:Fin h→ℕ) (x y:ℕ→R)
    (nn:nt.eval v=N) (dd:dt.eval v=d) (ii:it.eval v=i) (kk:kt.eval v=k+1) (cc:ct.eval v=c)
    (hi:i<N) (hk:k<N) (hc:c<d+1):
    Means e w ell v (model e w ell N d x y) (addr N d i (k+1) c) (innerCell nt dt it kt ct) (entry e w ell N x y i (k+1) c):=by
  let m:=model e w ell N d x y;let lim:=addr N d i (k+1) c
  let ok:=Means e w ell v m lim
  let old:=fun j=>Expr.load (atT nt dt it (prev kt) j)
  have pred:(prev kt).eval v=k:=by change kt.eval v-1=_;rw [kk];omega
  have pre {j:Term h} {s:ℕ} (jj:j.eval v=s) (hs:s<d+1):ok (old j) (if s=0 then denom x i k else (numer x i k).coeff (s-1)):=by
    have loc:(atT nt dt it (prev kt) j).eval v=addr N d i k s:=by rw [location,nn,dd,ii,pred,jj]
    have get_:=page_read (e:=e) (w:=w) (ell:=ell) v x y loc (by omega) hs (earlier (c:=c) hs (Nat.lt_succ_self k))
    rw [entry,if_neg (by omega:k≠N+1)] at get_
    exact get_
  have xs {j:Term h} {s:ℕ} (jj:j.eval v=s) (bound:s<N):ok (.load (srcX j)) (x s):=by
    have loc:(srcX j).eval v=2+s:=congrArg (2+·) jj
    have a:=base_le N d i (k+1) c
    have b:2+s<base N:=by unfold base;omega
    apply Means.read (loc ▸ b.trans_le a);rw [loc];exact x_model _ _ _ _ _ x y s bound
  have z:ok zcell 0:=zero_read ..
  have main:(k+1)≠N+1:=by omega
  rw [entry,if_neg main];unfold innerCell
  by_cases hit:k=i
  · apply Means.yes (pred.trans (hit.trans ii.symm))
    have o:=pre cc hc
    by_cases b:c=0
    · simpa only [if_pos b,step_den,if_pos hit] using o
    · simpa only [if_neg b,step_coeff,if_pos hit] using o
  · apply Means.no (by rw [pred,ii];exact hit)
    have xq:=xs pred hk
    by_cases b:c=0
    · rw [if_pos b,step_den,if_neg hit]
      apply Means.yes (a:=ct) (b:=.constant 0) (cc.trans b)
      have oldden:=pre (j:=Term.constant 0) (s:=0) rfl (by omega)
      exact (show ok (old (.constant 0)) (denom x i k) from oldden).multiplied ((xs ii hi).subbed xq)
    · rw [if_neg b,step_coeff,if_neg hit]
      apply Means.no (by change ct.eval v≠0;rw [cc];exact b)
      have val_:=pre cc hc
      rw [if_neg b] at val_
      apply Means.subbed _ (val_.multiplied xq)
      by_cases o:c=1
      · rw [if_pos (by omega:c-1=0)]
        exact Means.yes (cc.trans o) z
      · rw [if_neg (by omega:c-1≠0)]
        apply Means.no (by change ct.eval v≠1;rw [cc];exact o)
        have qq:(prev ct).eval v=c-1:=congrArg (·-1) cc
        have get_:=pre qq (by omega)
        simpa only [if_neg (by omega:c-1≠0)] using get_
end Paper7.NativeDfsLagrange
#print axioms Paper7.NativeDfsLagrange.inner_value
