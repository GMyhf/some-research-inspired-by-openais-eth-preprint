import Paper7.NativeHermiteRecipeMacros

/-! Values and multiplicities are stored as signed coordinate words
and rectangular occupancy bits. Padding a row contributes the integer
one to its product. A selected node is omitted before any row factor. -/
namespace Paper7.NativeHermiteMachine
open WordSimulation.MultiTape CounterCode.Stmt.Emitter
open scoped BigOperators

def idx:Term (k+1):=.var (Fin.last k)
theorem idx_value (v:Fin k→ℕ) (j:ℕ):idx.eval (extend v j)=j:=by simp [idx,Term.eval,extend]
def zeroR:Recipe k:=.read (.constant 0)
def oneR:Recipe k:=.read (.constant 1)
def plusR (x y:Recipe k):Recipe k:=.binary 0 x y
def minusR (x y:Recipe k):Recipe k:=.binary 1 x y
def timesR (x y:Recipe k):Recipe k:=.binary 2 x y

theorem plus_value (x y:Recipe k) (v:Fin k→ℕ) (s:ℕ→ℤ):(plusR x y).value v s=x.value v s+y.value v s:=rfl
theorem minus_value (x y:Recipe k) (v:Fin k→ℕ) (s:ℕ→ℤ):(minusR x y).value v s=x.value v s-y.value v s:=rfl
theorem times_value (x y:Recipe k) (v:Fin k→ℕ) (s:ℕ→ℤ):(timesR x y).value v s=x.value v s*y.value v s:=rfl

def site (i:Term k):Term k:=(Term.constant 2).plus i
def flag (Q H q r:Term k):Term k:=((site Q).plus (q.times H)).plus r
def space (Q H:ℕ):ℕ:=2+Q+Q*H
def spaceT (Q H:Term k):Term k:=(site Q).plus (Q.times H)

structure Source (s:ℕ→ℤ) (Q H:ℕ) (x:ℕ→ℤ) (n:ℕ→ℕ):Prop where
  zero_:s 0=0
  one_:s 1=1
  node_:∀i<Q,s (2+i)=x i
  bit_:∀q<Q,∀r<H,s (2+Q+q*H+r)=if r<n q then 1 else 0
  fits:∀q<Q,n q≤H

def factor (q h i:Term k) (y:Recipe k):Recipe (k+1):=
  let v:=minusR y (.read (site i))
  let keep:=Recipe.read (flag q.up h.up i.up idx)
  plusR oneR (timesR keep (minusR v.lift oneR))
def nodal (q h i:Term k) (y:Recipe k):Recipe k:=
  .fold true q (.equals idx i.up oneR (.fold true h.up (factor q.up h.up idx y.lift)))
def product (Q i:ℕ) (x:ℕ→ℤ) (n:ℕ→ℕ) (y:ℤ):ℤ:=∏j∈Finset.range Q,if j=i then 1 else (y-x j)^n j

theorem mask_product (n H:ℕ) (f:ℤ) (fit:n≤H):
    (∏j∈Finset.range H,(1+(if j<n then (1:ℤ) else 0)*(f-1)))=f^n:=by
  let g:=fun j:ℕ=>1+(if j<n then (1:ℤ) else 0)*(f-1)
  change ∏j∈Finset.range H,g j=_
  rw [show H=n+(H-n) by omega,Finset.prod_range_add]
  have yes (j:ℕ) (hj:j∈Finset.range n):g j=f:=by simp [g,Finset.mem_range.mp hj]
  have no (j:ℕ) (_:j∈Finset.range (H-n)):g (n+j)=1:=by simp [g]
  rw [Finset.prod_congr rfl yes,Finset.prod_congr rfl no]
  simp

theorem nodal_value (q h i:Term k) (y:Recipe k) (v:Fin k→ℕ) (s:ℕ→ℤ)
    (x:ℕ→ℤ) (n:ℕ→ℕ) (src:Source s (q.eval v) (h.eval v) x n):
    (nodal q h i y).value v s=product (q.eval v) (i.eval v) x n (y.value v s):=by
  let B:=space (q.eval v) (h.eval v)
  change (∏j∈Finset.range (q.eval v),(.equals idx i.up oneR (.fold true h.up (factor q.up h.up idx y.lift)):Recipe _).value (extend v j) s)=∏j∈Finset.range (q.eval v),_
  apply Finset.prod_congr rfl;intro j hj
  have jq:=Finset.mem_range.mp hj
  let t:=extend v j
  have qj:idx.eval t=j:=idx_value v j
  by_cases same:j=i.eval v
  · change (if idx.eval t=i.up.eval t then s 1 else _)=_
    rw [qj,Term.lifted,if_pos same,if_pos same,src.one_]
  · change (if idx.eval t=i.up.eval t then s 1 else _)=_
    rw [qj,Term.lifted,if_neg same,if_neg same]
    change (∏b∈Finset.range (h.up.eval t),(factor q.up h.up idx y.lift).value (extend t b) s)=_
    rw [Term.lifted]
    apply Eq.trans _ (mask_product (n j) (h.eval v) (y.value v s-x j) (src.fits j jq))
    apply Finset.prod_congr rfl;intro b hb
    let diff:=minusR y.lift (.read (site idx))
    let u:=extend t b
    have fl:(flag q.up.up h.up.up idx.up idx).eval u=2+q.eval v+j*h.eval v+b:=by
      simp only [u,t,flag,site,Term.plus,Term.eval,Bin.eval,Term.times_value,Term.lifted,idx_value]
    have dval:diff.lift.value u s=y.value v s-x j:=by
      rw [(diff.lifted t b s B).1,minus_value,(y.lifted v j s B).1]
      change _-s (2+idx.eval t)=_;rw [qj,src.node_ j jq]
    change s 1+s ((flag q.up.up h.up.up idx.up idx).eval u)*(diff.lift.value u s-s 1)=_
    rw [src.one_,fl,dval,src.bit_ j jq b (Finset.mem_range.mp hb)]
end Paper7.NativeHermiteMachine
#print axioms Paper7.NativeHermiteMachine.nodal_value
