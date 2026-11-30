import Paper7.AlgebraPermissionGaussianSwapCells
import Paper7.AlgebraPermissionGaussianSchurTable

/-! Materialize every entry of the pivot transposition in a fresh
square table. The selected row becomes row zero, its previous position
receives the untouched old row zero, and all others are copied. -/
set_option maxHeartbeats 1600000
namespace Paper7.PermissionGaussianSwapTable
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  PermissionGaussianRectangle PermissionGaussianSwapCells
open PermissionGaussianSchurTable (atT)

def scratch (w n d:ℕ):=d+w*((n+1)*(n+1))
def cell (w n a flags d i j:ℕ):List Row:=
  let N:=n+1;let tmp:=scratch w n d;let dst:=addr w d N i j
  if i=0 then firstCode w N (fun r=>addr w a N r j) flags dst tmp
  else tailCode w (addr w a N 0 j) (addr w a N i j) (flags+i) dst tmp
def code_ (w n a flags d:ℕ):List Row:=schedule (n+1) (n+1) (cell w n a flags d)
def tempT (w n d:Term u):=let N:=n.plus (.constant 1);d.plus (w.times (N.times N))
def newFirst (w n a flags d j:Term u):Family u:=
  let N:=n.plus (.constant 1);let r:Term (u+1):=.var (Fin.last u)
  firstT w N (atT w.up a.up N.up r j.up) flags (atT w d N (.constant 0) j) (tempT w n d)
def newLater (w n a flags d i j:Term u):Family u:=
  let N:=n.plus (.constant 1);let r:=i.plus (.constant 1)
  tailT w (atT w a N (.constant 0) j) (atT w a N r j) (flags.plus r) (atT w d N r j) (tempT w n d)
def emit (w n a flags d:Term u):Family u:=
  let N:=n.plus (.constant 1)
  .seq (.each N (newFirst w.up n.up a.up flags.up d.up (.var (Fin.last u))))
    (.each n (.each N.up (newLater w.up.up n.up.up a.up.up flags.up.up d.up.up
      (.var ((Fin.last u).castSucc)) (.var (Fin.last (u+1))))))

theorem heads (n q:ℕ) (f:ℕ→ℕ→List Row):schedule (n+1) q f=
    (List.range q).flatMap (f 0)++(List.range n).flatMap (fun i=>(List.range q).flatMap (f (i+1))):=by
  unfold schedule
  conv_lhs=>arg 2;rw [List.range_succ_eq_map]
  rw [List.flatMap_cons,List.flatMap_map]

theorem printed (w n a flags d:Term u) (v:Fin u→ℕ):(emit w n a flags d).rows v=
    code_ (w.eval v) (n.eval v) (a.eval v) (flags.eval v) (d.eval v):=by
  simp only [emit,Family.rows,newFirst,newLater,first_printed,tail_printed,atT,tempT,
    Term.lifted,Term.plus,Term.times_value,Term.eval,Bin.eval,extend,Fin.lastCases_last,Fin.lastCases_castSucc]
  rw [code_,heads]
  rfl

def moved (A:ℕ→ℕ→Word w) (r i j:ℕ):Word w:=if i=0 then A r j else if i=r then A 0 j else A i j

theorem result (w n a flags d:ℕ) (r:Fin (n+1)) (A:ℕ→ℕ→Word w) (m:ℤ→Bool)
    (fit:a+w*((n+1)*(n+1))≤d) (flagsFit:flags+(n+1)≤d)
    (src:holds w a (n+1) (n+1) m A)
    (one:∀i,i<n+1 → m (flags+i:ℕ)=decide (i=r.val)):
    let R:=rows 0 m (code_ w n a flags d)
    (∀q:ℕ,q<d → R q=m q) ∧ holds w d (n+1) (n+1) R (moved A r.val):=by
  let N:=n+1
  let s:=scratch w n d
  have ds:d≤s:=Nat.le_add_right .. 
  apply PermissionGaussianRectangle.scan
  intro i j hi hj b old
  have v (q:ℕ) (hq:q<N):view b (addr w a N q j) w=encode w (A q j):=
    (below_view m b d _ w old ((bounded hq hj w a).trans fit)).trans (src q j hq hj)
  have f (q:ℕ) (hq:q<N):b (flags+q:ℕ)=decide (q=r.val):=
    (old (flags+q) (by omega)).trans (one _ hq)
  have source (q:ℕ) (hq:q<N):addr w a N q j+w≤s:=((bounded hq hj w a).trans fit).trans ds
  have place:addr w d N i j+w≤s:=bounded hi hj w d
  unfold cell moved
  by_cases eq:i=0
  · subst i
    simpa only [if_pos rfl] using first w N (fun u=>addr w a N u j) flags (addr w d N 0 j) s b r (A r j)
      source (flagsFit.trans ds) place f (v r r.isLt)
  · simp only [if_neg eq]
    have out:=tail w (addr w a N 0 j) (addr w a N i j) (flags+i) (addr w d N i j) s b
      (A 0 j) (A i j) (source 0 (by omega)) (source i hi) (by omega) place (v 0 (by omega)) (v i hi)
    rw [f i hi] at out
    simpa only [decide_eq_true_eq] using out

#print axioms printed
#print axioms result
end Paper7.PermissionGaussianSwapTable
