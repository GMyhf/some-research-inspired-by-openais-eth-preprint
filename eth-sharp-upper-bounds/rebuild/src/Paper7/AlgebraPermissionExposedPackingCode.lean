import Paper7.AlgebraPermissionExposedPackingFormula
import Paper7.AlgebraPermissionExposedPackingBits

/-! One fixed formula reads the true owner and load bits, tests for a
free column, chooses the first such column and updates both wires.
All limits, addresses and public branches are counter expressions. -/
namespace Paper7.PermissionExposedPackingCode
open PermissionExposedPackingBits PermissionExposedGrid4 PermissionExposedPackingFormula
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree
open Formula

structure Params (α:Type) where
  src:α
  base:α
  q:α
  cap:α
  i:α

def Params.map (a:Params α) (f:α→β):Params β:=⟨f a.src,f a.base,f a.q,f a.cap,f a.i⟩
def pvals (a:Params (Term d)) (v:Fin d→ℕ):=a.map (fun t=>t.eval v)
def liftP (a:Params (Term d)):=a.map Term.up
theorem lifting (a:Params (Term d)) (v:Fin d→ℕ) (j:ℕ):pvals (liftP a) (extend v j)=pvals a v:=by
  cases a;simp only [liftP,pvals,Params.map,Term.lifted]

def raddr (a:Params (Term d)) (i h c t:Term d):=addr a.base (a.q.plus (.constant 2)) a.q a.cap i h c t
def inp (a:Params (Term d)) (which:ℕ) (r:Term d):=
  a.src.plus (((((Term.constant 2).times a.i).plus (.constant which)).times a.q).plus r)
def endF (a:Params (Term d)) (which:ℕ) (r:Term d):Formula d:=.bit (inp a which r)
def next_ (a:Term d) (n:ℕ):=a.plus (.constant n)
def prev_ (a:Term d) (n:ℕ):=a.minus (.constant n)
def occupancy (a:Params (Term d)) (r c t:Term d):Formula d:=
  .branch a.i (.constant 0) (.fixed false) (.bit (raddr a (prev_ a.i 1) (next_ r 2) c t))
def fitF (a:Params (Term d)) (c:Term d):Formula d:=
  let z:=liftP a;let r:=Term.var (Fin.last d)
  same false (.any a.q (binary (· && ·) (binary (· || ·) (endF z 0 r) (endF z 1 r))
    (occupancy z r c.up (prev_ z.cap 2))))
def good (a:Params (Term d)) (c:Term d):Formula d:=.bit (raddr a a.i (.constant 0) c (.constant 0))
def selected (a:Params (Term d)) (c:Term d):Formula d:=.bit (raddr a a.i (.constant 1) c (.constant 0))
def pickF (a:Params (Term d)) (c:Term d):Formula d:=
  binary (· && ·) (good a c) (same false (.any c (good (liftP a) (.var (Fin.last d)))))
def low (t:Term d) (n:ℕ):Formula d:=eqF (prev_ t n) (.constant 0)
def updateF (a:Params (Term d)) (r c t:Term d):Formula d:=
  let u:=endF a 0 r;let v:=endF a 1 r
  let prev:=fun j=>occupancy a r c (prev_ t j)
  binary (· || ·) (occupancy a r c t)
    (binary (· && ·) (selected a c)
      (binary (· || ·)
        (binary (· && ·) (binary (· || ·) u v)
          (binary (· || ·) (eqF t (.constant 0)) (prev 1)))
        (binary (· && ·) (binary (· && ·) u v)
          (binary (· || ·) (low t 1) (prev 2)))))
def body (a:Params (Term d)) (h c t:Term d):Formula d:=
  .branch h (.constant 0) (fitF a c)
    (.branch h (.constant 1) (pickF a c) (updateF a (prev_ h 2) c t))

theorem address (a:Params (Term d)) (v:Fin d→ℕ) (x b q R step_:ℕ) (spec:pvals a v=⟨x,b,q,R,step_⟩)
    (i h c t:Term d):(raddr a i h c t).eval v=place b q R (i.eval v) (h.eval v) (c.eval v) (t.eval v):=by
  have bb:a.base.eval v=b:=congrArg Params.base spec
  have qq:a.q.eval v=q:=congrArg Params.q spec
  have rr:a.cap.eval v=R:=congrArg Params.cap spec
  simp only [raddr,evaluate,Term.plus,Term.eval,Bin.eval,bb,qq,rr,place]
theorem input_address (a:Params (Term d)) (v:Fin d→ℕ) (x b q R i:ℕ) (spec:pvals a v=⟨x,b,q,R,i⟩)
    (which:ℕ) (r:Term d):(inp a which r).eval v=data x q i which (r.eval v):=by
  have xx:a.src.eval v=x:=congrArg Params.src spec
  have qq:a.q.eval v=q:=congrArg Params.q spec
  have ii:a.i.eval v=i:=congrArg Params.i spec
  simp only [inp,Term.times_value,Term.plus,Term.eval,Bin.eval,xx,qq,ii,data,Nat.add_assoc]

#print axioms input_address
end Paper7.PermissionExposedPackingCode
