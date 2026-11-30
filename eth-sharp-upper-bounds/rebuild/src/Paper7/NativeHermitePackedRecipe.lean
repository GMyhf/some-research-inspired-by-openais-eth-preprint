import Paper7.NativeHermiteNodalRecipe
import Paper7.FinitePrecisionHermiteEmitter

namespace Paper7.NativeHermiteMachine
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Polynomial HermiteEmitter
open scoped BigOperators Polynomial

def atNode (i:Term k):Recipe k:=.read (site i)
def radix (b:Term k):Recipe k:=(plusR oneR oneR).pow_ (addi b 1)
def D (q h i:Term k):Recipe k:=nodal q h i (atNode i)
def error (q h i b:Term k):Recipe k:=minusR (D q h i) (nodal q h i (plusR (atNode i) (radix b)))
def geometric (q h i m b:Term k):Recipe k:=
  .fold false m (timesR ((D q h i).lift.pow_ (m.up.minus idx)) ((error q h i b).lift.pow_ idx))
def localPacked (q h i m j b:Term k):Recipe k:=timesR ((radix b).pow_ j) (geometric q h i m b)
def outer (q h i:Term k):Recipe k:=nodal q h i zeroR
def denom (q h i m:Term k):Recipe k:=(D q h i).pow_ (addi m 1)
def atFin {T:Type} (Q:ℕ) (x:ℕ→T) (i:Fin Q):T:=x i.val

theorem product_spec (Q:ℕ) (i:Fin Q) (x:ℕ→ℤ) (n:ℕ→ℕ) (y:ℤ):
    product Q i.val x n y=(HermiteInteger.nodal (atFin Q x) (atFin Q n) i).eval y:=by
  classical
  rw [product,←Fin.prod_univ_eq_prod_range,HermiteInteger.nodal,eval_prod]
  rw [←Finset.mul_prod_erase Finset.univ (fun t:Fin Q=>if t.val=i.val then (1:ℤ) else (y-x t.val)^n t.val) (Finset.mem_univ i)]
  rw [if_pos rfl,one_mul]
  apply Finset.prod_congr rfl;intro t ht
  have ne:t.val≠i.val:=fun yes=>(Finset.mem_erase.mp ht).1 (Fin.ext yes)
  rw [if_neg ne,eval_pow,eval_sub,eval_X,eval_C];rfl

theorem radix_value (b:Term k) (v:Fin k→ℕ) (s:ℕ→ℤ) (one:s 1=1):
    (radix b).value v s=(2:ℤ)^(b.eval v+1):=by
  rw [radix,((plusR oneR oneR).powered (addi b 1) v s 0).1,plus_value]
  change (s 1+s 1)^_=_
  rw [one];rfl

theorem scalar_nodal (Q:ℕ) (i:Fin Q) (x:ℕ→ℤ) (n:ℕ→ℕ) (Y:HermiteEmitter.Expr) (z:ℤ):
    (nodalExpr (atFin Q x) (atFin Q n) i Y).scalar z=product Q i.val x n (Y.scalar z):=by
  rw [product_spec,Expr.scalar_spec,nodal_poly,eval_comp,Expr.scalar_spec]

theorem parts (q h i b:Term k) (v:Fin k→ℕ) (s:ℕ→ℤ) (x:ℕ→ℤ) (n:ℕ→ℕ)
    (src:Source s (q.eval v) (h.eval v) x n) (inside:i.eval v<q.eval v):
    let t:Fin (q.eval v):=⟨i.eval v,inside⟩;let X:=atFin (q.eval v) x;let N:=atFin (q.eval v) n;let B:ℤ:=2^(b.eval v+1)
    (D q h i).value v s=(denExpr X N t).scalar B ∧
      (error q h i b).value v s=(delta X N t).scalar B ∧
      (outer q h i).value v s=(nodalExpr X N t (.value 0)).scalar 0:=by
  let t:Fin (q.eval v):=⟨i.eval v,inside⟩;let X:=atFin (q.eval v) x;let N:=atFin (q.eval v) n;let B:ℤ:=2^(b.eval v+1)
  have node:(atNode i).value v s=x (i.eval v):=src.node_ _ inside
  have den_:(D q h i).value v s=(denExpr X N t).scalar B:=by
    rw [D,nodal_value q h i (atNode i) v s x n src,node,denExpr,scalar_nodal];rfl
  refine ⟨den_,?_,?_⟩
  · change (D q h i).value v s-(nodal q h i (plusR (atNode i) (radix b))).value v s=(denExpr X N t).scalar B-(around X N t).scalar B
    rw [den_,nodal_value q h i _ v s x n src,plus_value,node,radix_value b v s src.one_,around,scalar_nodal];rfl
  · rw [outer,nodal_value q h i zeroR v s x n src,scalar_nodal]
    change product _ _ _ _ (s 0)=product _ _ _ _ 0
    rw [src.zero_]
end Paper7.NativeHermiteMachine
#print axioms Paper7.NativeHermiteMachine.parts
