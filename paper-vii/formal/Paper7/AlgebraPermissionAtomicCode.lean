import Paper7.AlgebraPermissionAtomicNormal

/-! A materialized typed expression tree for the constructive atomic
normal form. Nodes, live word widths and exact shift legality are observable. -/
namespace Paper7.AtomicCode
open FinitePrecision AtomicProgram
variable {I:Type} [DecidableEq I] {w:I→ℕ}
inductive Op | add | sub | mul deriving DecidableEq
def Op.apply {p:ℕ}:Op→Word p→Word p→Word p
  | .add,a,b=>a+b
  | .sub,a,b=>a-b
  | .mul,a,b=>a*b

inductive Code (w:I→ℕ) (c:ℕ):List ℕ→ℕ→Type
  | atom (L:List ℕ) (i:I) (hp:0<w i):Code w c L (w i)
  | lit (L:List ℕ) (p:ℕ) (hp:0<p) (n:ℕ):Code w c L p
  | bin {L p} (op:Op):Code w c L p→Code w c L p→Code w c L p
  | resize {L p} (q:ℕ) (hp:0<q):Code w c L p→Code w c L q
  | shift {L a} (p k:ℕ) (hp:0<p) (hk:k≤a):Code w c L (k+p)→Code w c (a::L) p
  | read {L p} (q t:ℕ) (hq:0<q) (real:t<p) (low:t<c):Code w c L p→Code w c L q

namespace Code
variable {c p:ℕ} {L:List ℕ}
def eval : {L:List ℕ}→{p:ℕ}→Code w c L p→Cube w→Word p
  | _,_,.atom _ i _,x=>native w i x
  | _,_,.lit _ _ _ n,_=>(n:ℕ)
  | _,_,.bin op a b,x=>op.apply (eval a x) (eval b x)
  | _,_,.resize _ _ a,x=>((eval a x).val:ℕ)
  | _,_,.shift p k _ _ a,x=>publicShift p k (eval a x)
  | _,_,.read _ t _ _ _ a,x=>((eval a x).val.testBit t).toNat

def safe : {L:List ℕ}→{p:ℕ}→Code w c L p→Prop
  | _,_,.atom ..|_,_,.lit ..=>True
  | _,_,.bin _ a b=>safe a ∧ safe b
  | _,_,.resize _ _ a|_,_,.read _ _ _ _ _ a=>safe a
  | _,_,.shift _ k _ _ a=>safe a ∧ ∀x,2^k∣(eval a x).val

def nodes : {L:List ℕ}→{p:ℕ}→Code w c L p→ℕ
  | _,_,.atom ..|_,_,.lit ..=>1
  | _,_,.bin _ a b=>nodes a+nodes b+1
  | _,_,.resize _ _ a|_,_,.shift _ _ _ _ a=>nodes a+1
  | _,_,.read _ _ _ _ _ a=>nodes a+3

def peak : {L:List ℕ}→{p:ℕ}→Code w c L p→ℕ
  | _,_,.atom _ i _=>w i
  | _,_,.lit _ p _ _=>p
  | _,p,.bin _ a b=>max p (max (peak a) (peak b))
  | _,p,.resize _ _ a|_,p,.shift _ _ _ _ a|_,p,.read _ _ _ _ _ a=>max p (peak a)

theorem sound (code:Code w c L p) (ok:code.safe) (D:Set (Cube w)):Build w c D L p code.eval:=by
  induction code with
  | atom L i hp=>exact .atom D L i hp
  | lit L p hp n=>exact .const D L p hp (n:Word p)
  | bin op a b ia ib=>
    cases op with
    | add=>exact (ia ok.1).add (ib ok.2)
    | sub=>exact (ia ok.1).sub (ib ok.2)
    | mul=>exact (ia ok.1).mul (ib ok.2)
  | resize q h a ih=>exact (ih ok).resize q h
  | shift p k hp hk a ih=>exact (ih ok.1).shift hk hp (fun x _=>ok.2 x)
  | @read L p q t hq real low a ih=>
    apply Build.branch t real low (ih ok)
    · apply (Build.const _ _ q hq (0:Word q)).agree
      intro x hx;change 0=(((a.eval x).val.testBit t).toNat:Word q)
      rw [hx.2];simp
    · apply (Build.const _ _ q hq (1:Word q)).agree
      intro x hx;change 1=(((a.eval x).val.testBit t).toNat:Word q)
      rw [hx.2];simp

end Code
#print axioms Code.sound
end Paper7.AtomicCode
