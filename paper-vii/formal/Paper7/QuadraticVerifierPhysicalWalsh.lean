import Paper7.QuadraticVerifierPhysicalSubstitution
import Paper7.QuadraticVerifierPhysicalSerialize

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Walsh

/-- Eliminate coordinate zero and leave the second pivot as an unused slot. Its
two values supply exactly the factor two of the two-variable Walsh identity. -/
def padded (q : Poly (n+1)) (b : Fin n):Poly n:=
  let r:=q.erase 0;let l:=q.slope 0
  let h:=r.l b+r.q b b;let g:=fun i=>r.q b i+r.q i b
  poly (r.c+l.c*h) (fun i=>if i=b then 0 else r.l i+l.c*g i+h*l.l i)
    (fun i j=>if i=b ∨ j=b then 0 else r.q i j+l.l i*g j)

theorem erased (q : Poly (n+2)) (b : Fin (n+1)):
    (padded q b).erase b=(((q.erase 0).erase b).addProduct ((q.slope 0).erase b) ((q.erase 0).slope b)):=by
  simp [padded,Poly.erase,Poly.addProduct,Poly.slope,Affine.erase,Function.comp_def,Fin.succAbove_ne]

theorem pivot_gap (q : Poly (n+2)) (b : Fin (n+1)) (active:(q.slope 0).l b=1):
    gap q=gap (padded q b):=by
  have vanish:∀i,((padded q b).slope b).l i=0:=by simp [Poly.slope,padded]
  have c:((padded q b).slope b).c=0:=by simp [Poly.slope,padded]
  rw [gap_isolated (padded q b) b vanish,c,if_pos rfl,erased]
  exact gap_pivot q 0 b active

inductive Gain where
  | keep | twice | zero
deriving DecidableEq

def Gain.value : Gain→ℤ
  | .keep=>1
  | .twice=>2
  | .zero=>0

def next (q : Poly (n+1)):Poly n:=match QuadraticVerifier.pivot (q.slope 0) with
  | none=>q.erase 0
  | some b=>padded q b

def gain (q : Poly (n+1)):Gain:=match QuadraticVerifier.pivot (q.slope 0) with
  | some _=>.keep
  | none=>if (q.slope 0).c=0 then .twice else .zero

theorem transfer (q : Poly (n+1)):gap q=(gain q).value*gap (next q):=by
  cases choice:QuadraticVerifier.pivot (q.slope 0) with
  | none=>
    rw [gap_isolated q 0 (pivot_none choice)]
    simp only [gain,next,choice]
    split <;>simp [Gain.value]
  | some b=>
    cases n with
    | zero=>exact Fin.elim0 b
    | succ n=>simpa only [gain,next,choice,Gain.value,one_mul] using pivot_gap q b (pivot_some choice)

end Paper7.QuadraticVerifier.RankReduction.Physical.Walsh
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.transfer

