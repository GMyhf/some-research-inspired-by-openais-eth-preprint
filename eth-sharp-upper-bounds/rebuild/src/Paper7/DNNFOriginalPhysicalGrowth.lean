import Paper7.DNNFOriginalSourcePhysical

/-! A polynomial with ordinary nonnegative integer coefficients dominates
the whole counted circuit and stream charge at one argument of the form
2^w times a polynomial in the public source dimensions. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder
open OrdinarySource OrdinaryFile OrdinaryFile.Writer BitRows BitStream DefinitionalCNF

theorem self_pow (x : ℕ) : x≤2^x := by
  induction x with
  | zero => simp
  | succ x ih => rw [pow_succ]; have := Nat.two_pow_pos x; omega

theorem addr_linear (x : ℕ) : addressWidth x≤x := (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr (self_pow x)

def growthPoly (x : ℕ) :=
  let C := 1+x*(1+x*(23*x+8))
  let J := 1+x*(4+2*x)+x*(x*(2*x+3)+3+x*(x*(2*x+2)+2))
  let D := x*(x*(2*x+3)+2)+x*x+(1+x*(x*(23*x+8)))
  let A := x*(2*(C+1)+(C+x*J)+D+(x+1)*(1+D)+5)+2
  let P := x*(x+(x*(x*(2*x+3)+2)+(x*(x+2)+1))+3)+1
  let Q := x*((3+x+2*x)*(5*(P+2)+12))+x*(x*(x+4)+1)
  let R := x*(x+3)+1
  let M := x*(4*R+12)+x*(x*(6*R+8)+R)+1
  let B := 2*(x+1)+1+x*(3+x+2*x)+x
  A+(Q+(M+x*(8*x+3+(8+2*x+2*x))+3*x+3*B))

theorem physical_envelope (m n w S h c K N x : ℕ) (prune : Bool)
    (a : addressWidth (m+n)≤x) (wn : w≤x) (sn : S≤x) (hn : h≤x) (cn : c≤x) (kn : K≤x)
    (nn : N≤x) (en : 2^w≤x) (gn : N*2^w*5≤x) :
    rawPrice (addressWidth (m+n)) w S h c K N+suffixPrice m n N w prune≤growthPoly x := by
  let g := N*2^w*5
  have de : addressWidth m≤x := (width_mono (Nat.le_add_right _ _)).trans a
  have dn : addressWidth N≤x := (addr_linear _).trans nn
  have dg : addressWidth g≤x := (addr_linear _).trans gn
  have dgs : addressWidth (g+1)≤x+1 := (addr_linear _).trans (Nat.add_le_add_right gn 1)
  have M : (if prune then markPrice g else 1)≤x*(4*(x*(x+3)+1)+12)+x*(x*(6*(x*(x+3)+1)+8)+(x*(x+3)+1))+1 := by
    cases prune
    · simp
    · simp only [if_true,markPrice]
      apply (Nat.le_add_right _ _).trans'
      gcongr
  unfold suffixPrice nicePrice Writer.rowPrice bitsBound fieldPrice pointerPrice rawPrice planPrice coordPrice tablePrice diffPrice growthPoly
  dsimp only
  change _ + (_ + ((if prune then markPrice g else 1)+g*_+3*g+3*_)) ≤ _
  gcongr

def publicDimension (a w t S h c K : ℕ) := 3+a+w+t+S+h+c+K

def growthArgument (a w t S h c K : ℕ) := 5*(2^w)*(publicDimension a w t S h c K)^2

theorem growth_source (m n w : ℕ) (s : Shape (Fin (m+n))) (F : CNF (Fin (m+n))) (prune : Bool) :
    frontPrice m n w s F prune ≤ growthPoly (growthArgument (addressWidth (m+n)) w (leaves s)
      (occurrences s).length (height s) F.length (literals F)) := by
  let t := leaves s
  let a := addressWidth (m+n)
  let S := (occurrences s).length
  let h := height s
  let c := F.length
  let K := literals F
  let d := publicDimension a w t S h c K
  let N := t*(w+3)-1
  let E := 2^w
  let x := growthArgument a w t S h c K
  have dd : 1≤d := by dsimp [d,publicDimension]; omega
  have ePos : 1≤E := Nat.two_pow_pos w
  have dsq : d≤d^2 := by rw [pow_two]; simpa using Nat.mul_le_mul_left d dd
  have large : d^2≤x := by
    have A : 1≤5*E := by omega
    exact (Nat.one_mul (d^2)) ▸ (Nat.mul_le_mul_right (d^2) A)
  have dt : d≤x := dsq.trans large
  have T : t≤d := by dsimp [d,publicDimension]; omega
  have W : w+3≤d := by dsimp [d,publicDimension]; omega
  have nsmall : N≤d^2 := (Nat.sub_le _ _).trans (by rw [pow_two];exact Nat.mul_le_mul T W)
  have exp : E≤x := by
    have B : 1≤d^2 := dd.trans dsq
    have A : E≤5*E := by omega
    exact A.trans (by change 5*E≤5*E*d^2;simpa using Nat.mul_le_mul_left (5*E) B)
  have gate : N*E*5≤x := by
    change _≤5*E*d^2
    calc
      _≤d^2*E*5 := by gcongr
      _=_ := by ring
  apply physical_envelope _ _ _ _ _ _ _ _ _ _ _ (by dsimp [d,publicDimension] at dt;omega)
    (by dsimp [d,publicDimension] at dt;omega) (by dsimp [d,publicDimension] at dt;omega)
    (by dsimp [d,publicDimension] at dt;omega) (by dsimp [d,publicDimension] at dt;omega)
    (nsmall.trans large) exp gate
  change a≤x
  dsimp [d,publicDimension] at dt
  omega

end Paper7.DNNF.OrdinaryTree.SparseOrder
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.physical_envelope
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.growth_source
