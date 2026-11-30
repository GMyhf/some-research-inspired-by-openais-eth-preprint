import Paper7.AlgebraPermissionFileBounds

/-! Binary address overhead for the true serialized CNF. The published
one-copy ordinary instance and the square-log replicated instance use
the same file format and parser. -/
namespace Paper7.PermissionFilePrice
open PermissionFileBounds PermissionIndexedFile OrdinaryPermissions HCSwitch HCPermissions PhysicalCells
open scoped Classical
noncomputable section

theorem pointers {N n m t:ℕ}(upper:t≤2)
    (bound:n+m≤30000*(N+2)^2*logSize N^t):width n m≤20*logSize N:=by
  let L:=logSize N
  have lp:0<L:=by unfold L logSize;omega
  have nroom:N+2≤2^L:=(Nat.le_pow_clog (by decide) (N+2)).trans (Nat.pow_le_pow_right (by decide) (by unfold L logSize;omega))
  have lroom:L≤2^L:=Nat.lt_two_pow_self.le
  have lpow:L^t≤(2^L)^2:=(Nat.pow_le_pow_right lp upper).trans (Nat.pow_le_pow_left lroom 2)
  have cap:30000*(N+2)^2*L^t≤30000*(2^L)^4:=by
    calc _≤30000*(2^L)^2*(2^L)^2:=Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left nroom _)) lpow
         _=_:=by ring
  have big:0<(2^L)^4:=by positivity
  have exp:n+m+1≤2^(16+4*L):=by
    have pow:2^(16+4*L)=65536*(2^L)^4:=by rw [pow_add,Nat.mul_comm 4 L,pow_mul];rfl
    rw [pow];change n+m≤30000*(N+2)^2*L^t at bound;omega
  apply ((Nat.clog_le_iff_le_pow (by decide:1<2)).mpr exp).trans
  change 16+4*L≤20*L;omega

variable {N K:ℕ}(root:Fin N)(s:HCPermissions.P (K:=K) (loopless N)→Bool)

theorem bill (large:2≤N)(pos:0<K)(t:ℕ)(lo:1≤t)(hi:t≤2)(limit:K≤logSize N^t):
    (file (PhysicalCells.F root s)).length≤3000000*(N+2)^2*logSize N^(t+1):=by
  let F:=PhysicalCells.F root s;let L:=logSize N
  let S:=30000*(N+2)^2*L^t;let w:=width (Fintype.card (Name root K)) F.length
  have sum:Fintype.card (Name root K)+F.length+lengthSum F≤S:=budget root s large pos t lo limit
  have lpos:0<L:=by unfold L logSize;omega
  have spos:0<S:=by unfold S;positivity
  have wr:w≤20*L:=pointers hi (show Fintype.card (Name root K)+F.length≤S by omega)
  have wl:w+2≤22*L:=by omega
  have m: lengthSum F*(w+2)≤S*(22*L):=Nat.mul_le_mul (by omega) wl
  have sl:S≤S*L:=Nat.le_mul_of_pos_right _ lpos
  have ls:L≤S*L:=Nat.le_mul_of_pos_left _ spos
  have ones:1≤S*L:=Nat.mul_pos spos lpos
  calc
    (file (PhysicalCells.F root s)).length=3*w+1+F.length+lengthSum F*(w+2):=original_length F
    _≤100*S*L:=by nlinarith only [wr,m,sum,sl,ls,ones]
    _=3000000*(N+2)^2*logSize N^(t+1):=by dsimp only [S,L];rw [pow_succ];ring

theorem ordinary (large:2≤N)(seed:HCPermissions.P (K:=1) (loopless N)→Bool):
    (file (PhysicalCells.F root seed)).length≤3000000*(N+2)^2*logSize N^2:=by
  apply bill root seed large (by decide) 1 (by decide) (by decide)
  simp [logSize]

theorem replicated (large:2≤N)(seed:HCPermissions.P (K:=printedK N) (loopless N)→Bool):
    (file (PhysicalCells.F root seed)).length≤3000000*(N+2)^2*logSize N^3:=
  bill root seed large (PrintedWidths.positive_copies N) 2 (by decide) (by decide) (copies N)

#print axioms bill
#print axioms ordinary
#print axioms replicated
end
end Paper7.PermissionFilePrice
