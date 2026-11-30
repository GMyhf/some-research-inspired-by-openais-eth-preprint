import Paper7.AlgebraPermissionAtomicCode

/-! Actual code for weighted literals, including every cap and physical
precision. Unused capacity never pads a word by the nominal public integer. -/
namespace Paper7.AtomicDigitCode
open FinitePrecision AtomicProgram AtomicHistory AtomicSpan AtomicCode
variable {I:Type} [DecidableEq I] {w:I→ℕ} {c:ℕ}

def lowerWord (b:Bit w) (k p:ℕ) (hp:0<p):Code w c [] p:=
  if h:0<k then .resize p hp (.resize k h (.atom [] b.1 (by have:=b.2.isLt;omega))) else .lit [] p hp 0

theorem lowerWord_trace (b:Bit w) (k p:ℕ) (hp:0<p):let q:=lowerWord (c:=c) b k p hp
    q.safe ∧ (∀x,q.eval x=((native w b.1 x).val%2^k:ℕ)) ∧ q.nodes≤3 ∧ q.peak≤max p (max k (w b.1)):=by
  dsimp only
  by_cases h:0<k
  · rw [lowerWord,dif_pos h]
    refine ⟨trivial,?_,le_refl _,le_refl _⟩
    intro x;change ((((native w b.1 x).val:Word k).val:ℕ):Word p)=_
    rw [ZMod.val_natCast]
  · have hk:k=0:=by omega
    subst k;simp [lowerWord,Code.safe,Code.eval,Code.nodes,Code.peak,Nat.mod_one]

def digit (b:Bit w) (p:ℕ) (hp:0<p):Code w c [] p:=
  .bin .sub (lowerWord b (idx b+1) p hp) (lowerWord b (idx b) p hp)

theorem digit_trace (b:Bit w) (p:ℕ) (hp:0<p):let q:=digit (c:=c) b p hp
    q.safe ∧ (∀x,q.eval x=((2^idx b*(flag {b} x).toNat:ℕ):Word p)) ∧
    q.nodes≤7 ∧ q.peak≤max p (w b.1):=by
  dsimp only
  obtain ⟨okU,upper,costU,wpU⟩:=lowerWord_trace (c:=c) b (idx b+1) p hp
  obtain ⟨okL,lower,costL,wpL⟩:=lowerWord_trace (c:=c) b (idx b) p hp
  refine ⟨⟨okU,okL⟩,?_,?_,?_⟩
  · intro x
    change _-_=_;rw [upper,lower,sub_eq_iff_eq_add,←Nat.cast_add,Nat.mod_pow_succ,←Nat.toNat_testBit,native_digit]
    simp [flag,Nat.add_comm]
  · change _+_+1≤7;omega
  · change max p (max _ _)≤max p (w b.1)
    have small:idx b<w b.1:=b.2.isLt
    omega

def weighted (b:Bit w):(L:List ℕ)→(p:ℕ)→0<p→Code w c L p
  | [],p,hp=>digit b p hp
  | a::L,p,hp=>
    let k:=min (idx b-L.sum) a
    .shift p k hp (min_le_right ..) (weighted b L (k+p) (by omega))

theorem weighted_trace (b:Bit w) (L:List ℕ) (p:ℕ) (hp:0<p):let q:=weighted (c:=c) b L p hp
    q.safe ∧ (∀x,q.eval x=((2^(idx b-L.sum)*(flag {b} x).toNat:ℕ):Word p)) ∧
    q.nodes≤L.length+7 ∧ q.peak≤max (w b.1) (p+min (idx b) L.sum):=by
  dsimp only
  induction L generalizing p with
  | nil=>simpa [weighted,max_comm] using digit_trace (c:=c) b p hp
  | cons a L ih=>
    let k:=min (idx b-L.sum) a
    have room:0<k+p:=by omega
    obtain ⟨safe_,outputs,cost,width⟩:=ih (k+p) room
    have scale_:idx b-L.sum=k+(idx b-(a+L.sum)):=by dsimp [k];omega
    have val (x:Cube w):(weighted (c:=c) b L (k+p) room).eval x=
        ((2^k*(2^(idx b-(a+L.sum))*(flag {b} x).toNat):ℕ):Word (k+p)):=by
      apply (outputs x).trans
      apply congrArg (fun n:ℕ=>(n:Word (k+p)))
      conv_lhs=>rw [scale_,pow_add]
      ring
    refine ⟨⟨safe_,?_⟩,?_,?_,?_⟩
    · intro x;change 2^k∣((weighted (c:=c) b L (k+p) room).eval x).val;rw [val];exact (AtomicLiterals.quotient_value ..).1
    · intro x;change publicShift p k ((weighted (c:=c) b L (k+p) room).eval x)=_;rw [val];exact (AtomicLiterals.quotient_value ..).2
    · change (weighted (c:=c) b L (k+p) room).nodes+1≤(a::L).length+7;simp only [List.length_cons];omega
    · change max p (weighted (c:=c) b L (k+p) room).peak≤max (w b.1) (p+min (idx b) (a+L.sum))
      have ar:k+p+min (idx b) L.sum=p+min (idx b) (a+L.sum):=by dsimp [k];omega
      rw [ar] at width;omega

def literal (b:Bit w) (L:List ℕ) (p:ℕ) (hp:0<p) (lo:idx b<L.sum+max 1 c):Code w c L p:=
  let e:=idx b-L.sum
  if z:e=0 then weighted b L p hp else
    .read p e hp (Nat.lt_succ_self e) (by dsimp [e] at *;omega) (weighted b L (e+1) (by omega))

theorem literal_trace (b:Bit w) (L:List ℕ) (p:ℕ) (hp:0<p) (lo:idx b<L.sum+max 1 c):
    let q:=literal b L p hp lo
    q.safe ∧ (∀x,q.eval x=((flag {b} x).toNat:Word p)) ∧ q.nodes≤L.length+10 ∧ q.peak≤p+w b.1:=by
  dsimp only
  let e:=idx b-L.sum
  have eb:idx b<w b.1:=b.2.isLt
  by_cases z:e=0
  · obtain ⟨ok,aval,cost,width⟩:=weighted_trace (c:=c) b L p hp
    rw [literal,dif_pos (show idx b-L.sum=0 from z)]
    exact ⟨ok,by simpa only [show idx b-L.sum=0 from z,pow_zero,one_mul] using aval,by omega,by omega⟩
  · have ne:idx b-L.sum≠0:=z
    obtain ⟨ok,aval,cost,width⟩:=weighted_trace (c:=c) b L (e+1) (Nat.succ_pos _)
    rw [literal,dif_neg ne]
    refine ⟨ok,?_,?_,?_⟩
    · intro x;change ((((weighted (c:=c) b L (e+1) (Nat.succ_pos _)).eval x).val.testBit e).toNat:Word p)=_
      rw [aval,ZMod.val_natCast,Nat.testBit_mod_two_pow]
      cases flag {b} x <;> simp [e]
    · change (weighted (c:=c) b L (e+1) (Nat.succ_pos _)).nodes+3≤_;omega
    · change max p (weighted (c:=c) b L (e+1) (Nat.succ_pos _)).peak≤_
      have upper:e+1+min (idx b) L.sum≤w b.1:=by dsimp [e];omega
      omega

#print axioms weighted_trace
#print axioms literal_trace
end Paper7.AtomicDigitCode
