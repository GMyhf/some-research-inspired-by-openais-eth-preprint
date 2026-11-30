import Paper7.AlgebraPermissionAtomicNormal

/-! The exact minimum monomial scale, the same-layer AND cost, and the
precise schedule threshold for a native word's most significant bit. -/
namespace Paper7.AtomicSharp
open Finset AtomicSpan AtomicArithmetic AtomicHistory AtomicProgram AtomicMobius AtomicLiterals AtomicCarry AtomicNecessity FinitePrecision
variable {I:Type} [DecidableEq I] {w:I→ℕ} {c:ℕ} {L:List ℕ}

theorem scale (s:Cube w) (h:ℕ):
    Ready c Set.univ L (fun x=>2^h*(flag s x).toNat) ↔ mu L.sum c s≤h:=by
  constructor
  · intro route
    let p:=h+1
    let z:Word p:=((2^h:ℕ):Word p)
    have exact_:(fun x:Cube w=>((2^h*(flag s x).toNat:ℕ):Word p))=(fun x=>if s⊆x then z else 0):=by
      funext x;by_cases hs:s⊆x <;> simp [flag,hs,z]
    have law:=AtomicNecessity.full (route p (by dsimp [p];omega)) s
    simp only [exact_,single,if_true] at law
    have val:z.val=2^h:=ZMod.val_natCast_of_lt (Nat.pow_lt_pow_succ (by decide:1<2))
    rw [val] at law
    have at_:= (Nat.pow_le_pow_iff_right (by decide:1<2)).mp (Nat.le_of_dvd (Nat.two_pow_pos _) law)
    dsimp [p] at at_;omega
  · intro room
    have r:=times (AtomicLiterals.constant (c:=c) (D:=Set.univ) (L:=L) (2^(h-mu L.sum c s))) (monomial s)
    convert r using 1
    funext x;dsimp only
    rw [←mul_assoc,←pow_add,Nat.sub_add_cancel room]

theorem log_scale (r j:ℕ) (hr:0<r):Nat.clog 2 (r*2^j)=j+Nat.clog 2 r:=by
  let k:=Nat.clog 2 (r*2^j)
  have room:r*2^j≤2^k:=Nat.le_pow_clog (by decide:1<2) _
  have lower:2^j≤r*2^j:=by simpa using Nat.mul_le_mul_right (2^j) hr
  have hj:j≤k:=(Nat.pow_le_pow_iff_right (by decide:1<2)).mp (lower.trans room)
  have exact_:(k-j)+j=k:=Nat.sub_add_cancel hj
  have rfit:r≤2^(k-j):=by
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos j)
    rw [←pow_add,exact_];exact room
  apply le_antisymm
  · apply (Nat.clog_le_iff_le_pow (by decide:1<2)).mpr
    rw [pow_add,Nat.mul_comm (2^j)]
    exact Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide:1<2) r)
  · have h:Nat.clog 2 r≤k-j:=(Nat.clog_le_iff_le_pow (by decide:1<2)).mpr rfit
    change _≤k;omega

theorem layer (s:Cube w) (j h:ℕ) (positive:0<j) (present:s.Nonempty) (level:∀b∈s,idx b=j):
    Ready 0 Set.univ [] (fun x=>2^h*(flag s x).toNat) ↔ j+Nat.clog 2 s.card≤h:=by
  rw [scale]
  have wt (b:Bit w) (hb:b∈s):weights idx 0 0 b=2^j:=by simp [weights,weight,level b hb,positive.ne']
  have mass_:mass (weights idx 0 0) s=s.card*2^j:=by
    simpa only [Finset.sum_const,nsmul_eq_mul] using sum_congr rfl wt
  simp only [List.sum_nil,mu,mass_,log_scale _ _ (Finset.card_pos.mpr present)]

theorem literal (b:Bit w):
    Ready c Set.univ L (fun x=>(flag {b} x).toNat) ↔ idx b<L.sum+max 1 c:=by
  constructor
  · intro run
    have r:Ready c Set.univ L (fun x=>2^0*(flag {b} x).toNat):=by simpa using run
    have need:mu L.sum c {b}≤0:=(scale {b} 0).mp r
    by_contra no
    have hi:L.sum+max 1 c≤ idx b:=Nat.le_of_not_gt no
    simp only [mu,mass,Finset.sum_singleton,weights,weight,if_pos hi,Nat.clog_pow _ _ (by decide:1<2)] at need
    omega
  · exact AtomicLiterals.low b

def top (i:I) (pos:0<w i):Bit w:=⟨i,⟨w i-1,by omega⟩⟩
theorem highest (i:I) (pos:0<w i):
    Ready c Set.univ L (fun x=>(flag {top i pos} x).toNat) ↔ w i-max 1 c≤L.sum:=by
  rw [literal];change w i-1<L.sum+max 1 c ↔ _;omega

#print axioms scale
#print axioms layer
#print axioms highest
end Paper7.AtomicSharp
