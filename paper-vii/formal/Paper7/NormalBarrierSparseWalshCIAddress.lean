import Paper7.NormalBarrierSparseWalshCIFastRate

/-! A single binary register width accommodates the complete allocation
counter, every address generated inside it, and the two larger index
expressions used in the field compiler and transform. It depends only on
the source size and the fixed tradeoff after the sparsity cap is clamped. -/
namespace Paper7.NormalBarrier.SparseWalshCI.Work
open QuadraticVerifier Condenser Parameters CircuitEncoding

def registerBits (p : ℕ) := 64*(p+1)^2+128

theorem shape_dims (t v g k : ℕ) (kp : 0<k) (kc : k≤2^v) :
    let p:=shape t v g
    let d_:=d t 128 v
    let b_:=b t 128 v
    let m_:=m t 128 v k
    d_≤p ∧ b_≤p ∧ m_≤p ∧ v≤p ∧ q t 128 v≤p ∧ 3^outer v≤p := by
  have D : d t 128 v≤q t 128 v:=Nat.le_of_lt Nat.lt_two_pow_self
  have b_ : b t 128 v≤d t 128 v:=by unfold b d;gcongr;omega
  have m_ : m t 128 v k≤v+4:= (Nat.add_le_add_right (Nat.div_le_self ..) 1).trans (by have:κ k≤v+3:=(entropy kp kc).2.2;omega)
  have no_:= (outer_bounds v).2
  dsimp only [shape];omega

theorem exponential_cap (p D M : ℕ) (dsmall : D≤p) (msmall : M≤p) :
    2^(D*M)*(10^8*(p+1)^12)<2^(registerBits p-2) := by
  have c : 10^8≤2^27:=by decide
  have u : p+1≤2^(p+1):=Nat.le_of_lt Nat.lt_two_pow_self
  have growth:2^(D*M)*(10^8*(p+1)^12)≤2^(D*M)*(2^27*(2^(p+1))^12):=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul c (Nat.pow_le_pow_left u 12))
  rw [←pow_mul,←pow_add,←pow_add] at growth
  have prod:=Nat.mul_le_mul dsmall msmall
  apply growth.trans_lt (Nat.pow_lt_pow_right (by decide : 1<2) ?_)
  unfold registerBits
  have : D*M+(27+(p+1)*12)+3≤64*(p+1)^2+128:=by nlinarith only [prod,Nat.zero_le (p*p),Nat.zero_le p]
  omega

theorem allocation_fits (t s : ℕ) (c : Circuit (Fin w)) (tp : 0<t) (sp : 0<s) :
    let v:=(prepare w).width
    let W:=registerBits (shape t v c.gates)
    (circuitExecution t s c).2<2^(W-2) := by
  let v:=(prepare w).width
  let k:=min s (2^v)
  obtain ⟨a,_,e,_,_,_⟩:=shape_dims t v c.gates k (lt_min sp (Nat.two_pow_pos _)) (min_le_right ..)
  exact (circuit_bound t s c tp sp).trans_lt (exponential_cap _ _ _ a e)

theorem index_fits (t v g k : ℕ) (kp : 0<k) (kc : k≤2^v) :
    let p:=shape t v g
    let W:=registerBits p
    let b_:=b t 128 v
    let m_:=m t 128 v k
    let D:=d t 128 v
    v+b_*m_+1<W-2 ∧ 2*v+m_*D+D+8<W-2 := by
  obtain ⟨a,b1,e,f,_,_⟩:=shape_dims t v g k kp kc
  let p:=shape t v g
  have h:=Nat.mul_le_mul b1 e
  have j:=Nat.mul_le_mul e a
  change v+b t 128 v*m t 128 v k+1<registerBits p-2 ∧ 2*v+m t 128 v k*d t 128 v+d t 128 v+8<registerBits p-2
  have p1:b t 128 v*m t 128 v k≤p*p:=h
  have p2:m t 128 v k*d t 128 v≤p*p:=j
  have p3:v≤p:=f
  have p4:d t 128 v≤p:=a
  unfold registerBits
  constructor <;> apply Nat.lt_sub_of_add_lt <;> nlinarith only [p1,p2,p3,p4,Nat.zero_le p,Nat.zero_le (p*p)]

theorem bit_fee (p : ℕ) : 40*(registerBits p+1)^3≤40*193^3*(p+1)^6 := by
  have sq:1≤(p+1)^2:=Nat.one_le_pow _ _ (by omega)
  have big:registerBits p+1≤193*(p+1)^2:=by unfold registerBits;nlinarith only [sq]
  have pow_:=Nat.pow_le_pow_left big 3
  rw [mul_pow,←pow_mul] at pow_
  exact (Nat.mul_le_mul_left 40 pow_).trans_eq (by ring)

end Paper7.NormalBarrier.SparseWalshCI.Work
#print axioms Paper7.NormalBarrier.SparseWalshCI.Work.allocation_fits
#print axioms Paper7.NormalBarrier.SparseWalshCI.Work.index_fits
#print axioms Paper7.NormalBarrier.SparseWalshCI.Work.bit_fee
