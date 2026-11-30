import Paper7.NormalBarrierSparseWalshCIOpcodeMachine
import Paper7.NormalBarrierSparseWalshCIPointer
import Paper7.NormalBarrierSparseWalshCIAccumulator
import Paper7.NormalBarrierSparseWalshCIButterflyWidth

/-! Uniform cost for bounded integer primitives and binary address
access. A scalar signed operation uses at most two Boolean ALU blocks
and copies their sign and magnitude. The fee also pays for reading
and writing the complete local words, including the address. -/
namespace Paper7.NormalBarrier.SparseWalshCI.BitCost
open QuadraticVerifier Work OpcodeMachine Condenser Parameters WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

def tariff (W : ℕ) := 100*(overhead.eval (3*(2*W+4)+1)+40*(2*W+5)^3+1)

theorem raw_fee (op : BitRows.Op) (x y W : ℕ) (xp : x<2^W) (yp : y<2^W) :
    let n:=Register.width x y
    (BitRows.code op n).length≤20*(2*W+5)^2 ∧
    (RawFamily.totalFee (family op)).eval (3*n+1)≤overhead.eval (3*(2*W+4)+1) := by
  have w:=Register.width_cap x y W xp yp
  have dim_:Register.width x y+1≤2*W+5:=by omega
  exact ⟨(BitRows.fee op _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left dim_ 2)),
    (in_overhead op _).trans (fee_mono overhead (by omega))⟩

theorem alu_time (op : BitRows.Op) (x y W : ℕ) (xp : x<2^W) (yp : y<2^W) :
    let n:=Register.width x y
    let f:=OpcodeMachine.raw n x y
    ∃t,t≤tariff W ∧
      let R:=WordSimulation.MultiTape.run (RawFamily.machine (family op) (by decide)) (RawFamily.boot (family op) (by decide) f) t
      (∀z,R.tape (RawFamily.memory (family op)) z 0=rows 0 (NativeBinary.memory (PermissionDivisionMachine.data_ n x y)) (BitRows.code op n) z) ∧
      (RawFamily.machine (family op) (by decide)).table.get (WordSimulation.MultiTape.code (WordSimulation.MultiTape.read R))=none := by
  obtain ⟨t,price,mem,stop⟩:=physical op (Register.width x y) x y
  have cap:=Register.width_cap x y W xp yp
  have smaller:3*Register.width x y+1≤3*(2*W+4)+1:=by omega
  have fixed:=price.trans (fee_mono overhead smaller)
  exact ⟨t,fixed.trans (by unfold tariff;omega),mem,stop⟩

theorem tariff_polynomial : ∃K a:ℕ,∀p,tariff (registerBits p)≤K*(p+1)^a := by
  obtain ⟨c,d,safe⟩:=overhead.polynomial
  refine ⟨100*(c*2000^d+40*400^3+1),2*d+6,?_⟩
  intro p
  let P:=p+1
  let W:=registerBits p
  have one:1≤P^2:=Nat.one_le_pow _ _ (by dsimp [P];omega)
  have Wsmall:W+1≤193*P^2:=by dsimp [W,registerBits,P] at *;nlinarith only [one]
  have iw:3*(2*W+4)+1+1≤2000*P^2:=by omega
  have bits:2*W+5≤400*P^2:=by omega
  have pow1:=Nat.pow_le_pow_left iw d;rw [mul_pow,←pow_mul] at pow1
  have pow2:=Nat.pow_le_pow_left bits 3;rw [mul_pow,←pow_mul] at pow2
  have u:= (safe (3*(2*W+4)+1)).trans (Nat.mul_le_mul_left c pow1)
  have tol:P^(2*d)≤P^(2*d+6):=Nat.pow_le_pow_right (by dsimp [P];omega) (by omega)
  have tol2:P^6≤P^(2*d+6):=Nat.pow_le_pow_right (by dsimp [P];omega) (by omega)
  have tol3:1≤P^(2*d+6):=Nat.one_le_pow _ _ (by dsimp [P];omega)
  have a:=Nat.mul_le_mul_left (c*2000^d) tol
  have v:=Nat.mul_le_mul_left (40*400^3) tol2
  change tariff W≤100*(c*2000^d+40*400^3+1)*P^(2*d+6)
  unfold tariff
  have U:=u.trans ((Nat.mul_assoc c (2000^d) (P^(2*d))).symm.le.trans a)
  have V:40*(2*W+5)^3≤40*400^3*P^(2*d+6):= (Nat.mul_le_mul_left 40 pow2).trans ((Nat.mul_assoc 40 (400^3) (P^6)).symm.le.trans v)
  exact (Nat.mul_le_mul_left 100 (Nat.add_le_add (Nat.add_le_add U V) tol3)).trans_eq (by ring)

theorem data_envelope (t v g k : ℕ) (kp : 0<k) (kc : k≤2^v) :
    let d_:=d t 128 v
    let B:=m t 128 v k*d_
    let W:=registerBits (shape t v g)
    (4*(q t 128 v)*2^(v+v)<2^(W-2)) ∧ 2^(B+v)<2^(W-2) ∧ 2*2^B<2^(W-2) := by
  let D:=d t 128 v
  let B:=m t 128 v k*D
  let W:=registerBits (shape t v g)
  have cap:2*v+B+D+8<W-2:=(index_fits t v g k kp kc).2
  have e1:2+D+(v+v)<W-2:=by omega
  have e2:B+v<W-2:=by omega
  have e3:1+B<W-2:=by omega
  have first_:4*(q t 128 v)*2^(v+v)=2^(2+D+(v+v)):=by simp only [q,D,pow_add];ring
  have third_:2*2^B=2^(1+B):=by rw [pow_add,pow_one]
  change 4*q t 128 v*2^(v+v)<2^(W-2) ∧ 2^(B+v)<2^(W-2) ∧ 2*2^B<2^(W-2)
  rw [first_,third_]
  exact ⟨Nat.pow_lt_pow_right (by decide : 1<2) e1,Nat.pow_lt_pow_right (by decide : 1<2) e2,Nat.pow_lt_pow_right (by decide : 1<2) e3⟩

end Paper7.NormalBarrier.SparseWalshCI.BitCost
#print axioms Paper7.NormalBarrier.SparseWalshCI.BitCost.tariff_polynomial
#print axioms Paper7.NormalBarrier.SparseWalshCI.BitCost.data_envelope
#print axioms Paper7.NormalBarrier.SparseWalshCI.BitCost.alu_time
