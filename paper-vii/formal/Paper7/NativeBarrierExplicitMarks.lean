import Paper7.NativeBarrierNumbering
import Paper7.NativeBarrierPopulation

/-! Closed radix addresses of the two distinguished slots. Every
switch has its own packet, and no choice of a finite enumeration is
needed to recognize either special slot in the serialized graph. -/
namespace Paper7.NativeBarrierCode
open SourceSeats (Word)
open NativeBarrierSeats
open scoped BigOperators

def gamma (a:ℕ):Word a 64:=fun _=>1
def repunit (a:ℕ):ℕ:=(64^a-1)/63

theorem repunit_sum (a:ℕ):63*(∑i:Fin a,(64:ℕ)^i.val)+1=64^a:=by
  induction a with
  | zero=>simp
  | succ a ih=>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc,Fin.val_last]
    rw [pow_succ]
    nlinarith

theorem uniform_code (a:ℕ):(word a 64 (gamma a)).val=repunit a:=by
  change (∑i:Fin a,(gamma a i).val*64^i.val)=repunit a
  simp only [gamma,Fin.val_one,one_mul]
  have h:=repunit_sum a
  unfold repunit
  omega

def base (a b:ℕ):ℕ:=2^a*(b*(repunit a+64^a*repunit a))

theorem marked_code {I:Type} {k b:ℕ} (copies:I↪Fin b) (i:I) (s:Bool):
    (seat (k+1) 64 b (marked (gamma (k+1)) copies (i,s))).val=
      base (k+1) b+2^(k+1)*(copies i).val+s.toNat:=by
  rw [seat_code,packet_code,cell_code]
  change s.toNat+2^(k+1)*((copies i).val+b*((word (k+1) 64 (gamma (k+1))).val+
    64^(k+1)*(word (k+1) 64 (gamma (k+1))).val))=_
  rw [uniform_code]
  unfold base
  ring

theorem reserve_code {h k:ℕ} (large:4≤h) (i:NativeBarrier.Ports h) (s:Bool):
    (seat (k+1) 64 (NativeBarrierGeometry.copies h)
      (marked (gamma (k+1)) (NativeBarrierGeometry.reserve h large) (i,s))).val=
      base (k+1) (NativeBarrierGeometry.copies h)+2^(k+1)*(finSumFinEquiv i).val+s.toNat:=
  marked_code (NativeBarrierGeometry.reserve h large) i s

end Paper7.NativeBarrierCode
#print axioms Paper7.NativeBarrierCode.reserve_code
