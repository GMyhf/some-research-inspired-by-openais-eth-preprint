import Paper7.NativeBarrierActive
import Paper7.NativeBarrierDegrees
import Paper7.NativeBarrierTable

namespace Paper7.NativeBarrierGeometry
open NativeBarrier NativeBarrierHost NativeBarrierSeats NativeNetwork
attribute [local instance] Classical.propDecidable

def reserve (h:ℕ) (large:4≤h):Ports h↪Fin (copies h) where
  toFun i:=⟨(finSumFinEquiv i).val,(finSumFinEquiv i).isLt.trans_le (by simpa only [two_mul] using capacity h large)⟩
  inj' x y eq:=by
    apply finSumFinEquiv.injective
    apply Fin.ext
    exact congrArg (fun z:Fin (copies h)=>z.val) eq

theorem seat_mass (h k:ℕ) (ex:k+1=exponent h):
    Fintype.card (NativeBarrierSeats.Seat (k+1) 64 (copies h))=mass h:=by
  simp only [NativeBarrierSeats.Seat,NativeBarrierSeats.Page,SourceSeats.Cell,SourceSeats.Word,SourceSeats.Slot,
    Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ex,mass,classes,height,packet]
  rw [two_mul,pow_add]
  ring

theorem host_mass {R:Type} [CommRing R] (h k:ℕ) (ex:k+1=exponent h) (large:4≤h)
    (γ:SourceSeats.Word (k+1) 64) (b:Ports h→Bool):
    Fintype.card (Netw γ (reserve h large) b (NativeBarrier.table R h)).E=mass h:=by
  exact (Fintype.card_congr (seating γ (reserve h large))).trans (seat_mass h k ex)

theorem class_height {R:Type} [CommRing R] (h k:ℕ) (ex:k+1=exponent h) (large:4≤h)
    (γ:SourceSeats.Word (k+1) 64) (b:Ports h→Bool) (c:SourceSeats.Cell (k+1) 64):
    Fintype.card {e:(Netw γ (reserve h large) b (NativeBarrier.table R h)).E//
      (rowWord γ (reserve h large) ((Netw γ (reserve h large) b (NativeBarrier.table R h)).left e),
       colWord γ (reserve h large) ((Netw γ (reserve h large) b (NativeBarrier.table R h)).right e))=c}=height h:=by
  rw [NativeBarrierHost.true_load,ex]
  exact Nat.mul_comm _ _

theorem degrees {R:Type} [CommRing R] (h k:ℕ) (large:4≤h)
    (γ:SourceSeats.Word (k+1) 64) (b:Ports h→Bool):
    let N:=Netw γ (reserve h large) b (NativeBarrier.table R h)
    (∀v,Fintype.card {e:N.E//N.left e=v}=1) ∧
      Fintype.card {e:N.E//N.right e=.inl ()}=2*h ∧
      (∀j,Fintype.card {e:N.E//N.right e=.inr j}=1):=by
  refine ⟨left_degree _ _ _,?_,pin_degree _ _ _⟩
  rw [main_degree]
  simp only [Ports,Fintype.card_sum,Fintype.card_fin,two_mul]

end Paper7.NativeBarrierGeometry
#print axioms Paper7.NativeBarrierGeometry.host_mass
#print axioms Paper7.NativeBarrierGeometry.class_height
#print axioms Paper7.NativeBarrierGeometry.degrees
