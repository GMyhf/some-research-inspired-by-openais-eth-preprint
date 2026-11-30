import Paper7.CircuitOracleThinExamplesSquare
import Paper7.CircuitOracleThinExamplesRoot
import Paper7.CircuitOracleThinExamplesSubpower

/-! Both of the specified C6b width functions have concrete ordinary
binary-input computers. Charges include decoding the actual numeral,
all counter visits, numeral generation and final head normalization. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.ExampleWidth
open Preparation ReductionLanguages CountBank WordSimulation.MultiTape
open Stage.Thin.Examples

theorem width_poly:PolyBound Fields.width:=(PolyBound.identity.add (PolyBound.constant 1)).dominated
  (fun n=>Nat.add_le_add_right (Nat.log2_le_self n) 1)
theorem height_poly:PolyBound height:=width_poly.comp (PolyBound.identity.add (PolyBound.constant 1))
theorem root_poly:PolyBound root:=height_poly.dominated (fun n=>RootMachine.at_most 1 (height n))
theorem pow_cap (n : ℕ):2^height n≤2*(n+1):=by
  change 2^((n+1).log2+1)≤_
  rw [pow_succ,Nat.log2_eq_log_two,Nat.mul_comm]
  exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
theorem exp_poly:PolyBound exponential:=((PolyBound.constant 2).mul (PolyBound.identity.add (PolyBound.constant 1))).dominated
  (fun n=>(Nat.pow_le_pow_right (by decide : 0<2) (RootMachine.at_most 1 (height n))).trans (pow_cap n))
theorem log_poly:PolyBound Nat.log2:=PolyBound.identity.dominated Nat.log2_le_self
theorem next_log_poly:PolyBound (fun n:ℕ=>(n+1).log2):=log_poly.comp (PolyBound.identity.add (PolyBound.constant 1))
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
theorem height_time:PolyBound fee:=by
  unfold fee readFee measureFee DynamicHeader.measureFee
  repeat' first | exact next_log_poly | exact log_poly | exact height_poly | exact width_poly | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul
theorem square_time:PolyBound squareTime:=by
  have p : PolyBound BinaryLength.price:=BinaryLength.polynomial.dominated (fun n=>by unfold BinaryLength.full BinaryLength.time;omega)
  have sq : PolyBound (fun n=>(height n)^2):=height_poly.pow 2
  have work:PolyBound (fun n=>PowerCounter.clock (height n) 2):=by
    simp only [PowerCounter.clock,PowerCounter.charge]
    repeat' first | exact next_log_poly | exact log_poly | exact height_poly | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul
  unfold squareTime squareFee
  repeat' first | exact next_log_poly | exact log_poly | exact height_time | exact height_poly | exact work | exact p.comp sq | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul
theorem exponential_time:PolyBound exponentialTime:=by
  have charge_:= (RootMachine.polynomial 1).comp height_poly
  unfold exponentialTime rootFee
  repeat' first | exact next_log_poly | exact log_poly | exact height_time | exact height_poly | exact root_poly | exact charge_ | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul

def program {w T : ℕ→ℕ} (P : Piece 13) (wt : PolyBound w) (pt : PolyBound T)
    (emit : ∀n,∃d,Runs P (BinaryLength.natInput n) (fun _=>false) Data.empty d (T n) ∧
      d.word=BinaryLength.digits (w n)):WidthMachine.Computes w where
  device:=warm P
  out:=port 13
  price n:=T n+Fields.width (w n)+4
  polynomial:=(pt.add (width_poly.comp wt)).add (PolyBound.constant 4)
  writes n:=by
    obtain ⟨d,path,word⟩:=emit n
    obtain ⟨u,hu,stop,home,file_⟩:=warmed path
    rw [word] at hu file_
    change u≤T n+(CircuitEncoding.Code.field (Fields.width (w n)) (w n)).length+4 at hu
    rw [CircuitEncoding.Code.field_length] at hu
    exact ⟨u,hu,stop,home,file_⟩

def squareMachine:WidthMachine.Computes square:=program squarePiece (height_poly.pow 2) square_time
  (fun n=>squarePrint n _)
def exponentialMachine:WidthMachine.Computes exponential:=program exponentialPiece exp_poly exponential_time
  (fun n=>exponentialPrint n _)

end Paper7.CircuitLanguages.Relativized.Counter.ExampleWidth
#print axioms Paper7.CircuitLanguages.Relativized.Counter.ExampleWidth.squareMachine
#print axioms Paper7.CircuitLanguages.Relativized.Counter.ExampleWidth.exponentialMachine


