import Paper7.DNNFOriginalPublicClauseGeometry
import Paper7.DNNFOriginalPublicForestPrice

/-! All first- and second-pass costs, output lengths, rewinds and
physical gate execution are bounded by one fixed polynomial in the
actual file length, the widths and the actual number of mask rows. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalScanner
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode Stmt Emitter

def firstCost (L a w : ℕ):=2*a+2*w+L*(10*L+18)+4*(a+w+L)+a
def nextCost (L a w : ℕ):=(a+w+L)*(Scan.budget (Scan.cap L a w)+allowance (box L a w))+L*(7*a+30)
def totalCost (L a w : ℕ):=17*(firstCost L a w+nextCost L a w)+(a+w+L)+19

def monomial : ℕ→Fee | 0=>.fixed 1 | n+1=>.mul (monomial n) (.add .input (.fixed 1))
theorem monomial_value (n N : ℕ) : (monomial n).eval N=(N+1)^n:=by induction n with | zero=>rfl | succ n ih=>simp [monomial,Fee.eval,ih,pow_succ]

def bill : Fee:=
  let local_:=Fee.add (.add (printer false).fee (printer true).fee) (.mul (.fixed 80) (monomial 2))
  let raw:=Fee.mul .input (.add (.mul (.fixed 7) .input) (.fixed 30))
  let sorted_:=Fee.mul (.fixed (10^19)) (monomial 16)
  let whole:=Fee.add (.mul (.fixed 50) (monomial 2)) (.add (.add sorted_ (.mul .input local_)) raw)
  .add (.add (.mul (.fixed 17) whole) .input) (.fixed 19)

theorem box_sum (L a w : ℕ) : L+a+w≤box L a w:=Nat.le_add_right (L+a+w) (2^w+1) |>.trans (le_of_eq (Nat.add_assoc ..).symm)

theorem bill_covers (L a w : ℕ):totalCost L a w≤bill.eval (box L a w):=by
  let N:=box L a w
  obtain ⟨hl,ha,hw,_⟩:=box_limits L a w
  change L≤N at hl;change a≤N at ha;change w≤N at hw
  have sum_: L+a+w≤N:=box_sum L a w
  have shifted : a+w+L≤N:=by omega
  have former : firstCost L a w≤50*(N+1)^2:=by
    have raw:=Nat.mul_le_mul hl (show 10*L+18≤10*N+18 from by omega)
    have coarse : firstCost L a w≤2*N+2*N+N*(10*N+18)+4*N+N:=by unfold firstCost;omega
    apply coarse.trans;ring_nf;omega
  have low : (a+w+L)*Scan.budget (Scan.cap L a w)≤Scan.actualTime L a w:=by unfold Scan.actualTime;omega
  have sorted_ : (a+w+L)*Scan.budget (Scan.cap L a w)≤10^19*(N+1)^16:=
    low.trans ((Scan.closed_price L a w).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right sum_ 1) 16)))
  have generated : (a+w+L)*allowance N≤N*((printer false).fee.eval N+(printer true).fee.eval N+80*(N+1)^2):=by
    apply (Nat.mul_le_mul_right (allowance N) shifted).trans
    simp only [allowance,pow_two,Nat.mul_assoc];exact le_rfl
  have raw:=Nat.mul_le_mul hl (show 7*a+30≤7*N+30 from by omega)
  have others : nextCost L a w≤(10^19*(N+1)^16+N*((printer false).fee.eval N+(printer true).fee.eval N+80*(N+1)^2))+N*(7*N+30):=by
    unfold nextCost;rw [Nat.mul_add];exact Nat.add_le_add (Nat.add_le_add sorted_ generated) raw
  change 17*(firstCost L a w+nextCost L a w)+(a+w+L)+19≤bill.eval N
  simp only [bill,Fee.eval,monomial_value]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 17 (Nat.add_le_add former others)) shifted) 19

theorem uniform_cost : ∃C d : ℕ,∀L a w,totalCost L a w≤C*(box L a w+1)^d:=by
  obtain ⟨C,d,bound⟩:=bill.polynomial
  exact ⟨C,d,fun L a w=>(bill_covers L a w).trans (bound _)⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalScanner
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalScanner.uniform_cost
