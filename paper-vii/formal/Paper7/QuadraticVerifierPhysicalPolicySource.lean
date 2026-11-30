import Paper7.QuadraticVerifierPhysicalGateDispatch
import Paper7.QuadraticVerifierPhysicalPolicyKernel

namespace Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open SharedCircuit TruthCNF CircuitEncoding NativeBinary CircuitLanguages CircuitLanguages.Preparation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter

def bare (p : Program (Gate (Fin w)) g) (o : Fin g):Source w g:=⟨p,o,fun _=>false⟩
def marked (p : Program (Gate (Fin w)) g) (o : Fin g):Source w g:=⟨p,o,SelectedPolicy.cut p⟩
theorem empty (g : ℕ):SelectedIndex.count (fun _ : Fin g=>false)=0:=by simp [SelectedIndex.count,SelectedIndex.chosen]
theorem bare_spelling (p : Program (Gate (Fin w)) g) (o : Fin g):(bare p o).spelling=Code.write (circuit p o):=by
  change Code.write _++fields _ _ (SelectedIndex.count (fun _ : Fin g=>false))=_;rw [empty];exact List.append_nil _
theorem marked_spelling (p : Program (Gate (Fin w)) g) (o : Fin g):
    (marked p o).spelling=Code.write (circuit p o)++fields (Code.width w g) (name (SelectedPolicy.cut p)) (SelectedIndex.count (SelectedPolicy.cut p)):=rfl

theorem head_table (p : Program (Gate (Fin w)) g) (o : Fin g) (m : ℤ→Bool) (x : ℕ)
    (raw:view m x (Code.write (circuit p o)).length=Code.write (circuit p o)):
    view m (x+header w g) (g*(6+2*Code.width w g))=Code.block (Code.width w g) (table p (fun _=>none)):=by
  let B:=Code.width w g;let h:=Fields.unary B++(Code.field B w++Code.field B g)
  let code:=Code.block B (table p (fun _=>none));let dst:=Code.field B (w+o.val)
  have sp:Code.write (circuit p o)=h++(code++dst):=by simp only [Code.write,circuit,h,code,dst,Code.address,Fields.unary,List.append_assoc,B]
  have l:h.length=header w g:=by simp [h,Fields.unary,Code.field_length,header,B];omega
  rw [sp] at raw;obtain ⟨_,tail_⟩:=view_split m x h _ raw;rw [l] at tail_
  have block_:=(view_split m (x+header w g) code dst tail_).1;simpa only [code,Code.block_length] using block_

def src (W : Term k):=plus1 W
def address (W B : Term k):=(src W).plus (((.constant 3:Term k).times B).plus (.constant 1))
def sizeOf (N W : Term k):=N.minus (src W)
theorem raw_layout (N W G B : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (p : Program (Gate (Fin w)) g) (o : Fin g)
    (N_:N.eval v=(bare p o).prefix_) (named_:(bare p o).Named (W.eval v) (G.eval v) 0 (B.eval v))
    (original:(bare p o).Original m):
    let xs:=Code.write (circuit p o);let b:=B.eval v;let a:=(address W B).eval v;let n:=N.eval v
    (sizeOf N W).eval v=xs.length ∧ (src W).eval v+xs.length=n ∧ w+g≤n ∧
    a+g*(6+2*b)≤n ∧ b≤n ∧ view m ((src W).eval v) xs.length=xs ∧ view m a (g*(6+2*b))=Code.block b (table p (fun _=>none)):=by
  obtain ⟨wi,gs,_,bits⟩:=named_;let xs:=Code.write (circuit p o);let b:=Code.width w g
  have s:(src W).eval v=w+1:=by change W.eval v+1=w+1;rw [wi]
  have a:(address W B).eval v=w+1+header w g:=by change (src W).eval v+(((.constant 3:Term k).times B).eval v+1)=_;rw [s,Term.times_value,bits];rfl
  have length_:xs.length=g*(6+2*b)+4*b+1:=Code.size (circuit p o)
  have total:N.eval v=w+1+xs.length:=by rw [N_];change (listedFile (bare p o)).length=_;rw [listed_length,bare_spelling]
  have gfit:g≤g*(6+2*b):=Nat.le_mul_of_pos_right _ (by omega)
  have raw:=listed_bits (bare p o) m original;rw [bare_spelling] at raw
  have table_:=head_table p o m (w+1) raw
  dsimp only;rw [a,bits,s]
  refine ⟨?_,total.symm,by omega,?_,by change b≤N.eval v;omega,raw,table_⟩
  · change N.eval v-(src W).eval v=xs.length;rw [s,total];omega
  · change w+1+(3*b+1)+g*(6+2*b)≤N.eval v;omega

end Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy.raw_layout

