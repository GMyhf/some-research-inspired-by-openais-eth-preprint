import Paper7.NativeArithmeticTransposeWriter
import Paper7.WordMultiTapeCounterFoldCost

/-! On the replay pass each physical tick advances the left or right
source head. A real terminator prints an entire row, clears both
operand heads, and advances the absolute destination once. -/
namespace Paper7.NativeArithmeticFile.Transpose
open WordSimulation WordSimulation.MultiTape CounterCode Stmt Emitter NativeBoolean

def resetRow : List Change:=[.clear .left,.clear .right,.clear .operand,.add .cursor 1]
def emitAndAdvance (f : Form) : Stmt Bool registers:=.seq (emitRow f) (outer (updates resetRow))
def generate : Symbol→Stmt Bool registers
  | .tick=>.cond (key .first) (.cond (key .second)
      (.cond (key .operand) (outer (updates [.add .left 1])) (outer (updates [.add .right 1]))) .skip) .skip
  | .divider=>.cond (key .first) (.cond (key .second) (outer (updates [.add .operand 1]))
      (outer (updates [.clear .second]))) (outer (updates [.clear .first]))
  | .literal b=>emitAndAdvance (.literal b)
  | .finish k=>emitAndAdvance (.binary k)
  | .blank=>.skip

def state (B w G i x y f s a : ℕ) : Regs:=⟨B+G,w,B+i,x,y,B,G,f,s,a⟩
def priceList (N : ℕ):=forms.map (fun f=>(render f).fee.eval N)
def budget (N : ℕ):=(priceList N).sum+6*N+24
theorem budget_large (N : ℕ) : 6*N+24≤budget N:=by unfold budget;omega
theorem printed_bound (f : Form) (N : ℕ) : (render f).fee.eval N≤(priceList N).sum:=by
  have mem : f∈forms:=by cases f with | literal b=>cases b <;> decide | binary k=>cases k <;> decide
  exact List.single_le_sum (fun n _=>Nat.zero_le n) _ (List.mem_map_of_mem mem)

theorem enough (B w G i x y f s a N : ℕ) (q : B+G≤N) (width : w≤N) (c : B+i≤N) (left : x≤N) (right : y≤N) :
    ∀j,args (state B w G i x y f s a) j≤N:=by
  intro j;fin_cases j <;> first | exact q | exact width | exact c | exact left | exact right

theorem terminated (symbol : Symbol) (form : Form) (matches_ : generate symbol=emitAndAdvance form)
    (B w G i x y a N : ℕ) (os : List Bool)
    (q : B+G≤N) (wid : w≤N) (c : B+i≤N) (l : x≤N) (h : y≤N) (flag : a≤1) :
    Fold.Bounded generate (budget N) (bank (state B w G i x y 0 0 a) os) [symbol]
      (bank (state B w G (i+1) 0 0 0 0 0)
        (os++(fromRelative w (B+i) (form.op x y)).bits (B+G))):=by
  let r:=state B w G i x y 0 0 a
  let dst:=os++(fromRelative w (B+i) (form.op x y)).bits (B+G)
  obtain ⟨t,ht,work⟩:=write_row form r os N (enough _ _ _ _ _ _ _ _ _ _ q wid c l h)
  change Does (emitRow form) (bank r os) t (bank r dst) at work
  have finish:=outside_run (update_run resetRow r dst)
  have next : after r resetRow=state B w G (i+1) 0 0 0 0 0:=by
    simp [resetRow,after,Change.act,Key.get,Key.put,r,state,Nat.add_assoc]
  rw [next] at finish
  have size : fee r resetRow=2*x+2*y+2*a+6:=by simp [fee,resetRow,Change.steps,Change.act,Key.get,Key.put,r,state];omega
  have bounded:=printed_bound form N
  have row : Does (generate symbol) (bank r os) (t+fee r resetRow) (bank (state B w G (i+1) 0 0 0 0 0) dst):=by
    rw [matches_];exact Does.seq work finish
  apply Fold.single_pass row
  rw [size];unfold budget;omega

end Paper7.NativeArithmeticFile.Transpose
#print axioms Paper7.NativeArithmeticFile.Transpose.terminated
