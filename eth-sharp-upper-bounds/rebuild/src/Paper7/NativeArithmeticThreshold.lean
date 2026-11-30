import Paper7.NativeArithmeticRetained
import Paper7.NativeBinaryThresholdDigits
import Paper7.NativeBooleanEvaluationOutput
import Paper7.NativeBinaryCompareTemplate

/-! A complete fixed physical verifier for weight-threshold counting.
The final w fresh witness bits are ordinary Boolean input cells and
are retained while the arbitrary arithmetic weight file is evaluated. -/
set_option maxHeartbeats 1000000
namespace Paper7.NativeArithmeticFile.Threshold
open NativeBinary NativeBoolean.Evaluation WordSimulation.MultiTape Interpreter Flat FinitePrecision

def inputs (x : Fin n→Bool) (y : Fin w→Bool) : Fin (n+w)→Bool:=Fin.append x (fun i=>y i.rev)

def value (w n : ℕ) (ps : List (Instruction w)) (x : Fin n→Bool) (y : Fin w→Bool) : Word w:=
  run (base (n+w)) ps (NativeBoolean.bankWord (n+w) (inputs x y)) (count (n+w) ps.length-1)

def verifierRows (w n g : ℕ) : List Row:=program w (n+w) g++
  lessRows w (raw w (n+w) g+n) (resultCell w (n+w) g) (workspace w (n+w) g)

theorem input_list (x : Fin n→Bool) (y : Fin w→Bool) :
    List.ofFn (inputs x y)=List.ofFn x++List.ofFn (fun i=>y i.rev) := by
  rw [List.ofFn_add]
  simp [inputs]

theorem threshold_loaded (w n : ℕ) (ps : List (Instruction w)) (x : Fin n→Bool) (y : Fin w→Bool) :
    view (memory (BooleanInput.data w (n+w) ps (inputs x y))) (raw w (n+w) ps.length+n) w=
      BitStream.low w (FiniteThreshold.number y) [] := by
  let fs:=file (count (n+w) ps.length) ps
  let m:=memory (BooleanInput.data w (n+w) ps (inputs x y))
  have all_loaded : view m 0 (fs++List.ofFn x++List.ofFn (fun i=>y i.rev)).length=
      fs++List.ofFn x++List.ofFn (fun i=>y i.rev):=by
    simpa only [m,fs,BooleanInput.data,input_list,List.append_assoc] using memory_view (BooleanInput.data w (n+w) ps (inputs x y))
  have last:=(view_split m 0 (fs++List.ofFn x) (List.ofFn (fun i=>y i.rev)) all_loaded).2
  have size : fs.length=raw w (n+w) ps.length:=file_length ..
  simp only [List.length_ofFn,List.length_append,Nat.zero_add,size] at last
  rw [number_low]
  exact last

theorem original (w n : ℕ) (ps : List (Instruction w)) (x : Fin n→Bool) (y : Fin w→Bool)
    (valid : Valid (base (n+w)) ps) :
    rows 0 (memory (BooleanInput.data w (n+w) ps (inputs x y))) (verifierRows w n ps.length) (workspace w (n+w) ps.length)=
      decide (FiniteThreshold.number y<(value w n ps x y).val) := by
  let m:=memory (BooleanInput.data w (n+w) ps (inputs x y))
  let m':=rows 0 m (program w (n+w) ps.length)
  let r:=raw w (n+w) ps.length+n
  let a:=resultCell w (n+w) ps.length
  let s:=workspace w (n+w) ps.length
  have low : r+w≤bank w (n+w) ps.length:=by dsimp [r,bank];omega
  have ra : r+w≤s:=low.trans (Nat.le_add_right _ _)
  have Qpos : 0<count (n+w) ps.length:=by dsimp [count,base];omega
  have as_ : a+w≤s:=by
    dsimp [a,s,resultCell,workspace]
    have q : count (n+w) ps.length-1+1=count (n+w) ps.length:=by omega
    have e:=congrArg (fun j=>j*w) q
    nlinarith only [e]
  have threshold : view m' r w=BitStream.low w (FiniteThreshold.number y) []:=
    (below_view m m' (bank w (n+w) ps.length) r w
      (fun j hj=>program_old w (n+w) ps.length m j hj) low).trans (threshold_loaded w n ps x y)
  have state:=BooleanInput.original w (n+w) ps (inputs x y) valid
  have weight : view m' a w=BitStream.low w (value w n ps x y).val []:=state _ (by omega)
  rw [verifierRows,rows_append]
  exact less_value w r a s (FiniteThreshold.number y) (value w n ps x y).val m'
    ra as_ (FiniteThreshold.number_lt y) (ZMod.val_lt _) threshold weight

#print axioms original
end Paper7.NativeArithmeticFile.Threshold
