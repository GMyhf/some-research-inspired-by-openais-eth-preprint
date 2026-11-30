import Paper7.NativeArithmeticFields
import Paper7.NativeBinaryGateExecution

/-! Interpret every instruction of an arbitrary valid arithmetic file.
The evaluator's row program depends on dimensions and positions only;
all instructions and their real predecessor/literal fields remain data. -/
set_option maxHeartbeats 1000000

namespace Paper7.NativeArithmeticFile
open NativeBinary WordSimulation.MultiTape Interpreter Flat FinitePrecision

def codeRows (w count bank workspace : ℕ) : ℕ→ℕ→ℕ→List Row
  | 0,_,_=>[]
  | n+1,pos,base=>
    gateRows w count bank (pos+4) (pos+4+count) (pos+4+2*count) pos workspace (bank+base*w)++
    codeRows w count bank workspace n (pos+span w count) (base+1)

def StateAt (w bank base : ℕ) (m : ℤ→Bool) (s : ℕ→Word w) :=
  ∀i,i<base → view m (bank+i*w) w=encode w (s i)

theorem executes (w count bank workspace base pos : ℕ) (ps : List (Instruction w))
    (m : ℤ→Bool) (s : ℕ→Word w)
    (valid : Valid base ps) (size : base+ps.length≤count)
    (file_fit : pos+ps.length*span w count≤bank) (bank_fit : bank+count*w≤workspace)
    (loaded : view m pos (file count ps).length=file count ps) (state : StateAt w bank base m s) :
    StateAt w bank (base+ps.length)
      (Interpreter.rows 0 m (codeRows w count bank workspace ps.length pos base)) (run base ps s) := by
  induction ps generalizing base pos m s with
  | nil=>simpa only [List.length_nil,Nat.add_zero,codeRows,Interpreter.rows,run] using state
  | cons p ps ih=>
    obtain ⟨ha,hb,valid_tail⟩:=valid
    have smaller : base<count:=by simp only [List.length_cons] at size;omega
    have file_next : pos+span w count+ps.length*span w count≤bank:=by
      simp only [List.length_cons] at file_fit
      nlinarith
    have header_end : pos+span w count≤bank:=by nlinarith
    have bank_low : bank≤workspace:=by nlinarith
    have af_fit : pos+4+count≤workspace:=by dsimp [span] at header_end;nlinarith
    have bf_fit : pos+4+count+count≤workspace:=by dsimp [span] at header_end;nlinarith
    have c_fit : pos+4+2*count+w≤workspace:=by dsimp [span] at header_end;nlinarith
    have flags_fit : pos+4≤workspace:=by dsimp [span] at header_end;nlinarith
    have dest_fit : bank+base*w+w≤workspace:=by nlinarith
    obtain ⟨head_,tail_⟩:=file_head count pos p ps m loaded
    obtain ⟨op_field,a_field,b_field,cv⟩:=record_fields count pos p m head_
    let rs:=gateRows w count bank (pos+4) (pos+4+count) (pos+4+2*count) pos workspace (bank+base*w)
    let m':=Interpreter.rows 0 m rs
    let s':=Function.update s base (p.value s)
    have value : view m' (bank+base*w) w=encode w (p.value s):=
      instruction_value w count bank (pos+4) (pos+4+count) (pos+4+2*count) pos workspace (bank+base*w)
        p.first p.second m p.kind p.literal (s p.first) (s p.second)
        bank_fit af_fit bf_fit c_fit flags_fit dest_fit (ha.trans smaller) (hb.trans smaller)
        (state p.first ha) (state p.second hb) cv a_field b_field op_field
    have keep_file (j : ℕ) (hj : j<bank) : m' j=m j:=
      gate_old w count bank (pos+4) (pos+4+count) (pos+4+2*count) pos workspace (bank+base*w)
        m j (hj.trans_le bank_low) (Or.inl (by nlinarith))
    have next_file : view m' (pos+span w count) (file count ps).length=file count ps:=
      (below_view m m' bank (pos+span w count) (file count ps).length keep_file
        (by rw [file_length];exact file_next)).trans tail_
    have next_state : StateAt w bank (base+1) m' s':=by
      intro i hi
      by_cases now : i=base
      · subst i
        simpa only [s',Function.update_self] using value
      · have past : i<base:=by omega
        have old_word : view m' (bank+i*w) w=view m (bank+i*w) w:=by
          apply view_congr
          intro j hj
          apply gate_old w count bank (pos+4) (pos+4+count) (pos+4+2*count) pos workspace (bank+base*w) m (bank+i*w+j)
          · have order:=Nat.mul_le_mul_right w (show i+1≤count by omega)
            nlinarith only [order,bank_fit,hj]
          · have order:=Nat.mul_le_mul_right w (show i+1≤base by omega)
            exact Or.inl (by nlinarith only [order,hj])
        rw [show s' i=s i by simp [s',Function.update_of_ne now]]
        exact old_word.trans (state i past)
    have rest:=ih (base+1) (pos+span w count) m' s' valid_tail
      (by simp only [List.length_cons] at size;omega) file_next next_file next_state
    intro i hi
    have h:=rest i (by simp only [List.length_cons] at hi;omega)
    simpa only [List.length_cons,codeRows,rows_append,run,m',s',rs] using h

#print axioms executes
end Paper7.NativeArithmeticFile
