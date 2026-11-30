import Paper7.NativeBinaryArithmeticCall
import Paper7.NativeBinaryCopy

/-! A complete arithmetic-gate instruction: fetch both whole predecessors
from the actual register bank, evaluate the actual opcode and literal,
and copy the result back to the designated register. -/
namespace Paper7.NativeBinary
open WordSimulation.MultiTape Interpreter Flat FinitePrecision

def leftOutput (w count d : ℕ) := selectedAt d w count
def rightBase (w count d : ℕ) := leftOutput w count d+w
def rightOutput (w count d : ℕ) := selectedAt (rightBase w count d) w count
def computeBase (w count d : ℕ) := rightOutput w count d+w
def gateOutput (w count d : ℕ) := callOutput w (computeBase w count d)

def gateRows (w count bank af bf literal flags d dest : ℕ) : List Row:=
  selectRows w count (fun i=>bank+i*w) af d++
  selectRows w count (fun i=>bank+i*w) bf (rightBase w count d)++
  callRows w (leftOutput w count d) (rightOutput w count d) literal flags (computeBase w count d)++
  copyRows w (gateOutput w count d) dest

theorem gate_workspace (w count d : ℕ) :
    d≤rightBase w count d ∧ d≤computeBase w count d ∧ d≤gateOutput w count d ∧
    leftOutput w count d+w≤computeBase w count d := by
  dsimp [rightBase,leftOutput,rightOutput,computeBase,gateOutput,callOutput,arithmeticEnd,productAt,acc,selectedAt]
  exact ⟨by nlinarith,by nlinarith,by nlinarith,by nlinarith⟩

theorem gate_old (w count bank af bf literal flags d dest : ℕ) (m : ℤ→Bool)
    (j : ℕ) (hj : j<d) (other : j<dest ∨ dest+w≤j) :
    rows 0 m (gateRows w count bank af bf literal flags d dest) j=m j := by
  obtain ⟨rb,cb,_,left⟩:=gate_workspace w count d
  rw [gateRows,rows_append,rows_append,rows_append,copy_other w _ _ j _ other]
  rw [call_old w _ _ _ _ _ _ left le_rfl j (by omega)]
  rw [select_old w count _ bf _ _ j (by omega),select_old w count _ af d m j hj]

theorem instruction_value (w count bank af bf literal flags d dest ai bi : ℕ) (m : ℤ→Bool)
    (op : Fin 4) (c x y : Word w)
    (bank_fit : bank+count*w≤d) (af_fit : af+count≤d) (bf_fit : bf+count≤d)
    (literal_fit : literal+w≤d) (flags_fit : flags+4≤d) (dest_fit : dest+w≤d)
    (ai_fit : ai<count) (bi_fit : bi<count)
    (ax : view m (bank+ai*w) w=encode w x) (by_ : view m (bank+bi*w) w=encode w y)
    (cv : view m literal w=encode w c)
    (a_field : ∀i,i<count → m (af+i:ℕ)=decide (i=ai))
    (b_field : ∀i,i<count → m (bf+i:ℕ)=decide (i=bi))
    (op_field : ∀i,i<4 → m (flags+i:ℕ)=decide (i=op.val)) :
    view (rows 0 m (gateRows w count bank af bf literal flags d dest)) dest w=encode w (opValue op c x y) := by
  obtain ⟨rb,cb,go,left⟩:=gate_workspace w count d
  have word_fit (i : ℕ) (hi : i<count) : bank+i*w+w≤d:=by nlinarith
  let m1:=rows 0 m (selectRows w count (fun i=>bank+i*w) af d)
  let m2:=rows 0 m1 (selectRows w count (fun i=>bank+i*w) bf (rightBase w count d))
  let m3:=rows 0 m2 (callRows w (leftOutput w count d) (rightOutput w count d) literal flags (computeBase w count d))
  have old1 (j : ℕ) (hj : j<d) : m1 j=m j:=select_old w count _ af d m j hj
  have old2 (j : ℕ) (hj : j<rightBase w count d) : m2 j=m1 j:=select_old w count _ bf _ m1 j hj
  have orig2 (j : ℕ) (hj : j<d) : m2 j=m j:=(old2 j (by omega)).trans (old1 j hj)
  have a1 : view m1 (leftOutput w count d) w=encode w x:=by
    have h:=select_value w count (fun i=>bank+i*w) af d ai x.val m word_fit af_fit a_field ax
    simpa only [if_pos ai_fit] using h
  have b1 : view m1 (bank+bi*w) w=encode w y:=
    (below_view m m1 d (bank+bi*w) w old1 (word_fit bi bi_fit)).trans by_
  have bf1 (i : ℕ) (hi : i<count) : m1 (bf+i:ℕ)=decide (i=bi):=
    (old1 _ (by omega)).trans (b_field i hi)
  have b2 : view m2 (rightOutput w count d) w=encode w y:=by
    have h:=select_value w count (fun i=>bank+i*w) bf (rightBase w count d) bi y.val m1
      (fun i hi=>(word_fit i hi).trans rb) (bf_fit.trans rb) bf1 b1
    simpa only [if_pos bi_fit] using h
  have a2 : view m2 (leftOutput w count d) w=encode w x:=
    (below_view m1 m2 (rightBase w count d) (leftOutput w count d) w old2 le_rfl).trans a1
  have c2 : view m2 literal w=encode w c:=(below_view m m2 d literal w orig2 literal_fit).trans cv
  have flags2 (i : ℕ) (hi : i<4) : m2 (flags+i:ℕ)=decide (i=op.val):=
    (orig2 _ (by omega)).trans (op_field i hi)
  have value : view m3 (gateOutput w count d) w=encode w (opValue op c x y):=
    call_value w _ _ literal flags _ m2 op c x y left le_rfl (literal_fit.trans cb) (flags_fit.trans cb) a2 b2 c2 flags2
  have copied : view (rows 0 m3 (copyRows w (gateOutput w count d) dest)) dest w=encode w (opValue op c x y):=
    (copy_value w _ dest m3 (Or.inr (dest_fit.trans go))).trans value
  simpa only [gateRows,rows_append,m1,m2,m3] using copied

#print axioms instruction_value
end Paper7.NativeBinary
