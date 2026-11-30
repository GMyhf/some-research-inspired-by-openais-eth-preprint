import Paper7.NativeArithmeticTransposeMachine
import Paper7.WordMultiTapeUnaryProgram

/-! Five selected tapes carry three measured parameter heads, the
original Boolean input, and the rectangular matrix. A spare ninth
track marks the matrix origin for the eventual physical rewind. -/
namespace Paper7.NativeArithmeticFile.Handoff
open WordSimulation WordSimulation.MultiTape Streaming

abbrev Letter:=Fin 9→Bool
def group (f : Fin 3→α) (x y : α) : Fin 5→α:=Fin.lastCases y (Fin.lastCases x f)
def slot (i : Fin 3) : Fin 5:=i.castSucc.castSucc
@[simp] theorem group_param (f : Fin 3→α) (x y : α) (i : Fin 3) : group f x y (slot i)=f i:=by simp [group,slot]
@[simp] theorem group_x (f : Fin 3→α) (x y : α) : group f x y 3=x:=rfl
@[simp] theorem group_y (f : Fin 3→α) (x y : α) : group f x y 4=y:=rfl

def rangeBit (lo hi : ℕ) (z : ℤ) : Bool:=decide ((lo:ℤ)≤z ∧ z<(hi:ℤ))
def parameter (marked : Bool) (lo hi : ℕ) (z : ℤ) (h : Fin 9) : Bool:=
  if h.val<7 then marked && decide (z=0) else if h=7 then rangeBit lo hi z else false
def bitTape (m : List Bool) (z : ℤ) (h : Fin 9) : Bool:=if h=0 then sym false m z else false
def matrixTape (m : List Bool) (z : ℤ) (h : Fin 9) : Bool:=
  if h=0 then sym false m z else if h=8 then decide (z=0) else false
def writeBit (old : Letter) (v : Bool) (h : Fin 9) : Bool:=if h=0 then v else old h
def writeFlag (old : Letter) (h : Fin 9) : Bool:=if h=7 then true else old h
def strip (old : Letter) (h : Fin 9) : Bool:=if h.val<7 then false else old h

theorem parameter_origin (lo hi : ℕ) (z : ℤ) : parameter true lo hi z 0=decide (z=0):=by simp [parameter]
theorem param_initial (n : ℕ) (z : ℤ) (h : Fin 9) :
    parameter true n n z h=decide (h.val<7 ∧ z=0):=by
  unfold parameter rangeBit
  by_cases low:h.val<7 <;> by_cases top:h=7 <;> simp [low,top]
theorem param_final (n : ℕ) (z : ℤ) (h : Fin 9) :
    parameter false 0 n z h=if h=7 then UnaryLoader.bit n z else false:=by
  by_cases k:h=7
  · subst h;simp [parameter,rangeBit,UnaryLoader.bit]
  · simp [parameter,k]

theorem extend_interval (left hi : ℕ) (pos : 0<left) (bounded : left≤hi) (z : ℤ) (h : Fin 9) :
    (if z=((left-1:ℕ):ℤ) then writeFlag (parameter true left hi z) h else parameter true left hi z h)
      =parameter true (left-1) hi z h:=by
  by_cases at_:z=((left-1:ℕ):ℤ)
  · rw [if_pos at_]
    by_cases flag:h=7
    · subst h;simp [writeFlag,parameter,rangeBit,at_];omega
    · simp [writeFlag,parameter,flag]
  · rw [if_neg at_]
    by_cases flag:h=7
    · subst h
      have pred : ((left-1:ℕ):ℤ)=(left:ℤ)-1:=by omega
      have lower : (left:ℤ)≤z ↔ ((left-1:ℕ):ℤ)≤z:=by omega
      simp [parameter,rangeBit,lower]
    · simp [parameter,flag]

theorem discard_origin (hi : ℕ) (z : ℤ) (h : Fin 9) :
    (if z=0 then strip (parameter true 0 hi z) h else parameter true 0 hi z h)=parameter false 0 hi z h:=by
  by_cases at_:z=0 <;> by_cases low:h.val<7 <;> simp [at_,low,strip,parameter]

theorem matrix_bit (fs : List Bool) (b : Bool) (z : ℤ) (h : Fin 9) :
    (if z=(fs.length:ℤ) then writeBit (matrixTape fs z) b h else matrixTape fs z h)=matrixTape (fs++[b]) z h:=by
  by_cases low:h=0 <;> by_cases at_:z=(fs.length:ℤ) <;> simp [low,at_,writeBit,matrixTape,sym_snoc]

theorem stepBit (m : List Bool) (j : ℕ) (inRange : j<m.length) : sym false m j=m[j]:=by
  simp [sym,List.getElem?_eq_getElem inRange]

end Paper7.NativeArithmeticFile.Handoff
#print axioms Paper7.NativeArithmeticFile.Handoff.extend_interval
#print axioms Paper7.NativeArithmeticFile.Handoff.matrix_bit
