import Paper7.NativeBinaryMapTemplate

/-! The Pascal coefficients used in the public endpoint are computed
from actual addressed binary words. The fixed levels write a leading
one and then add two earlier words at every interior cell. -/
namespace Paper7.PermissionUniversalPascal
open NativeBinary WordSimulation.MultiTape Interpreter Flat

def addr (w C i j:ℕ):ℕ:=(i*(C+1)+j)*(w+1)
def scratch (w C S:ℕ):ℕ:=addr w C (S+1) 0
def num (i j:ℕ):ℕ:=(i+j).choose i

theorem rec (i j:ℕ):num i (j+1)+num (i+1) j=num (i+1) (j+1):=by
  simp only [num,show i+1+j=i+(j+1) by omega,show i+1+(j+1)=i+(j+1)+1 by omega,Nat.choose_succ_succ]

def one (w d:ℕ):List Row:=setCarry d true::zeroRows w (d+1)

theorem one_old (w d:ℕ) (m:ℤ→Bool) (j:ℕ) (hj:j<d):rows 0 m (one w d) j=m j:=by
  change rows 0 (writeRow 0 m (setCarry d true)) (zeroRows w (d+1)) j=_
  rw [zeroRows,map_old w _ _ _ _ _ j (by omega)]
  simp only [setCarry,gate_value];rw [if_neg (by omega)]

theorem one_value (w d:ℕ) (m:ℤ→Bool):view (rows 0 m (one w d)) d (w+1)=BitStream.low (w+1) 1 []:=by
  change view (rows 0 (writeRow 0 m (setCarry d true)) (zeroRows w (d+1))) d (w+1)=_
  rw [view,BitStream.low,zero_value];congr 1
  rw [zeroRows,map_old w _ _ (d+1) _ _ d (by omega)];simp [setCarry,gate_value]

theorem next (w C i j:ℕ):addr w C i j+(w+1)=addr w C i (j+1):=by dsimp [addr];ring

theorem before (w C i j:ℕ) (bound:j≤C):addr w C i j+(w+1)≤addr w C (i+1) 0:=by
  rw [next];dsimp [addr];apply Nat.mul_le_mul_right;nlinarith

theorem col (w C i j q:ℕ) (bound:j≤q):addr w C i j≤addr w C i q:=by
  dsimp [addr];exact Nat.mul_le_mul_right _ (Nat.add_le_add_left bound _)

theorem row (w C i j:ℕ) (hi:i≤j):addr w C i 0≤addr w C j 0:=by
  simp only [addr,Nat.add_zero];exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hi)

def step (w C i j S:ℕ):List Row:=addRows (w+1) (addr w C i (j+1)) (addr w C (i+1) j)
  (addr w C (i+1) (j+1)) (scratch w C S) false
def line (w C i S:ℕ):ℕ→List Row
  | 0=>one w (addr w C (i+1) 0)
  | j+1=>line w C i S j++step w C i j S
def start (w C:ℕ):ℕ→List Row
  | 0=>one w (addr w C 0 0)
  | j+1=>start w C j++one w (addr w C 0 (j+1))
def grid (w C S:ℕ):ℕ→List Row
  | 0=>start w C C
  | i+1=>grid w C S i++line w C i S C

theorem limits (w C i j S:ℕ) (cols:j<C) (levels:i<S):
    addr w C i (j+1)+(w+1)≤addr w C (i+1) (j+1) ∧
    addr w C (i+1) j+(w+1)≤addr w C (i+1) (j+1) ∧
    addr w C (i+1) (j+1)+(w+1)≤scratch w C S:=by
  exact ⟨(before _ _ _ _ (by omega)).trans (col _ _ _ _ _ (Nat.zero_le _)),(next ..).le,
    (before _ _ _ _ (by omega)).trans (row _ _ _ _ (by omega))⟩

theorem step_old (w C i j S:ℕ) (cols:j<C) (levels:i<S) (m:ℤ→Bool) (q:ℕ) (low:q<addr w C (i+1) (j+1)):
    rows 0 m (step w C i j S) q=m q:=by
  obtain ⟨ha,hb,hd⟩:=limits w C i j S cols levels;exact add_old _ _ _ _ _ _ _ ha hb hd _ low

theorem line_old (w C i j S:ℕ) (cols:j≤C) (levels:i<S) (m:ℤ→Bool) (q:ℕ) (low:q<addr w C (i+1) 0):
    rows 0 m (line w C i S j) q=m q:=by
  induction j with
  | zero=>exact one_old w (addr w C (i+1) 0) m q low 
  | succ j ih=>
    rw [line,rows_append,step_old w C i j S (by omega) levels _ q (low.trans_le (col _ _ _ _ _ (Nat.zero_le _)))]
    exact ih (by omega)

#print axioms one_value
#print axioms line_old
end Paper7.PermissionUniversalPascal
