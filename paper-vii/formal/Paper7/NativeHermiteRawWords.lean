import Paper7.NativeHermiteNodalBound
import Paper7.NativeMonicHornerFile

namespace Paper7.NativeHermiteMachine
open NativeBinary FinitePrecision WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter

def image (Q H:ℕ) (x:ℕ→ℤ) (n:ℕ→ℕ) (j:ℕ):ℤ:=
  if j=0 then 0 else if j=1 then 1 else if j<2+Q then x (j-2)
  else if j<space Q H then let t:=j-(2+Q);if t%H<n (t/H) then 1 else 0 else 0

theorem image_source (Q H:ℕ) (x:ℕ→ℤ) (n:ℕ→ℕ) (fit:∀q<Q,n q≤H):
    Source (image Q H x n) Q H x n:=by
  refine ⟨rfl,?_,?_,?_,fit⟩
  · simp [image]
  · intro i hi;simp only [image,show 2+i≠0 by omega,show 2+i≠1 by omega,if_false,if_pos (show 2+i<2+Q by omega)]
    rw [show 2+i-2=i by omega]
  · intro q hq r hr;let j:=2+Q+q*H+r
    have p:0<H:=by omega
    have diff:j-(2+Q)=q*H+r:=by unfold j;omega
    have mod_:(q*H+r)%H=r:=by rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hr]
    have div_:(q*H+r)/H=q:=by rw [Nat.mul_comm q H,Nat.mul_add_div p,Nat.div_eq_of_lt hr,Nat.add_zero]
    change image Q H x n j=_
    rw [image,if_neg (by unfold j;omega),if_neg (by unfold j;omega),if_neg (by unfold j;omega),
      if_pos (flag_inside Q H q r hq hr),diff];dsimp only;rw [mod_,div_]

theorem image_zero (Q H:ℕ) (x:ℕ→ℤ) (n:ℕ→ℕ) (j:ℕ) (high:space Q H≤j):image Q H x n j=0:=by
  change 2+Q+Q*H≤j at high
  simp only [image,space,if_neg (show j≠0 by omega),if_neg (show j≠1 by omega),if_neg (show ¬j<2+Q by omega),if_neg (not_lt.mpr high)]

def words (w Q H:ℕ) (x:ℕ→ℤ) (n:ℕ→ℕ):List Bool:=NativeMonicHorner.dataFile w (space Q H) (image Q H x n)

theorem word_bank (w Q H B:ℕ) (x:ℕ→ℤ) (n:ℕ→ℕ):
    State w B (memory (words w Q H x n)) (image Q H x n):=by
  let S:=space Q H;let s:=image Q H x n;let xs:=words w Q H x n
  have length_:xs.length=S*w:=NativeMonicHorner.dataFile_length .. 
  intro j _
  by_cases src:j<S
  · have one:=NativeMoment.blocks_field w S 0 j (fun i=>encode w (s i:Word w)) (fun _=>encode_length _) (memory xs) src
    change view _ _ _=_
    apply (show view (memory xs) (w*j) w=view (memory xs) (0+w*j) w by rw [Nat.zero_add]).trans
    apply one;change view (memory xs) 0 xs.length=xs;exact memory_view xs
  · have zero:s j=0:=image_zero Q H x n j (Nat.le_of_not_gt src)
    change view (memory xs) (w*j) w=encode w (s j:Word w)
    rw [zero,Int.cast_zero,show (0:Word w)=(0:ℕ) by simp,encode_cast]
    apply (low_at ..).mpr;intro i
    have past:xs.length≤w*j+i.val:=by rw [length_,Nat.mul_comm S w];exact (Nat.mul_le_mul_left w (Nat.le_of_not_gt src)).trans (Nat.le_add_right ..)
    simpa only [Nat.zero_testBit] using memory_blank xs (w*j+i.val:ℕ) (Or.inr (by exact_mod_cast past))
end Paper7.NativeHermiteMachine
#print axioms Paper7.NativeHermiteMachine.word_bank
