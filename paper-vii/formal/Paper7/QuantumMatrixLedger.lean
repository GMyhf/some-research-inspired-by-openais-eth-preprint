import Paper7.QuantumMatrixHistory
import Paper7.QuantumGateDimensions

/-! Consecutive dated wire slots keep the entire history. A slot owns
the identity, the literal gate array, and its numerical result; all
98 words precede every subsequent dated slot. -/
namespace Paper7.QuantumMatrixPass
open QuantumGates QuantumFrontier QuantumNetwork QuantumCircuit QuantumCircuitFile QuantumGateBytes QuantumGateWalk
open QuantumCyclotomic QuantumSegments QuantumMatrixBlocks NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
def width (L:ℕ):=2*(L+1)+3
def serial (L t u:ℕ):=t*(L+1)+u
def base (L t u:ℕ):=L+serial L t u*(100*width L)
def result (L t u:ℕ):=base L t u+82*width L
def outT (w L t u:Term k):=QuantumGateStepBanks.output w (L.plus (((t.times (L.plus (.constant 1))).plus u).times ((Term.constant 100).times w)))
def baseT (w L t u:Term k):=L.plus (((t.times (L.plus (.constant 1))).plus u).times ((Term.constant 100).times w))
def W (L:Term k):=((Term.constant 2).times (L.plus (.constant 1))).plus (.constant 3)
def one (f:Bool):Family 8:=
  let L:Term 8:=.var 0;let t:Term 8:=.var 3;let u:Term 8:=.var 7;let w:=W L
  QuantumGateStepBanks.program w (baseT w L t u) (outT w L (t.minus (.constant 1)) u) (.var 4) u (.var 5) (.var 6) f
def action:Family 8:=.branch (.var 3) (.constant 0) (one true) (one false)
def day:Family 7:=.each (.var 1) action
def env (L n B t:ℕ) (g:Gate n) (u:ℕ):Fin 8→ℕ:=extend (regs (parameters L n B) t g) u
theorem room {L t u t' u':ℕ} (order:serial L t u<serial L t' u'):
    result L t u+16*width L≤base L t' u':=by
  have le_:=Nat.mul_le_mul_right (100*width L) order;rw [Nat.succ_mul] at le_;unfold result base;omega
theorem after (L t u t' u':ℕ) (later:t<t') (small:u≤L):serial L t u<serial L t' u':=by
  have le_:=Nat.mul_le_mul_right (L+1) later;rw [Nat.succ_mul] at le_;unfold serial;omega
theorem coords_ (L t u B:ℕ) (g:Gate n):
    let v:=env L n B t g u;let l:Term 8:=.var 0;let p:Term 8:=.var 3;let i:Term 8:=.var 7;let w:=W l
    w.eval v=width L ∧ (baseT w l p i).eval v=base L t u ∧
      (outT w l (p.minus (.constant 1)) i).eval v=result L (t-1) u ∧
      (QuantumGateStepBanks.output w (baseT w l p i)).eval v=result L t u:=by
  have width_:∀s:Term 8,(W s).eval (env L n B t g u)=width (s.eval (env L n B t g u)):=by
    intro s;simp only [W,width,Term.plus,Term.times_value,Term.eval,Bin.eval]
  dsimp only
  simp only [baseT,outT,QuantumGateStepBanks.output,QuantumMatrixProgram.off,Term.plus,Term.times_value,Term.minus,Term.eval,Bin.eval,width_];exact ⟨rfl,rfl,rfl,rfl⟩
theorem one_step (L B t:ℕ) (g:Gate n) (u:Fin n) (m:ℤ→Bool) (A:Matrix2 Word)
    (start:t=0→A=ident) (prev:0<t→Holds (width L) (result L (t-1) u.val) m A) (fit:n≤L):
    let v:=env L n B t g u.val;let q:=rows 0 m (action.rows v)
    agree (base L t u.val) q m ∧ Holds (width L) (result L t u.val) q (QuantumGateStepBanks.advance g u A):=by
  let v:=env L n B t g u.val;let l:Term 8:=.var 0;let p:Term 8:=.var 3;let i:Term 8:=.var 7;let w:=W l
  let d:=baseT w l p i;let old:=outT w l (p.minus (.constant 1)) i
  obtain ⟨ww,dd,oo,dst⟩:=coords_ L t u.val B g
  have act (f:Bool) (given:if f then A=ident else old.eval v+16*w.eval v≤d.eval v ∧ Holds (w.eval v) (old.eval v) m A):
      agree (base L t u.val) (rows 0 m ((one f).rows v)) m ∧ Holds (width L) (result L t u.val)
      (rows 0 m ((one f).rows v)) (QuantumGateStepBanks.advance g u A):=by
    have z:=QuantumGateStepBanks.step w d old (.var 4) i (.var 5) (.var 6) v m f g u A rfl rfl rfl rfl given
    rw [←ww,←dd,←dst];exact z
  by_cases z:t=0
  · have chosen:action.rows v=(one true).rows v:=if_pos z
    dsimp only;rw [chosen];exact act true (start z)
  · have chosen:action.rows v=(one false).rows v:=if_neg z
    dsimp only;rw [chosen];apply act false
    change old.eval v+16*w.eval v≤d.eval v ∧ _;rw [show old.eval v=result L (t-1) u.val from oo,show w.eval v=width L from ww,show d.eval v=base L t u.val from dd]
    exact ⟨room (after _ _ _ _ _ (by omega) (u.isLt.le.trans fit)),prev (by omega)⟩
#print axioms one_step
end Paper7.QuantumMatrixPass
