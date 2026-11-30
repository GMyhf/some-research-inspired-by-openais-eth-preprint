import Paper7.QuantumKernelFourWords
import Paper7.QuantumKernelWindows

/-! Directly select the four signed coordinates of a wire matrix at
any original prefix, including the empty prefix identity. -/
set_option maxRecDepth 8192
noncomputable section
namespace Paper7.QuantumKernelLookup
open QuantumGates QuantumCyclotomic QuantumSegments QuantumFrontier QuantumCircuit QuantumNetwork QuantumPolynomial
open QuantumMatrixProgram QuantumMatrixPass QuantumKernelBits QuantumKernelRequest QuantumLocalArchive
open NativePhysicalSlots.Stream NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation
def address (l p t i:Term k) (y x:Bool) (j:Fin 4):Term k:=
  p.plus ((outT (W l) l (t.minus (.constant 1)) i).plus ((Term.constant (QuantumMatrixProgram.position y x j)).times (W l)))
def matrix (l p t i:Term k) (y x:Bool):Plan k:=
  switch (.pure_ (.eq t (.constant 0))) (canonical (decide (y=x)) (W l))
    (four (fun j=>interval (address l p t i y x j) (W l)))
theorem address_ (l p t i:Term k) (y x:Bool) (j:Fin 4) (v:Fin k→ℕ):
    (address l p t i y x j).eval v=p.eval v+(result (l.eval v) (t.eval v-1) (i.eval v)+QuantumMatrixProgram.position y x j*width (l.eval v)):=by
  simp only [address,outT,QuantumGateStepBanks.output,QuantumMatrixProgram.off,Term.plus,Term.minus,Term.times_value,Term.eval,Bin.eval,W,QuantumMatrixPass.width,QuantumMatrixPass.result,QuantumMatrixPass.base,QuantumMatrixPass.serial]
theorem matrix_ (q:Query s) (l p t i:Term k) (v:Fin k→ℕ) (U:ℕ) (wire:Fin q.i.n) (y x:Bool)
    (size:l.eval v=length q.i) (location:p.eval v=q.pMat) (id_:i.eval v=wire.val)
    (date:t.eval v≤q.i.gs.length) (time_:width (length q.i)≤U):
    text_ U q.m q.medium.length (matrix l p t i y x) v=
    QuantumLocalArithmetic.words (width (length q.i)) (((prepared (q.i.gs.take (t.eval v)) q.i.x).2.mat wire) y x):=by
  let L:=length q.i;let w:=width L;have wv:(W l).eval v=w:=by change 2*(l.eval v+1)+3=_;rw [size];rfl
  rw [matrix,switch_,show (Rel.pure_ (.eq t (.constant 0))).holds v q.m q.medium.length↔t.eval v=0 from Iff.rfl]
  by_cases initial:t.eval v=0
  · rw [if_pos initial,canonical_ _ _ _ _ _ _ (wv.symm ▸ time_),wv,initial,List.take_zero]
    cases y <;>cases x <;>rfl
  · rw [if_neg initial];let a:Fin q.i.gs.length:=⟨t.eval v-1,by omega⟩
    have time_eq:a.val+1=t.eval v:=by change t.eval v-1+1=t.eval v;omega
    apply four_;intro j
    have room:result L a wire+16*w≤(matrices q.i).length:=by
      rw [show (matrices q.i).length=_ from file_size QuantumMatrixPass.fileProgram (QuantumMatrixPass.limit QuantumMatrixPass.L) q.i]
      exact QuantumMatrixPass.span_ q.i.gs q.i.x q.i.z a wire
    have at_:(address l p t i y x j).eval v=q.pMat+(result L a wire+QuantumMatrixProgram.position y x j*w):=by rw [address_,size,location,id_]
    have fit:(address l p t i y x j).eval v+(W l).eval v≤q.medium.length:=by
      rw [at_,wv,medium_size];unfold Query.pGate;have block:=QuantumMatrixBlocks.in_block w y x j;omega
    rw [interval_ _ _ _ _ _ _ (wv.symm ▸ time_) fit,at_,wv]
    exact time_eq ▸ matrix_word q a wire y x j
#print axioms matrix_
end Paper7.QuantumKernelLookup
end
