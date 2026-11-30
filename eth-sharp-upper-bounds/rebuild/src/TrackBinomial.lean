import TrackWord
import Paper7.AlgebraPermissionUniversalPascalTemplate

namespace SharpETH.Compact.ActualTrack
open Paper7 NativeBinary
open NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open PermissionUniversalPascal

structure BinomJob where
  p : Nat
  i : Nat
  j : Nat

def BinomJob.src (a : BinomJob) : W :=
  pair (tally a.p) (pair (tally a.i) (tally a.j))
def BinomJob.dim (a : BinomJob) : Fin 3 → Nat := ![a.p,a.i,a.j]

def BP : Term 3 := .var 0
def BS : Term 3 := .var 1
def BC : Term 3 := .var 2
def BUGW : Term 3 := BP.minus (.constant 1)
def chooseFamily : Family 3 := publicGrid BUGW BC BS
def chooseAddr : Term 3 := address BUGW BC BS BC

theorem choose_sweep (a : BinomJob) :
    view (rows 0 (memory []) (chooseFamily.rows a.dim)) (chooseAddr.eval a.dim) a.p =
      encode a.p ((a.i+a.j).choose a.i : Coeff a.p) := by
  by_cases e : a.p=0
  · rw [e]; rfl
  have h : a.p-1+1=a.p := by omega
  rw [chooseFamily,public_rows,chooseAddr,address_eval]
  change view (rows 0 (memory []) (grid (a.p-1) a.j a.i a.i))
    (addr (a.p-1) a.j a.i a.j) a.p = _
  have v := grid_value (a.p-1) a.j a.i a.i (memory []) le_rfl a.j le_rfl
  rw [h] at v
  exact v.trans (encode_cast a.p ((a.i+a.j).choose a.i)).symm

/-- Actual uniform growing Pascal table from three measured lengths only.
The table stores words of p bits (one harmless scratch bit per cell when p=0). -/
theorem prints_binom :
    Prints BinomJob.src (fun a=>encode a.p ((a.i+a.j).choose a.i : Coeff a.p)) := by
  obtain ⟨D,o,f,A,e,clk,result⟩ :=
    PermissionExposedSliceFile.ordinary chooseFamily (by decide:3≤252) chooseAddr BP
  let s := copy BinomJob.src
  have v (i : Fin 3) : Prints BinomJob.src (fun a=>tally (a.dim i)) := by
    fin_cases i
    · exact s.first
    · exact s.second.first
    · exact s.second.second
  have req := frame BinomJob.src (by decide:3≤252) BinomJob.dim (fun _=>[]) v
    (constant BinomJob.src [])
  apply req.raw clk
  intro a
  exact (result a.dim []).trans (choose_sweep a)

#print axioms choose_sweep
#print axioms prints_binom
end SharpETH.Compact.ActualTrack
