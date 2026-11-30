import SharpFlowerChildPacket
namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.NativePhysicalSlots.Stream
open Paper7.PermissionBareRecordRelation Paper7.PermissionBarePhysicalField Paper7.NativeBinary
open Paper7.WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Flat Interpreter
open Paper7.CircuitLanguages Paper7.ReductionLanguages

structure WinnerCode where
  rank : ℕ
  cap : ℕ
  positive : 0<cap

def WinnerCode.input (x : WinnerCode) : Word := pair (tally x.rank) (tally x.cap)
def WinnerCode.target (x : WinnerCode) : ℕ := x.rank/x.cap
def WinnerCode.code (x : WinnerCode) : ℕ := x.rank%x.cap

private def base_ : Term 2 := .var 0
private def divisor : Term 2 := .var 1
private def bound : Term 2 := base_.plus (.constant 1)
private def wplan : Plan 2 :=
  select_ (.pure_ (.neg (less base_.up ((index.plus (.constant 1)).times divisor.up))))
    (put (fixed true))

private def num (x : WinnerCode) : Fin 2→ℕ := ![x.rank,x.cap]

private theorem width_out (x : WinnerCode) :
    text_ (bound.eval (num x)) (memory []) 0 wplan (num x) = tally x.target := by
  classical
  have z : bound.eval (num x)=x.rank+1 := rfl
  have hit (i : ℕ) :
      (Rel.pure_ (.neg (less base_.up ((index.plus (.constant 1)).times divisor.up)))).holds
        (extend (num x) i) (memory []) 0 ↔ i<x.target := by
    simp only [Rel.holds,Public.Test.holds,less_,Term.lifted,Term.times_value,Term.plus,Term.eval,Bin.eval,index_value]
    change ¬x.rank<(i+1)*x.cap ↔ i<x.target
    rw [not_lt]
    exact (Nat.le_div_iff_mul_le x.positive).symm
  have m : x.target≤x.rank+1 := (Nat.div_le_self ..).trans (Nat.le_succ _)
  have eq : text_ (x.rank+1) (memory []) 0 wplan (num x) =
      text_ (x.rank+1) (memory []) 0 (NativePhysicalSlots.Stream.many (.constant x.target) true) (num x) := by
    rw [wplan,select_,NativePhysicalSlots.Stream.many,times]
    simp only [text_]
    apply List.flatMap_congr
    intro i _
    have test : (less index (Term.constant x.target).up).holds (extend (num x) i) ↔ i<x.target := by
      rw [less_,index_value,Term.lifted]
      rfl
    change (if (Rel.pure_ (.neg (less base_.up ((index.plus (.constant 1)).times divisor.up)))).holds
      (extend (num x) i) (memory []) 0 then _ else []) =
      (if (less index (Term.constant x.target).up).holds (extend (num x) i) then _ else [])
    by_cases h : i<x.target
    · rw [if_pos ((hit i).mpr h),if_pos (test.mpr h)]
    · rw [if_neg (fun yes=>h ((hit i).mp yes)),if_neg (fun yes=>h (test.mp yes))]
  rw [z,eq,many_ _ _ _ _ _ _ m]
  rfl

/-- Quotient extraction from the actual unary winning rank and positive
capacity. This uses a bounded unary threshold scan, not a free division. -/
theorem actual_winner_width : Prints WinnerCode.input (fun x=>tally x.target) := by
  let s := WinnerCode.input
  have f (i : Fin 2) : Prints s (fun x=>tally (num x i)) := by
    fin_cases i
    · exact fst_ _ _
    · exact snd_ _ _
  have req := Files.frame s (by decide : 2≤252) num (fun _=>[]) f (constant s [])
  obtain ⟨D,o,g,A,e,clk,out⟩ := physical (by decide : 2≤252) (.empty : Family 2) wplan bound (.constant 0)
  apply req.raw clk
  intro x
  exact (out (num x) [] (Nat.succ_pos _)).trans (width_out x)

theorem actual_winner_digits : Prints WinnerCode.input (fun x=>pair (tally x.target) (tally x.code)) := by
  let s := WinnerCode.input
  let v := fun x : WinnerCode => (![x.rank,x.cap,x.target] : Fin 3→ℕ)
  have f (i : Fin 3) : Prints s (fun x=>tally (v x i)) := by
    fin_cases i
    · exact fst_ _ _
    · exact snd_ _ _
    · exact actual_winner_width
  have modp : Prints s (fun x=>tally x.code) := by
    apply (Files.term s (by decide : 3≤252) v f
      ((Term.var 0).minus ((Term.var 1).times (Term.var 2)))).congr
    intro x
    simp only [Term.minus,Term.eval,Bin.eval,Term.times_value]
    change tally (x.rank-x.cap*(x.rank/x.cap))=tally (x.rank%x.cap)
    rw [Nat.mod_def]
  exact actual_winner_width.both modp

#print axioms actual_winner_digits
end ETHSharpOuter.SparseDfs.Flower


