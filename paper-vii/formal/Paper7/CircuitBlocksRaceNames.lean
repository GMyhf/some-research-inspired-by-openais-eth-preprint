import Paper7.NativeDfsNumberedField
import Paper7.NativePublicBinaryFiles
import Paper7.QuadraticVerifierPhysicalGateSource

/-! Actual owner-name fields for the two canonical partitions. The same
finite printer emits any run-time number of fixed-width names. -/
noncomputable section
namespace Paper7.CircuitBlocks.RaceNames
open NativeDfsControl NativeDfsControl.Files NativePhysicalSlots.Stream NativePhysicalSlots.File
open NativeBinary PermissionExposedPublicPowers
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open QuadraticVerifier.RankReduction.Physical.GateQueries

def value (mode:Bool):Term 3:=if mode then index else .constant 0
def body (mode:Bool):NativePhysicalSlots.Stream.Plan 2:=
  times (.var 1) (word (.constant 0) numericBound.up ((.var 0:Term 2).up) (value mode))

theorem fields_range (B:ℕ) (f:ℕ→ℕ) (N:ℕ):
    fields B f N=(List.range N).flatMap (fun i=>CircuitEncoding.Code.field B (f i)):=by
  induction N with
  | zero=>rfl
  | succ N ih=>rw [fields,ih,List.range_succ,List.flatMap_append,List.flatMap_singleton]

theorem printed (mode:Bool) (B N:ℕ) (fits:N≤2^B):
    let v:Fin 2→ℕ:=![B,N]
    let U:=numericBound.eval v
    let m:=rows 0 (memory []) ((family (.constant (k:=2) 0) numericBound).rows v)
    text_ U m ((top (.constant (k:=2) 0) numericBound).eval v) (body mode) v=
      fields B (fun i=>if mode then i else 0) N:=by
  let v:Fin 2→ℕ:=![B,N]
  let U:=numericBound.eval v
  let m:=rows 0 (memory []) ((family (.constant (k:=2) 0) numericBound).rows v)
  let C:=(top (.constant (k:=2) 0) numericBound).eval v
  have bound:U=B+N+1:=rfl
  have grid:NativePhysicalSlots.File.Powers m 0 U C:=
    (power_grid (.constant (k:=2) 0) numericBound v (memory [])).1
  change text_ U m C (body mode) v=_
  rw [body,repeat_ _ _ _ _ _ _ (show (.var 1:Term 2).eval v≤U by change N≤U;omega)]
  change (List.range N).flatMap (fun i=>text_ U m C
    (word (.constant 0) numericBound.up ((.var 0:Term 2).up) (value mode)) (extend v i))=_
  rw [fields_range]
  apply List.flatMap_congr
  intro i hi
  have small:=List.mem_range.mp hi
  have got:=word_ (.constant 0) numericBound.up ((.var 0:Term 2).up) (value mode)
    U (extend v i) m C
    (by simpa only [Term.lifted] using grid)
    (by rw [Term.lifted];change B≤U;omega)
    (by rw [Term.lifted,Term.lifted];change B≤U;omega)
    (by
      cases mode with
      | false=>
        simp only [value,Bool.false_eq_true,if_false,Term.eval]
        exact Nat.zero_le _
      | true=>
        simp only [value,if_true,index_value,Term.lifted]
        change i≤U
        omega)
    (by cases mode <;>simp only [value,Bool.false_eq_true,if_false,if_true,Term.eval,index_value,Term.lifted]
        · exact Nat.two_pow_pos B
        · exact small.trans_le fits)
  apply got.trans
  cases mode <;>rfl

theorem file {α:Type} (mode:Bool) (B N:α→ℕ) (fits:∀x,N x≤2^(B x)):
    Prints (fun x=>rawSource (by decide:2≤252) (![B x,N x]) [])
      (fun x=>fields (B x) (fun i=>if mode then i else 0) (N x)):=by
  obtain ⟨D,o,f,A,e,clock,written⟩:=physical (by decide:2≤252)
    (family (.constant (k:=2) 0) numericBound) (body mode) numericBound
    (top (.constant (k:=2) 0) numericBound)
  apply Prints.raw (q:=fun x=>RawFamily.binarySource (by decide:2≤252) (![B x,N x]) []) (copy _) clock
  intro x
  exact (written (![B x,N x]) [] (Nat.zero_lt_succ _)).trans (printed mode (B x) (N x) (fits x))

end Paper7.CircuitBlocks.RaceNames
#print axioms Paper7.CircuitBlocks.RaceNames.file
