import Paper7.NormalBarrierQuotientWinnerOriginal
import Paper7.NormalBarrierTracePhysicalProductBit

/-! The small file programs add arbitrary two input vectors of equal
dynamic length.  The actual coefficient gates compute coordinatewise
field addition, including the empty vector. -/
noncomputable section
namespace Paper7.NormalBarrier.QuotientRecovery.ShiftVector
open QuadraticVerifier BinaryBasis RankReduction.Tape
open BinaryModulus BinaryModulus.Physical
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf.MaskFile NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def bytes (v : X w) := List.ofFn (fun i=>bit (v i))
theorem size (v : X w) : (bytes v).length=w := List.length_ofFn
theorem digits (w j : ℕ) : bytes (RankReduction.Physical.Walsh.character w j)=mask w j := by
  rw [bytes,NativeDfsLeaf.MaskFile.mask,low_digits];exact congrArg List.ofFn (funext (RankReduction.Physical.Walsh.character_bit w j))
theorem packed_bits (v : X w) : RawTape.bits (packed v)=bytes v := by
  unfold RawTape.bits bytes;exact congrArg List.ofFn (funext (fun i=>congrArg bit (entry_packed v i)))

def N : Term 1 := .var 0
def Y := (Term.constant 1).plus N
def O := Y.plus N
def addCode := xorCode N (.constant 1) Y (.constant 0) O
def vars (w : ℕ) := fun _ : Fin 1 => w
def data (a b : X w) := [true]++(bytes a++bytes b)

theorem run_add (a b : X w) :
    view (rows 0 (memory (data a b)) (addCode.rows (vars w))) (O.eval (vars w)) w=bytes (a+b) := by
  let m := memory (data a b)
  let v := vars w
  have lx : (bytes a).length=w := size a
  have L (i : Fin w) : m (1+i.val:ℕ)=bit (a i) := by
    have s := suffix_memory [true] (bytes a++bytes b) i.val
    change m (1+i.val:ℕ)=memory (bytes a++bytes b) i.val at s
    rw [s,prefix_memory _ _ i.val (lx.symm ▸ i.isLt)]
    simpa only [←packed_bits,entry_packed] using Trial.bits_at (packed a) i
  have R (i : Fin w) : m (1+w+i.val:ℕ)=bit (b i) := by
    have s := suffix_memory [true] (bytes a++bytes b) (w+i.val)
    change m (1+(w+i.val):ℕ)=memory (bytes a++bytes b) (w+i.val:ℕ) at s
    have t := suffix_memory (bytes a) (bytes b) i.val
    rw [lx] at t;rw [Nat.add_assoc,s,t]
    simpa only [←packed_bits,entry_packed] using Trial.bits_at (packed b) i
  have yes : m 0=bit 1 := by
    change memory ([true]++(bytes a++bytes b)) (0:ℕ)=_
    rw [prefix_memory _ _ _ (by decide)];rfl
  have result := xor_written N (.constant 1) Y (.constant 0) O v m (packed a) (packed b) 1 rfl
    (by change 1+w≤1+w+w ∧ 1+w+w≤1+w+w ∧ 0<1+w+w;omega)
    (fun i=> (L i).trans (congrArg bit (entry_packed a i)).symm)
    (fun i=> (R i).trans (congrArg bit (entry_packed b i)).symm) yes
  rw [view_ofFn];apply congrArg List.ofFn;funext i
  have cell := result.2 i
  change _=bit (entry (plusIf (packed a) (packed b) 1) i) at cell
  simpa only [plusIf,if_neg (by decide : (1:F)≠0),entry_add,entry_packed] using cell

theorem add {α : Type} {s : α→Word} {n : α→ℕ} {a b : (x : α)→X (n x)}
    (left : Prints s (fun x=>bytes (a x))) (right : Prints s (fun x=>bytes (b x))) :
    Prints s (fun x=>bytes (a x+b x)) := by
  have len : Prints s (fun x=>tally (n x)) := left.length_.congr (fun x=>congrArg tally (size (a x)))
  have payload : Prints s (fun x=>data (a x) (b x)) := (constant s [true]).append (left.append right)
  have framed := Files.frame s (by decide : 1≤252) (fun x=>vars (n x)) _ (fun _=>len) payload
  obtain ⟨D,o,f,A,e,clock,record⟩ := PermissionExposedSliceFile.ordinary addCode (by decide : 1≤252) O N
  apply framed.raw clock;intro x
  exact (record (vars (n x)) (data (a x) (b x))).trans (run_add ..)

end Paper7.NormalBarrier.QuotientRecovery.ShiftVector

#print axioms Paper7.NormalBarrier.QuotientRecovery.ShiftVector.add
