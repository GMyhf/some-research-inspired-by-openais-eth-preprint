import Paper7.QuantumKernelReturnedIntegers
import Paper7.AlgebraPermissionTransferSignedResize

/-! Resize the four signed coordinates from their real source words.
All four operations read the same returned local file and compute their
magnitude, target residue and sign in the physical word machine. -/
noncomputable section
namespace Paper7.QuantumCoordinateWidth
open NativeBinary NativeMonicHorner FinitePrecision NativeDfsControl.Files
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages PermissionTransferSignedResize
def sw:Term 2:=(.var 0:Term 2).plus (.constant 1)
def edge_:Term 2:=sw.times (.constant 4)
def addr (j:Fin 4):Term 2:=sw.times (.constant j.val)
def params (k w:ℕ):Fin 2→ℕ:=![k,w]
def input (k w:ℕ) (c:Fin 4→ℤ):Input:=RawFamily.binarySource (by decide:2≤252) (params k w) (coefficients (k+1) 3 c)
theorem field_ (k:ℕ) (c:Fin 4→ℤ) (j:Fin 4):view (memory (coefficients (k+1) 3 c)) ((k+1)*j.val) (k+1)=encode (k+1) (c j:Word (k+1)):=by
  let cs:=fun i=>encode (k+1) (extension c i:Word (k+1))
  have h:=NativeMoment.blocks_field (k+1) 4 0 j.val cs (fun _=>encode_length _) (memory (coefficients (k+1) 3 c)) j.isLt (memory_view _)
  simpa only [Nat.zero_add,cs,extension,dif_pos j.isLt] using h
theorem one (j:Fin 4):∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A e:ℕ,PrintsWithin D o f (fun n=>A*(n+1)^e) ∧
    ∀k w:ℕ,∀c:Fin 4→ℤ,(c j).natAbs<2^k→Fields.bits (f (input k w c))=encode w (c j:Word w):=by
  let P:=emit (.var 0:Term 2) (.var 1) (addr j) edge_
  obtain ⟨D,o,f,A,e,clock,result⟩:=PermissionExposedSliceFile.ordinary P (by decide) (outputT sw (.var 1) edge_) (.var 1)
  refine ⟨D,o,f,A,e,clock,?_⟩;intro k w c small
  let v:=params k w;let q:=k+1;let xs:=coefficients q 3 c
  have room:q*j.val+q≤q*4:=by simpa only [Nat.mul_succ] using Nat.mul_le_mul_left q j.isLt
  have val:=value k w (q*j.val) (q*4) (memory xs) (c j) small room (field_ k c j)
  have h:=result v xs
  simp only [P,PermissionTransferSignedResize.printed,out_eval] at h
  simp only [addr,edge_,sw,Term.times_value,Term.plus,Term.eval,Bin.eval,v,params,Matrix.cons_val] at h
  exact h.trans val.2
theorem computed {α:Type u} (src:α→List Bool) (k w:α→ℕ) (c:α→Fin 4→ℤ)
    (pk:Prints src (fun x=>tally (k x))) (pw:Prints src (fun x=>tally (w x)))
    (raw:Prints src (fun x=>coefficients (k x+1) 3 (c x))) (size:∀x j,(c x j).natAbs<2^(k x)):
    Prints src (fun x=>coefficients (w x) 3 (c x)):=by
  let v:=fun x=>params (k x) (w x)
  have par (i:Fin 2):Prints src (fun x=>tally (v x i)):=by fin_cases i;exact pk;exact pw
  have source:=frame src (by decide:2≤252) v _ par raw
  have result (j:Fin 4):Prints src (fun x=>encode (w x) (c x j:Word (w x))):=by
    obtain ⟨D,o,f,A,e,clock,correct⟩:=one j
    exact source.raw clock (fun x=>correct (k x) (w x) (c x) (size x j))
  apply ((result 0).append ((result 1).append ((result 2).append (result 3)))).congr
  intro x;simp [coefficients,NativeMoment.blocks,extension,show List.range 4=[0,1,2,3] from rfl]
#print axioms computed
end Paper7.QuantumCoordinateWidth
end
