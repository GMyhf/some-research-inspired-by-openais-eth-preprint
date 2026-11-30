import Paper7.QuantumLocalArithmetic
import Paper7.NativeMonicHornerFile

/-! Print the complete four little-endian coefficient words after a
local ket, conjugate, product or quiet-line calculation. One ordinary
machine works at every explicitly supplied width. -/
namespace Paper7.QuantumLocalArithmetic
open QuantumCyclotomic QuantumPolynomial QuantumMatrixProgram NativeMonicHorner
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
def words (w:ℕ) (u:Word):=coefficients w 3 (coords u)
def raw (w:ℕ) (a b:Word):=words w a++words w b
def widthT:Term 1:=.var 0
def key (w:Term k) (i:Key):Term k:=off (.constant 0) w (if i.1 then 4+i.2.val else i.2.val)
def file (w:ℕ) (a b:Word):=RawFamily.binarySource (by decide:1≤252) (fun _=>w) (raw w a b)
theorem part (w q:ℕ) (a:Word) (m:ℤ→Bool) (given:view m q (words w a).length=words w a) (i:Fin 4):
    view m (q+i.val*w) w=encode w (coords a i:FinitePrecision.Word w):=by
  have show_:=NativeMoment.blocks_field w 4 q i.val (fun j=>encode w (extension (coords a) j:FinitePrecision.Word w))
    (fun _=>encode_length _) m i.isLt given
  simpa only [extension,dif_pos i.isLt,Nat.mul_comm w i.val] using show_
theorem key_at (w:Term k) (i:Key) (v:Fin k→ℕ):(key w i).eval v=(if i.1 then 4+i.2.val else i.2.val)*w.eval v:=by
  simp only [key,off,Term.plus,Term.times_value,Term.eval,Bin.eval,Nat.zero_add]
theorem field_words (w:ℕ) (a b:Word) (i:Key):
    let v:=fun _:Fin 1=>w;let m:=memory (raw w a b)
    view m ((key widthT i).eval v) w=encode w (arg a b i:FinitePrecision.Word w):=by
  let m:=memory (raw w a b);let v:=fun _:Fin 1=>w
  obtain ⟨left,right⟩:=view_split m 0 (words w a) (words w b) (memory_view _)
  have len:(words w a).length=4*w:=coefficients_length .. 
  obtain ⟨s,j⟩:=i;dsimp only;rw [key_at]
  cases s with
  | false=>simpa only [arg,Bool.false_eq_true,↓reduceIte,Nat.zero_add] using part w 0 a m left j
  | true=>simpa only [arg,↓reduceIte,len,Nat.zero_add,Nat.add_mul] using part w (0+(words w a).length) b m right j
def base (w:Term k):Term k:=(Term.constant 8).times w
def size (w:Term k):Term k:=(Term.constant 4).times w
theorem output (c:Mode) (w:ℕ) (a b:Word):
    let v:=fun _:Fin 1=>w;let m:=memory (raw w a b)
    view (rows 0 m ((program c widthT (key widthT) (base widthT) 4).rows v)) (8*w) (4*w)=words w (outcome c a b):=by
  let v:=fun _:Fin 1=>w;let m:=memory (raw w a b);let u:=outcome c a b
  have bound (i:Key):(key widthT i).eval v+w≤8*w:=by
    rw [key_at];change (if i.1 then 4+i.2.val else i.2.val)*w+w≤8*w
    have cap:i.2.val<4:=i.2.isLt
    have small:(if i.1 then 4+i.2.val else i.2.val)+1≤8:=by cases b:i.1 <;>simp <;>omega
    simpa only [Nat.succ_mul] using Nat.mul_le_mul_right w small
  have run':=run_ c a b widthT (key widthT) (base widthT) v m bound (field_words w a b) 4
  dsimp only;unfold words coefficients;apply NativeFixedBlocks.collected
  intro j hj
  have held:=run'.2 j hj
  have pos:(off (base widthT) widthT j).eval v=8*w+w*j:=by
    simp only [off,base,Term.plus,Term.times_value,Term.eval,Bin.eval];change 8*w+j*w=_;rw [Nat.mul_comm w j]
  have idx:cAt j=⟨j,hj⟩:=Fin.ext (Nat.mod_eq_of_lt hj)
  simpa only [pos,idx,extension,dif_pos hj] using held
theorem binary_file (c:Mode):∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃P e:ℕ,PrintsWithin D o f (fun t=>P*(t+1)^e) ∧
    ∀(w:ℕ)(a b:Word),Fields.bits (f (file w a b))=words w (outcome c a b):=by
  obtain ⟨D,o,f,C,e,clk,bytes⟩:=PermissionExposedSliceFile.ordinary (program c widthT (key widthT) (base widthT) 4)
    (by decide) (base widthT) (size widthT)
  exact ⟨D,o,f,C,e,clk,fun w a b=>(bytes (fun _=>w) (raw w a b)).trans (output c w a b)⟩
#print axioms binary_file
end Paper7.QuantumLocalArithmetic
