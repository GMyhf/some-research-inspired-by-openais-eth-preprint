import Paper7.CircuitLanguageExactWidthNamedParse
import Paper7.CircuitOracleCompactChoose
import Paper7.CircuitOracleCompactBitWidth
import Paper7.CircuitOracleCompactSlot
import Paper7.CircuitOracleWitnessFields
import Paper7.NativeBooleanInputHeader

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.Named
open Relativized WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree CompactWords CompactMemory NativeBoolean
open ResidueVerdict Cuboid

def raw (D : Description):=NativeBinary.memory (Fields.bits (BinaryCode.query D))
def lane_ (i : Term k) (b : Fin 7):Formula k:=.bit ((i.times (.constant 7)).plus (.constant b.val))
def capacity (N : Term k):=(N.plus (.constant 1)).times (.constant 32)
def state (D : Description) (N : Term k) (v : Fin k→ℕ):=Interpreter.rows 0 (raw D) ((CompactMemory.program (capacity N)).rows v)
theorem raw_lane (D : Description) (j : ℕ) (b : Fin 7):
    raw D (7*j+b.val:ℕ)=digits (Streaming.sym .blank D.write j) b:=by
  let q:=BinaryCode.query D
  by_cases hj:j<D.write.length
  · let i:Fin D.write.length:=⟨j,hj⟩
    let t:=finProdFinEquiv (i,b)
    have tv:t.val=7*j+b.val:=by simp [t,finProdFinEquiv,i,Nat.mul_comm,Nat.add_comm]
    have bit:=NativeBinary.memory_at (Fields.bits q) ⟨t.val,by simp only [Fields.bits,List.length_ofFn];exact t.isLt⟩
    rw [←tv]
    change NativeBinary.memory (Fields.bits q) t.val=_
    rw [bit]
    simp only [Fields.bits,List.get_eq_getElem,List.getElem_ofFn]
    change (BinaryCode.encode D.write).2 t=_
    rw [BinaryCode.encode_at]
    simp only [Streaming.sym,if_neg (Int.natCast_nonneg j).not_gt,Int.toNat_natCast,List.getElem?_eq_getElem hj,Option.getD_some]
    rfl
  · have limit:(Fields.bits q).length≤7*j+b.val:=by
      change (List.ofFn q.2).length≤_;rw [List.length_ofFn];change D.write.length*7≤_;omega
    rw [raw,NativeBinary.memory_blank _ _ (Or.inr (by exact_mod_cast limit))]
    simp [Streaming.sym,List.getElem?_eq_none (Nat.le_of_not_gt hj),NativeBoolean.digits,NativeBoolean.tag]

theorem origin (D : Description):FirstZero (raw D) 0:=by
  refine ⟨fun _ h=>False.elim (Nat.not_lt_zero _ h),?_⟩
  change raw D (7*0+2:ℕ)=false
  have l:=raw_lane D 0 2
  change raw D (2:ℕ)=_ at l ⊢
  rw [l]
  cases h:D.inputs with
  | zero=>rw [←h,BinaryCode.input_divider];rfl
  | succ n=>rw [BinaryCode.input_tick D 0 (by omega)];rfl
theorem capacity_value (N : Term k) (v : Fin k→ℕ):(capacity N).eval v=(N.eval v+1)*32:=by simp only [capacity,Term.times_value,Term.plus,Term.eval,Bin.eval]
theorem ready (D : Description) (N : Term k) (v : Fin k→ℕ):Ready (raw D) (state D N v) ((capacity N).eval v) 0:=
  prepared (capacity N) v (raw D) 0 (origin D) (Nat.zero_le _)

theorem lane_value (D : Description) (N i : Term k) (b : Fin 7) (v : Fin k→ℕ) (m : ℤ→Bool)
    (H:Ready (raw D) m ((capacity N).eval v) 0) (bound:i.eval v≤N.eval v):
    (lane_ i b).value v m=digits (Streaming.sym .blank D.write (i.eval v)) b:=by
  rw [lane_,UniformTableau.bit_value]
  simp only [Term.plus,Term.eval,Bin.eval,Term.times_value]
  rw [Nat.mul_comm (i.eval v) 7,H.prefix_ _ (by rw [capacity_value];unfold flagBase;have hb:=b.isLt;omega),raw_lane]

def widthFlag (q : Term k):Formula k:=Formula.binary (· && ·) (lane_ q 1)
  (every q (lane_ (.var (Fin.last k)) 0))
theorem real_width (D : Description) (N q : Term k) (v : Fin k→ℕ) (m : ℤ→Bool)
    (H:Ready (raw D) m ((capacity N).eval v) 0) (small:q.eval v≤N.eval v):
    (widthFlag q).value v m=true↔q.eval v=D.inputs:=by
  rw [widthFlag,Formula.binary_value,Bool.and_eq_true,lane_value D N q 1 v m H small,every_iff]
  have any_ (j : ℕ) (lt:j<q.eval v):
      (lane_ (.var (Fin.last k)) 0).value (extend v j) m=digits (Streaming.sym .blank D.write j) 0:=by
    have ready_:Ready (raw D) m ((capacity N.up).eval (extend v j)) 0:=by simpa only [capacity_value,Term.lifted] using H
    simpa only [Term.eval,extend,Fin.lastCases_last] using lane_value D N.up (.var (Fin.last k)) 0 (extend v j) m ready_ (by simp only [Term.eval,extend,Fin.lastCases_last,Term.lifted];omega)
  constructor
  · rintro ⟨d,all_⟩
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · rw [BinaryCode.first_divider D _ lt] at d;contradiction
    · have t:=all_ D.inputs gt
      rw [any_ _ gt,BinaryCode.input_divider] at t;contradiction
  · intro eq
    exact ⟨eq ▸ BinaryCode.at_divider D,fun j hj=>by rw [any_ j hj,BinaryCode.input_tick D j (eq ▸ hj)];rfl⟩

def total (N w : Term k):=N.plus ((w.plus (.constant 1)).times (.constant 18))
def flagsB (H w g b : Term k):Formula k:=
  Formula.binary (· && ·) (activeDigit H (CompactOutput.span w g) (b.minus (.constant 1)))
    (Formula.same false (activeDigit H (CompactOutput.span w g) b))
theorem field_width (D : Description) (N w b : Term k) (v : Fin k→ℕ) (m : ℤ→Bool)
    (H:Ready (raw D) m ((capacity N).eval v) 0) (small:w.eval v≤N.eval v):
    (flagsB (capacity N) w (total N w) b).value v m=true↔b.eval v=CircuitEncoding.Code.width (w.eval v) ((total N w).eval v):=by
  let p:=CompactOutput.span w (total N w)
  have cap:p.eval v≤bits ((capacity N).eval v):=by
    simp only [p,CompactOutput.span,total,Term.plus,Term.eval,Bin.eval,Term.times_value,bits,capacity_value];omega
  have pos:p.eval v≠0:=by change w.eval v+_+2≠0;omega
  have x:=active_iff H p (b.minus (.constant 1)) pos cap
  have y:=active_iff H p b pos cap
  rw [flagsB,Formula.binary_value,Bool.and_eq_true,Formula.same_value,decide_eq_true_eq]
  change ((activeDigit (capacity N) p (b.minus (.constant 1))).value v m=true ∧ (activeDigit (capacity N) p b).value v m=false)↔_
  rw [x,←Bool.not_eq_true,y]
  change (b.eval v-1<(p.eval v).log2+1 ∧ ¬b.eval v<(p.eval v).log2+1)↔b.eval v=(p.eval v).log2+1
  omega

end Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.Named
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.Named.real_width
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.Named.field_width
