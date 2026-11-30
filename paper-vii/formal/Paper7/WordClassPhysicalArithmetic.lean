import Paper7.WordClassPhysicalLists
import Paper7.WordClassOpcodes
import Paper7.AL2IndexedArithmetic
import Paper7.NativePublicNumberFiles

noncomputable section
namespace Paper7.WordClass.Physical
open NativeDfsControl NativeDfsControl.Files NativeBinary WordSimulation
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open NativeWordNewton
attribute [local irreducible] Prints Computes
set_option maxHeartbeats 900000
set_option maxRecDepth 10000

def wordBits (x:BitVec w) : W := BitStream.low w x.toNat []
theorem bits_list (x:BitVec w) : wordBits x=List.ofFn (bits x) := low_digits _ _

def intoResidue (w:ℕ) : BitVec w→+*FinitePrecision.Word w where
  toFun x:=(x.toNat : FinitePrecision.Word w)
  map_zero' := by simp
  map_one' := by
    change ((1%2^w:ℕ):FinitePrecision.Word w)=1
    rw [ZMod.natCast_mod];simp
  map_add' x y:=by simp only [BitVec.toNat_add,ZMod.natCast_mod,Nat.cast_add]
  map_mul' x y:=by simp only [BitVec.toNat_mul,ZMod.natCast_mod,Nat.cast_mul]

theorem residue_bits (x:BitVec w) : encode w (intoResidue w x)=wordBits x := encode_cast ..

abbrev WordFP {α:Type} (s:α→W) (w:α→ℕ) (x:(a:α)→BitVec (w a)) := Prints s (fun a=>wordBits (x a))

theorem binary_ring {α:Type} (src:α→W) (w:α→ℕ) (x y:(a:α)→BitVec (w a)) (op:WordSimulation.RingOp)
    (left:WordFP src w x) (right:WordFP src w y) : WordFP src w (fun a=>op.eval (x a) (y a)) := by
  cases op with
  | add=>
    apply (EffectivePrecision.Indexed.ring_table src w (fun a=>(x a).toNat) (fun a=>(y a).toNat) .add left right).congr
    intro a
    change encode _ (intoResidue _ _+intoResidue _ _)=wordBits (x a+y a)
    rw [←map_add,residue_bits]
  | sub=>
    apply (EffectivePrecision.Indexed.subtract src w (fun a=>(x a).toNat) (fun a=>(y a).toNat) left right).congr
    intro a
    change encode _ (intoResidue _ _-intoResidue _ _)=wordBits (x a-y a)
    rw [←map_sub,residue_bits]
  | mul=>
    apply (EffectivePrecision.Indexed.ring_table src w (fun a=>(x a).toNat) (fun a=>(y a).toNat) .mul left right).congr
    intro a
    change encode _ (intoResidue _ _*intoResidue _ _)=wordBits (x a*y a)
    rw [←map_mul,residue_bits]

theorem newton_map (x:BitVec w) (t:ℕ) :
    intoResidue w (newtonValue x t)=newtonValue (intoResidue w x) t := by
  induction t with
  | zero=>exact map_one _
  | succ t ih=>simp only [newtonValue,map_mul,map_sub,map_ofNat,ih]

def iterations (w u d t:Term h):Family h :=
  .seq (NativeWordNewton.prepare w d) (NativeWordNewton.loop w u (NativeWordNewton.accumulator w d)
    (NativeWordNewton.twoAt w d) (NativeWordNewton.oneAt w d) d (NativeWordNewton.work w d) t)

theorem iterate_values (w u d t:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (x:BitVec (w.eval v))
    (fit:u.eval v+w.eval v≤d.eval v) (raw:view m (u.eval v) (w.eval v)=wordBits x) :
    view (rows 0 m ((iterations w u d t).rows v)) ((NativeWordNewton.accumulator w d).eval v) (w.eval v)=
      wordBits (newtonValue x (t.eval v)) := by
  let start:=rows 0 m ((NativeWordNewton.prepare w d).rows v)
  have off : (oneAt w d).eval v=d.eval v+w.eval v ∧ (twoAt w d).eval v=d.eval v+2*w.eval v ∧
      (accumulator w d).eval v=d.eval v+3*w.eval v ∧ (work w d).eval v=d.eval v+4*w.eval v := by
    simp [oneAt,twoAt,accumulator,work,Term.plus,Term.eval,Bin.eval,Term.times_value]
  have seed:=NativeWordNewton.initialized w d v m
  have input : view start (u.eval v) (w.eval v)=encode _ (intoResidue _ x) :=
    (below_view m start (d.eval v) _ _ seed.1 fit).trans (raw.trans (residue_bits x).symm)
  have run_:=NativeWordNewton.iterated w u (NativeWordNewton.accumulator w d) (NativeWordNewton.twoAt w d)
    (NativeWordNewton.oneAt w d) d (NativeWordNewton.work w d) t v start (intoResidue _ x)
    (by omega) (by omega) (by omega) (by omega) (by omega) input seed.2.2.2.2 seed.2.2.2.1 seed.2.2.1 seed.2.1
    (t.eval v) le_rfl
  rw [←newton_map,residue_bits] at run_
  simp only [iterations,Family.rows,rows_append]
  exact run_.2

theorem newton_file {α:Type} {src:α→W} {w t:α→ℕ} {x:(a:α)→BitVec (w a)}
    (input:WordFP src w x) (count:Num src t) : WordFP src w (fun a=>newtonValue (x a) (t a)) := by
  let dims : α→Fin 2→ℕ:=fun a=>![w a,t a]
  let wt:Term 2:=.var 0
  let tt:Term 2:=.var 1
  let F:=iterations wt (.constant 0) wt tt
  have width:Num src w:=input.length_.congr (by intro a;simp [wordBits,BitStream.low_length])
  have params (i:Fin 2):Num src (fun a=>dims a i) := by fin_cases i <;> first |exact width|exact count
  obtain ⟨D,o,f,C,e,clk,out⟩:=PermissionExposedSliceFile.ordinary F (by decide:2≤252) (NativeWordNewton.accumulator wt wt) wt
  apply (frame src (by decide:2≤252) dims (fun a=>wordBits (x a)) params input).raw clk
  intro a
  apply (out (dims a) _).trans
  apply iterate_values wt (.constant 0) wt tt (dims a) (memory (wordBits (x a))) (x a) (by simp [Term.eval])
  simpa only [wordBits,BitStream.low_length,List.length_nil,Nat.add_zero] using memory_view (wordBits (x a))

end Paper7.WordClass.Physical
#print axioms Paper7.WordClass.Physical.binary_ring
#print axioms Paper7.WordClass.Physical.newton_file
