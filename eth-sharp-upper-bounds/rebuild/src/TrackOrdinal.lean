import TrackSum
import Paper7.NativePhysicalStreamFile

namespace SharpETH.Compact.ActualTrack
open Paper7 NativeBinary NativePhysicalSlots.Stream PermissionCoordinateInput
open NativeDfsControl.Files
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat Public
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages PermissionBareRecordRelation

def widthIn : Term 2 := .var 0
def countIn : Term 2 := .var 1
def limitIn : Term 2 := (widthIn.plus countIn).plus (.constant 1)
def onePlan : Plan 3 :=
  switch (.pure_ (.eq widthIn.up (.constant 0))) (literal [])
    (.seq (literal [true]) (many (widthIn.up.minus (.constant 1)) false))
def repeatOne : Plan 2 := times countIn onePlan
def manyDims (p n : Nat) : Fin 2 → Nat := ![p,n]

theorem one_plan_value (p n i : Nat) :
    text_ (limitIn.eval (manyDims p n)) (memory []) 0 onePlan
      (extend (manyDims p n) i) =
    encode p (1 : Coeff p) := by
  let z := extend (manyDims p n) i
  let limit := limitIn.eval (manyDims p n)
  have wz : widthIn.up.eval z=p := by rw [show z=extend (manyDims p n) i from rfl,Term.lifted];rfl
  have termEq : (Rel.pure_ (.eq widthIn.up (.constant 0))).holds z (memory []) 0 ↔ p=0 := by
    change widthIn.up.eval z=0 ↔ p=0; rw [wz]
  have enough : (widthIn.up.minus (.constant 1)).eval z ≤ limit := by
    change widthIn.up.eval z-1≤limit
    have h : limit=p+n+1 := rfl
    rw [wz,h];omega
  change text_ limit (memory []) 0 onePlan z = _
  rw [onePlan,switch_]
  by_cases h : p=0
  · rw [if_pos (termEq.mpr h),literal_]
    rw [h]; rfl
  · rw [if_neg (fun v=>h (termEq.mp v)),text_,literal_,many_ _ _ _ _ _ _ enough]
    change [true]++List.replicate (widthIn.up.eval z-1) false = _
    have one : encode p (1:Coeff p) = BitStream.low p 1 [] := by
      simpa only [Nat.cast_one] using encode_cast p 1
    rw [wz,one]
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero h
    rw [hk]
    simp [BitStream.low,low_zero]

theorem repeat_plan_value (p n : Nat) :
    text_ (limitIn.eval (manyDims p n)) (memory []) 0 repeatOne (manyDims p n) =
      words p n (fun _=>1) := by
  have n_ok : countIn.eval (manyDims p n)≤limitIn.eval (manyDims p n) := by
    change n≤p+n+1;omega
  rw [repeatOne,repeat_ _ _ _ _ _ _ n_ok]
  change (List.range n).flatMap (fun i=>text_ (limitIn.eval (manyDims p n)) (memory []) 0
    onePlan (extend (manyDims p n) i)) = _
  unfold words
  exact List.flatMap_congr (fun i _=>one_plan_value p n i)

def ordinalSource (a : Nat × Nat) : W := pair (tally a.1) (tally a.2)

theorem prints_one_table :
    Prints ordinalSource (fun a=>words a.1 a.2 (fun _=>1)) := by
  obtain ⟨D,o,f,C,e,clock,result⟩ :=
    physical (by decide:2≤252) (.empty : Family 2) repeatOne limitIn (.constant 0)
  let dims := fun a : Nat × Nat => manyDims a.1 a.2
  let src := copy ordinalSource
  have fields (i : Fin 2) : Prints ordinalSource (fun a=>tally (dims a i)) := by
    fin_cases i
    · exact src.first
    · exact src.second
  have req := frame ordinalSource (by decide:2≤252) dims (fun _=>[]) fields (constant ordinalSource [])
  apply req.raw clock
  intro a
  have h := result (dims a) [] (by change 0<a.1+a.2+1;omega)
  exact h.trans (repeat_plan_value a.1 a.2)

theorem partial_ones (p n : Nat) :
    partialAcc (fun _=> (1:Coeff p)) n = n := by
  induction n with
  | zero => simp [partialAcc]
  | succ n ih => rw [partialAcc,ih,Nat.cast_succ]

/-- Convert a measured control counter y into its actual packed residue, not
a unary value of size 2^p. Intermediate modular words retain exactly p bits. -/
theorem prints_ordinal :
    Prints ordinalSource (fun a=>encode a.1 (a.2 : Coeff a.1)) := by
  let s := copy ordinalSource
  let toJob := fun a : Nat × Nat => SumJob.mk a.1 a.2 (fun _=>1)
  have req : Prints ordinalSource (fun a=>(toJob a).file) :=
    s.first.both (s.second.both prints_one_table)
  exact (req.then_ (prints_sum.reindex toJob)).congr
    (fun a=>congrArg (encode a.1) (partial_ones a.1 a.2))

#print axioms prints_one_table
#print axioms prints_ordinal
end SharpETH.Compact.ActualTrack
