import Paper7.GlobalParityGateBlocks

/-! Fixed bounded loops emit the exact original ripple clock, overflow
test, all equality comparisons, and the two final guard instructions. -/
namespace Paper7.GlobalParityArcSchedule
open WordSimulation.MultiTape.CounterCode.Stmt.Emitter GlobalParityPublicBlocks
open GlobalParityWeightedPositions GlobalParityGateBlocks GlobalParityClockSchedule
open GlobalParityTruthRecords
def readBits (b s k:Term d):Code d:=
  .each k (line (.input (bitName b.up s.up k.up (k.up.minus ((idx _).plus (.constant 1))))))
def addBits (k:Term d):Code d:=
  .each k (let a:=k.up.plus (idx _)
    lines [.bin Bool.xor a (.constant 0),.bin (· && ·) (a.plus (.constant 1)) (.constant 1)])
def checkBits (b t k:Term d):Code d:=
  .each k (let j:=idx _
    lines [.input (bitName b.up t.up k.up j),.bin (· == ·) (((literal_ 5).times j).plus (.constant 3)) (.constant 0),
      .bin (· && ·) (.constant 2) (.constant 0)])
def clock (b s t k:Term d):Code d:=.append (.append (.append (.append (readBits b s k)
    (line (.constant true))) (addBits k)) (line (.bin (fun z _=>!z) (.constant 0) (.constant 0)))) (checkBits b t k)
def guard (b s t k e:Term d):Code d:=.append (clock b s t k)
  (lines [.input e,.bin (fun selected ok=>!selected || ok) (.constant 0) (.constant 1)])
theorem load_ (b s k:Term d) (v:Fin d→ℕ):
    (readBits b s k).denote val_ v=loop_ (k.eval v) (fun j=>[Row.input (b.eval v+s.eval v*k.eval v+j.rev.val)]):=by
  apply each_ v rfl;intro j
  change [Row.input ((bitName _ _ _ _).eval _)]=_
  rw [bitName_val,Term.lifted,Term.lifted,Term.lifted]
  change [Row.input (b.eval v+s.eval v*k.eval v+(k.up.eval (extend v j.val)-((idx d).eval (extend v j.val)+1)))]=_
  rw [Term.lifted,idx_val];rfl
theorem add_ (k:Term d) (v:Fin d→ℕ):
    (addBits k).denote val_ v=loop_ (k.eval v) (fun j=>inc (k.eval v+j.val)):=by
  apply each_ v rfl;intro j
  rw [rows];change [Row.binary Bool.xor (k.up.eval (extend v j.val)+(idx d).eval (extend v j.val)) 0,
    Row.binary (· && ·) (k.up.eval (extend v j.val)+(idx d).eval (extend v j.val)+1) 1]=_
  rw [Term.lifted,idx_val];rfl
theorem check_ (b t k:Term d) (v:Fin d→ℕ):
    (checkBits b t k).denote val_ v=loop_ (k.eval v) (fun j=>eq_ (b.eval v+t.eval v*k.eval v+j.val) (5*j.val+3) 2):=by
  apply each_ v rfl;intro j
  rw [rows];change [Row.input ((bitName _ _ _ _).eval _),
    Row.binary (· == ·) (((literal_ 5).times (idx d)).eval (extend v j.val)+3) 0,Row.binary (· && ·) 2 0]=_
  rw [bitName_val,Term.lifted,Term.lifted,Term.lifted,idx_val,Term.times_value,idx_val];rfl
theorem original (b s t k e:Term d) (v:Fin d→ℕ):
    (guard b s t k e).denote val_ v=GlobalParityClockRecords.clock (k.eval v)
      (fun j=>b.eval v+s.eval v*k.eval v+j.val) (fun j=>b.eval v+t.eval v*k.eval v+j.val)++
        [Row.input (e.eval v),.binary (fun selected ok=>!selected || ok) 0 1]:=by
  rw [GlobalParityClockSchedule.clock_]
  change ((((_++[_])++_)++[_])++_)++(lines _).denote val_ v=_
  rw [load_,add_,check_];rfl
#print axioms original
end Paper7.GlobalParityArcSchedule

