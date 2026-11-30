import Paper7.CircuitLanguageExactWidthNamedPlan
import Paper7.CircuitOracleCompactPairFile

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.Named
open Relativized NativeBoolean WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree CompactOutput CompactMemory QuerySegments Cuboid
open ReductionLanguages CircuitEncoding.Code

def cell (N i j : Term k):Slot k:=
  chosen N (widthFlag (last k)) (chosen (capacity N.up)
    (flagsB (capacity N.up.up) (last k).up (total N.up.up (last k).up) (last (k+1)))
    (WitnessRows.closed (layout_ N.up.up (last k).up (last (k+1))) i.up.up j.up.up))

theorem cell_value (D : Description) (N i j : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (sz:N.eval v=fileLength D)
    (H:Ready (raw D) m ((capacity N).eval v) 0):
    (cell N i j).see v m=((parts D (width D.inputs (fileLength D+base D.inputs)))[i.eval v]?).bind (fun row=>row[j.eval v]?):=by
  let w:=D.inputs
  let b:=width w (fileLength D+base w)
  let V:=extend v w
  let W:=extend V b
  have wn:w≤N.eval v:=sz ▸ source_bound D
  have bb:b≤(capacity N.up).eval V:=by
    have le:=Nat.log2_le_self (w+(fileLength D+base w)+2)
    rw [capacity_value];dsimp only [V];rw [Term.lifted,sz];unfold b CircuitEncoding.Code.width base at *;omega
  have wtest (u : ℕ) (hu:u≤N.eval v):(widthFlag (last k)).value (extend v u) m=true↔u=w:=by
    have H':Ready (raw D) m ((capacity N.up).eval (extend v u)) 0:=by simpa only [capacity_value,Term.lifted] using H
    simpa only [last_at,w] using real_width D N.up (last k) (extend v u) m H' (by simpa only [last_at,Term.lifted] using hu)
  have btest (u : ℕ) (_:u≤(capacity N.up).eval V):
      (flagsB (capacity N.up.up) (last k).up (total N.up.up (last k).up) (last (k+1))).value (extend V u) m=true↔u=b:=by
    have HV:Ready (raw D) m ((capacity N.up.up).eval (extend V u)) 0:=by simpa only [V,capacity_value,Term.lifted] using H
    have eq:(total N.up.up (last k).up).eval (extend V u)=fileLength D+base w:=by
      simp only [total,V,Term.plus,Term.eval,Bin.eval,Term.times_value,Term.lifted,last_at,sz];unfold base;omega
    simpa only [V,Term.lifted,last_at,b,eq] using field_width D N.up.up (last k).up (last (k+1)) (extend V u) m HV
      (by simpa only [V,Term.lifted,last_at] using wn)
  rw [cell,unique_choice N _ _ v m w wn wtest,unique_choice (capacity N.up) _ _ V m b bb btest]
  have known_:Known D N.up.up (last k).up (last (k+1)) W m:=
    ⟨by simpa only [W,V,capacity_value,Term.lifted] using H,by simpa only [W,V,Term.lifted] using sz,by simp only [W,V,Term.lifted,last_at,w],
      by simp only [W,last_at,b,w]⟩
  have exact_:=full_layout _ _ _ W m known_
  simpa only [W,V,Term.lifted,last_at,b,w] using WitnessRows.closed_value _ _ W m exact_ i.up.up j.up.up


end Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.Named
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.Named.cell_value

