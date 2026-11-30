import Paper7.WordMemoryPublicSwapPhysical
import Paper7.NativeBinaryCopy
import Paper7.NativeBinaryView

/-! Physical scatter back from the two original three-gate payload
banks. All intermediate values remain available above the data interval. -/
namespace Paper7.WordSimulation.Bitonic.PublicAIG.Render
open MultiTape MultiTape.Flat MultiTape.Interpreter
open MultiTape.CounterCode.Stmt.Emitter MultiTape.CounterCode.Stmt.Emitter.Public

def outputCell (w tmp : ℕ) (side : Bool) (j : ℕ):=tmp+count w+(if side then 3*w else 0)+3*j+2
def outTerm (w tmp j : Term k) (side : Bool):Term k:=
  offset (((tmp.plus (countTerm w)).plus (if side then (.constant 3:Term k).times w else .constant 0)).plus
    ((.constant 3:Term k).times j)) 2
theorem out_value (w tmp j : Term k) (side : Bool) (v : Fin k → ℕ):
    (outTerm w tmp j side).eval v=outputCell (w.eval v) (tmp.eval v) side (j.eval v):=by
  cases side <;>simp [outTerm,outputCell,offset,counted,Term.plus,Term.times_value,Term.eval,Bin.eval]

def pulls (w tmp dst : ℕ) (side : Bool):List Row:=
  NativeBinary.mapRows w (outputCell w tmp side) (outputCell w tmp side) dst (fun x _=>x)
def pull (w tmp dst : Term k) (side : Bool):Family k:=
  let src:=outTerm w.up tmp.up index side
  NativeBinary.mapTemplate w src src dst (fun x _=>x)
theorem pulled (w tmp dst : Term k) (side : Bool) (v : Fin k → ℕ):
    (pull w tmp dst side).rows v=pulls (w.eval v) (tmp.eval v) (dst.eval v) side:=by
  simp only [pull,NativeBinary.map_template,out_value,Term.lifted,index_value,pulls]

theorem pull_write (w tmp dst : ℕ) (side : Bool) (m : ℤ → Bool) (room:dst+w ≤ tmp) (j : Fin w):
    rows 0 m (pulls w tmp dst side) (dst+j.val:ℕ)=m (outputCell w tmp side j.val):=by
  have disj (i : ℕ) (_:i<w):outputCell w tmp side i<dst ∨ dst+w ≤ outputCell w tmp side i:=by
    right;unfold outputCell;omega
  exact NativeBinary.view_field _ dst w _ (NativeBinary.map_disjoint w _ _ dst (fun x _=>x) m disj disj) j

theorem pull_keep (w tmp dst : ℕ) (side : Bool) (m : ℤ → Bool) (i : ℕ) (outside : i<dst ∨ dst+w ≤ i) :
    rows 0 m (pulls w tmp dst side) i=m i:=NativeBinary.map_outside w _ _ dst _ m i outside

end Paper7.WordSimulation.Bitonic.PublicAIG.Render
#print axioms Paper7.WordSimulation.Bitonic.PublicAIG.Render.pull_write
