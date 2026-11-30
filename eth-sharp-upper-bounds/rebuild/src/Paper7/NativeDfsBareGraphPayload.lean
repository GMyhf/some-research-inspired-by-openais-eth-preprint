import Paper7.NativeGraphMeasuredFields
import Paper7.NativeDfsRawParameterFields
/-! Recover the complete compact incidence data from a child's
four-field geometry, even for an empty child whose scheduled
coordinate count exceeds its present number of edges. -/
namespace Paper7.NativeDfsNetwork.BareGraph
open NativePhysicalSlots.File NativePhysicalSlots.Stream NativeGraphMeasure NativeGraphTrial NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter Flat PermissionExposedPublicPowers
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def lengthT:Term 6:=(Term.var (k:=4) 0).up.up.times ((index.up.plus index).plus (.constant 2))
def body:Plan 4:=chooseWidth limit limit (.var 1)
  (chooseWidth limit.up limit.up (Term.var (k:=4) 2).up (interval (.constant 0) lengthT))

structure Data where
  E:ℕ
  V:ℕ
  H:ℕ
  a:ℕ
  x:Fin E→Fin V
  y:Fin E→Fin H
  Y:Fin E→Bool
  X:Fin E→Bool

def Data.dims (g:Data):Fin 4→ℕ:=values g.E g.V g.H g.a
def Data.raw (g:Data):List Bool:=rawEdges g.x g.y g.Y g.X
def Data.file (g:Data):List Bool:=Fields.bits (RawFamily.binarySource (by decide:4≤252) g.dims g.raw)

theorem restored:NativeDfsControl.Files.Prints Data.file Data.raw:=by
  obtain ⟨D,o,F,A,e,clk,output⟩:=physical (by decide:4≤252) (family limit limit) body limit (top limit limit)
  apply (NativeDfsControl.Files.copy Data.file).raw clk;intro g
  let v:=g.dims;let raw:=g.raw;let U:=sum_ g.E g.V g.H g.a
  let m:=rows 0 (memory raw) ((family limit limit).rows v);let C:=(top limit limit).eval v
  have lim:limit.eval v=U:=budget_ ..
  have vsmall:g.V.size≤g.V:=Nat.size_le.mpr Nat.lt_two_pow_self
  have hsmall:g.H.size≤g.H:=Nat.size_le.mpr Nat.lt_two_pow_self
  have wide:=Nat.mul_le_mul_left g.E (show g.V.size+g.H.size+2≤g.V+g.H+2 by omega)
  have len:raw.length=g.E*(g.V.size+g.H.size+2):=raw_size ..
  have size:raw.length≤U:=by unfold U sum_;omega
  have side:g.V<U ∧ g.H<U:=by unfold U sum_;constructor <;>omega
  obtain ⟨grid,saved⟩:=power_grid limit limit v (memory raw)
  let inner:=chooseWidth limit.up limit.up (Term.var (k:=4) 2).up (interval (.constant 0) lengthT)
  have one:=choose_width limit limit (.var 1) inner v m C grid (show g.V<limit.eval v from lim ▸ side.1)
  have two:=choose_width limit.up limit.up (Term.var (k:=4) 2).up (interval (.constant 0) lengthT)
    (extend v g.V.size) m C
  simp only [Term.lifted] at two
  have raw_:view m 0 raw.length=raw:=by
    apply (view_congr m (memory raw) 0 raw.length (fun j hj=>saved _ (by rw [lim];omega))).trans
    exact memory_view raw
  let z:=extend (extend v g.V.size) g.H.size
  have length_:lengthT.eval z=raw.length:=by
    rw [lengthT,Term.times_value,len];simp only [z,Term.lifted,index_value,Term.plus,Term.eval,Bin.eval];rfl
  have cap:U≤C:=by change U≤limit.eval v+((inc limit).times (inc limit)).eval v;rw [lim];omega
  have out:=output v raw (show 0<limit.eval v from lim ▸ (Nat.zero_le _).trans_lt side.1)
  apply out.trans;apply one.trans;apply (two grid (lim ▸ side.2)).trans
  change text_ (limit.eval v) m C (interval (.constant 0) lengthT) z=raw
  have size__:lengthT.eval z≤limit.eval v:=by rw [length_,lim];exact size
  rw [interval_ _ _ _ _ _ _ size__ (by rw [length_];change 0+raw.length≤C;omega),length_]
  exact raw_
end Paper7.NativeDfsNetwork.BareGraph
#print axioms Paper7.NativeDfsNetwork.BareGraph.restored
