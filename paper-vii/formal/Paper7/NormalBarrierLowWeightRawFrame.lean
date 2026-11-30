import Paper7.NormalBarrierLowWeightRawHeader
import Paper7.NormalBarrierLowWeightIteration
import Paper7.NativeDfsNamedBundle
import Paper7.NativeGraphRawFrame
import Paper7.CircuitBlocksBoundaryPlainPlan

noncomputable section
namespace Paper7.NormalBarrier.LowWeight.Physical.Raw
open CircuitEncoding NativeBinary CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativePhysicalSlots.Stream NativePhysicalSlots.File CircuitBlocks.Boundary.Emit
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat

def midInput (C:Circuit (Fin w)) (d:ℕ):Input:=RawFamily.binarySource (by decide:3≤252) (params C d) (sourceFile C)
def lengthCode (L:Term k):=(L.plus L).plus (.constant 1)
def dims (L W D:Term k):Fin 3→Term k:=![lengthCode L,W,D]
def bundle (L W D:Term k):Plan k:=
  let p:=NativeDfsNetwork.Directory.File.Named.paired (interval (.constant 0) L) (literal [])
  NativeGraphFrame.frame (by decide:3≤252) (fun j=>NativeGraphFrame.unary (by decide) j (dims L W D j)) p

theorem bundled (C:Circuit (Fin w)) (d:ℕ) (L W D:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (cap U:ℕ)
    (len:L.eval v=(ExplicitFile.word C).length) (wi:W.eval v=w) (degree:D.eval v=d)
    (fit:d≤w) (wbound:w≤U) (bound:2*L.eval v+1≤U) (room:L.eval v≤cap) (read_:view m 0 (L.eval v)=ExplicitFile.word C):
    text_ U m cap (bundle L W D) v=Fields.bits (midInput C d):=by
  let q:=ExplicitFile.word C
  have size_:(sourceFile C).length=2*q.length+1:=by simp [sourceFile,ResidueSegments.bytes,ResidueSegments.unary_length,q];omega
  have s:(lengthCode L).eval v=(sourceFile C).length:=by change L.eval v+L.eval v+1=_;rw [size_];change L.eval v=q.length at len;omega
  have values:(fun j=>(dims L W D j).eval v)=params C d:=by funext j;fin_cases j <;>first | exact s | exact wi | exact degree
  have limits:∀j,(dims L W D j).eval v≤U:=by
    intro j;fin_cases j
    · change L.eval v+L.eval v+1≤U;omega
    · exact wi ▸ wbound
    · exact degree ▸ (fit.trans wbound)
  let data:=interval (.constant 0) L;let p:=NativeDfsNetwork.Directory.File.Named.paired data (literal [])
  have got:text_ U m cap data v=q:=(interval_ (.constant 0) L U v m cap (by omega) (by change 0+L.eval v≤cap;omega)).trans read_
  have pack:text_ U m cap p v=sourceFile C:=by
    dsimp only [p];rw [NativeDfsNetwork.Directory.File.Named.makes_pair,got,literal_];rfl
  exact (NativeGraphFrame.framed (by decide:3≤252) (dims L W D) p v m cap U limits).trans (by rw [values,pack];rfl)

def bindDegree (N W B:Term k):Plan k:=
  let L:=N.minus B
  bindField (powerBase N) N L B (bundle L.up W.up index)
theorem degree_read (C:Circuit (Fin w)) (d:ℕ) (N W B:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (cap U:ℕ)
    (wi:W.eval v=w) (width_:B.eval v=Code.width w C.gates) (small:d≤w)
    (grid:Powers m ((powerBase N).eval v) (N.eval v) cap) (money:2*N.eval v+2≤U) (room:(powerBase N).eval v≤cap)
    (data_:Header m (N.eval v) w (Code.width w C.gates) d (ExplicitFile.word C)):
    text_ U m cap (bindDegree N W B) v=Fields.bits (midInput C d):=by
  let L:=N.minus B;let e:=extend v d;let K:=Code.width w C.gates;let q:=ExplicitFile.word C
  have sz:N.eval v=q.length+K:=data_.size_;have range:w+1+K≤q.length:=data_.bound
  have r_:=Code.room w C.gates;change w+C.gates+2<2^K at r_
  have l:L.eval v=q.length:=by change N.eval v-B.eval v=q.length;change B.eval v=K at width_;omega
  have public_:=room;rw [power_base] at public_
  have step_:=field_bind (powerBase N) N L B (bundle L.up W.up index) v m cap U d grid
    (by change B.eval v=K at width_;omega) (by omega) (by omega) (by change B.eval v=K at width_;omega)
    (by change B.eval v=K at width_;rw [width_];omega) (by rw [l,width_];exact data_.degree)
  have tail_:=bundled C d L.up W.up index e m cap U (by rw [Term.lifted,l]) (by rw [Term.lifted,wi])
    (index_value ..) small (by omega) (by rw [Term.lifted,l];omega) (by rw [Term.lifted,l];omega)
    (by rw [Term.lifted,l];exact data_.code)
  exact step_.trans tail_

end Paper7.NormalBarrier.LowWeight.Physical.Raw
#print axioms Paper7.NormalBarrier.LowWeight.Physical.Raw.degree_read

