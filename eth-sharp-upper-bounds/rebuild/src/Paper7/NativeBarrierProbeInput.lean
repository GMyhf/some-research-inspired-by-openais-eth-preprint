import Paper7.NativeBarrierProbeCompact
import Paper7.NativeDfsProbeSequence

/-! A probe index is read as an ordinary public field. The machine
overwrites the operand with that actual field point while preserving
all switch bits and every original monic coefficient. -/
namespace Paper7.NativeBarrierProbeInput
open NativeBinary FinitePrecision PermissionJetRingRegisters PermissionCoordinateInput PermissionCompanionPolynomial
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat CircuitLanguages ReductionLanguages Polynomial
open scoped Polynomial

def params (w ell n h L t i:ℕ):Fin 7→ℕ:=![w,ell,n,h,L,t,i]
def dimension:Term 7:=(Term.var 2).plus (.constant 1)
def start:Term 7:=(Term.constant 2).times (.var 3)
def size_:Term 7:=NativeJetStore.sizeT (.var 0) (.var 1) dimension
def length_:Term 7:=(start.plus size_).plus ((Term.var 0).times dimension)
def device:Family 7:=NativeDfsProbe.stage (.var 0) (.var 1) dimension (.var 6) start length_

theorem replaced (w ell n h L t i:ℕ) (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic)
    (degree:f.natDegree=n+1) (bs:List Bool) (size:bs.length=2*h) (small:i<2^(n+1)):
    let v:=params w ell n h L t i
    let c:=TruncatedProbeMenu.reduce w∘coeffs (n:=n) f
    let xs:=NativeJetBinaryPower.sourceFile ell (array f hm degree (0:AlgebraWord f w ell)) c bs
    view (rows 0 (memory xs) (device.rows v)) 0 (length_.eval v)=
      NativeJetBinaryPower.sourceFile ell (array f hm degree (NativeDfsProbe.node f (n+1) w ell i)) c bs:=by
  let v:=params w ell n h L t i
  let c:=TruncatedProbeMenu.reduce w∘coeffs (n:=n) f
  let X:=xBlock w ell (n+1) (array f hm degree (0:AlgebraWord f w ell))
  let Y:=words w (n+1) (fun j=>if hj:j<n+1 then c ⟨j,hj⟩ else 0)
  let xs:=bs++(X++Y)
  let m:=memory xs
  let S:=NativeJetStore.size w ell (n+1)
  let C:=2*h+S+w*(n+1)
  let out:=rows 0 m (device.rows v)
  have ss:size_.eval v=S:=by simp only [size_,NativeJetStore.sizeT,Term.times_value];rfl
  have cap:length_.eval v=C:=by
    change start.eval v+size_.eval v+((Term.var 0).times dimension).eval v=_
    rw [ss,Term.times_value]
    change ((Term.constant 2).times (Term.var 3)).eval v+S+w*(n+1)=C
    rw [Term.times_value];rfl
  have st:start.eval v=2*h:=by rw [start,Term.times_value];rfl
  have xlen:X.length=S:=(bytes ..).trans (Nat.mul_comm ..)
  have ylen:Y.length=w*(n+1):=(bytes ..).trans (Nat.mul_comm ..)
  have nval:NativeDfsProbe.node f (n+1) w ell i=
      PermissionModulusUnitDifference.sample f (n+1) w ell ⟨i,small⟩:=by
    simp only [NativeDfsProbe.node,Nat.mod_eq_of_lt small]
  have stage:=NativeDfsProbe.filled f hm degree (.var 0) (.var 1) dimension (.var 6) start length_ v m
    ⟨i,small⟩ rfl rfl (by rw [st,cap];change 2*h+S≤C+1;unfold C;omega)
  change (∀j:ℕ,j≤length_.eval v → (j<start.eval v∨start.eval v+S≤j) → out j=m j) ∧
    rep f hm degree out (start.eval v) (PermissionModulusUnitDifference.sample f (n+1) w ell ⟨i,small⟩) at stage
  rw [st,cap,←nval] at stage
  obtain ⟨source,tail⟩:=view_split m 0 bs (X++Y) (memory_view xs)
  obtain ⟨_,coeff⟩:=view_split m (0+bs.length) X Y tail
  simp only [Nat.zero_add,size,xlen,ylen] at source coeff
  have low:view out 0 (2*h)=bs:=(view_congr out m 0 (2*h) (fun j hj=>by
    simpa only [Nat.zero_add] using stage.1 j (by unfold C;omega) (Or.inl hj))).trans source
  have high:view out (2*h+S) (w*(n+1))=Y:=(view_congr out m _ _ (fun j hj=>stage.1 _
    (by unfold C;omega) (Or.inr (Nat.le_add_right ..)))).trans coeff
  have mid:=NativeJetArrayFile.represented f hm degree out (2*h) _ stage.2
  dsimp only
  change view out 0 (length_.eval v)=bs++(_++Y)
  rw [cap,view_append,view_append,Nat.zero_add,Nat.zero_add,low,mid,high]
  rw [List.append_assoc]

theorem ordinary:
    ∃D:Decider,∃o:Fin D.k,∃F:Input→Input,∃C d:ℕ,
      Preparation.PrintsWithin D o F (fun n=>C*(n+1)^d) ∧
      ∀(w ell n h L t i:ℕ) (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic)
        (degree:f.natDegree=n+1) (bs:List Bool),bs.length=2*h→i<2^(n+1)→
        let c:=TruncatedProbeMenu.reduce w∘coeffs (n:=n) f
        Fields.bits (F (RawFamily.binarySource (by decide:7≤252) (params w ell n h L t i)
          (NativeJetBinaryPower.sourceFile ell (array f hm degree (0:AlgebraWord f w ell)) c bs)))=
          NativeJetBinaryPower.sourceFile ell (array f hm degree (NativeDfsProbe.node f (n+1) w ell i)) c bs:=by
  obtain ⟨D,o,F,C,d,time,correct⟩:=PermissionExposedSliceFile.ordinary device (by decide:7≤252) (.constant 0) length_
  refine ⟨D,o,F,C,d,time,?_⟩
  intro w ell n h L t i f hm degree bs len room
  exact (correct ..).trans (replaced w ell n h L t i f hm degree bs len room)

end Paper7.NativeBarrierProbeInput
#print axioms Paper7.NativeBarrierProbeInput.ordinary
