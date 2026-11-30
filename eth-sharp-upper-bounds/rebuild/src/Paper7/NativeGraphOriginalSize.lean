import Paper7.NativeGraphQueryOriginal

/-! Exact byte length of the single bare source used by the oracle
machine, including every parameter token and each real mode field. -/
namespace Paper7.NativeGraphQuery
open NativeGraphLabels NativeGraphTrial NativePhysicalSlots.Packing NativePhysicalSlots NativePhysicalSlots.File NativePacketPublicSource NativeBinary
open ModeLabels SelectedRows FinitePrecision NativePackets Polynomial
open WordSimulation.MultiTape CounterCode.Stmt.Emitter
open scoped Polynomial

def fieldSum (v:Fin k→ℕ):(j:ℕ)→j≤k→ℕ
  | 0,_=>0
  | j+1,h=>fieldSum v j (by omega)+v ⟨j,h⟩

theorem field_sum (v:Fin k→ℕ) (j:ℕ) (h:j≤k):(RawFamily.header v j h).length=fieldSum v j h:=by
  induction j with
  | zero=>rfl
  | succ j ih=>simp only [RawFamily.header,fieldSum,List.length_append,List.length_replicate,ih]

theorem wire_size (hk:k≤252) (v:Fin k→ℕ) (xs:List Bool):
    (RawFamily.binarySource hk v xs).1=8*(fieldSum v k le_rfl+xs.length+1):=by
  change (RawFamily.file v xs).length*8=_
  simp only [RawFamily.file,List.length_append,List.length_map,List.length_singleton,field_sum];ring

theorem original_size (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell a E V B K:ℕ} (arg:NativeWords.Word (NativeOrder.Coeff f ell) w) (x:Fin E→Fin V) (y:Fin E→Fin B) (Y X:Fin E→Bool)
    (p:Fin (packets (graphTag x y a))) (d:Fin a) (g:Fin 64) (β:Address (symbols (labels (graphTag x y a)) d) d.val K)
    (t:Word (a+1)) (q i:ℕ):
    let v:=given E V B a w ell n d.val K p.val g.val t.val q i;let P:=packets (graphTag x y a)
    (original f hm degree arg x y Y X p d g β t q i).1=
    8*(fieldSum v 14 le_rfl+E*(V.size+B.size+2)+(ell+1)*(n+1)*w+P*2^(d.val+1)*K*w.size+1):=by
  let pay:=payloadFile f hm degree arg
  have len:pay.length=(ell+1)*(n+1)*w:=(payload_layout f hm degree arg (memory pay) (memory_view pay)).1
  change (RawFamily.binarySource _ _ (originalBits _ pay _)).1=_
  rw [wire_size];simp only [originalBits,List.length_append,raw_size,len,addressFile,NativeSourceProduct.exponent_length];ring
end Paper7.NativeGraphQuery
#print axioms Paper7.NativeGraphQuery.original_size
