import Paper7.NativePhysicalGraphQueryRows
import Paper7.NativePhysicalStreamFile

/-! A fixed ordinary machine starts on the original physical edge
and packet files, discovers every derived dimension, and returns all
seven tracks of the actual canonical predicate input at head zero. -/
namespace Paper7.NativePhysicalSlots.File
open NativeBinary ModeLabels SelectedRows NativePackets NativePacketPublicSource FinitePrecision
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Flat Interpreter BooleanTree Stream
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages PermissionExposedPublicPowers Polynomial
open scoped Polynomial

noncomputable def graphSource (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell a B E K:ℕ} (arg:NativeWords.Word (NativeOrder.Coeff f ell) w) (e:Locations a B E) (Y X:Fin E→Bool)
    (z:Pairs a B) (p:Fin B) (d:Fin a) (g:Fin 64) (β:Address (symbols z d) d.val K) (t:Word (a+1)) (q i:ℕ):Input:=
  RawFamily.binarySource (by decide:13≤252) (sourceDims w ell n a B E d.val K p.val g.val t.val q i)
    (completeInput f hm degree arg e Y X z d β)

set_option maxHeartbeats 600000 in
theorem graph_printed:∃D:Decider,∃o:Fin D.k,∃run_:Input→Input,∃A b:ℕ,PrintsWithin D o run_ (fun x=>A*(x+1)^b) ∧
    ∀(f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell a B E K:ℕ} (arg:NativeWords.Word (NativeOrder.Coeff f ell) w) (e:Locations a B E) (Y X:Fin E→Bool)
    (z:Pairs a B) (p:Fin B) (d:Fin a) (g:Fin 64) (β:Address (symbols z d) d.val K) (t:Word (a+1)) (q i:ℕ),2^a≤E+1→
    let P:=fromEdges e;let sym:=symbols z d;let L:=P.tile sym d.val
    let params:=NativePacketThreshold.values (actual P sym w ell n d.val K t p g) q i
    let pre:=publicFile f hm degree L sym β p g (P.order sym d.val p g) (inputBits e z p d g Y X) arg w.size 5
    run_ (graphSource f hm degree arg e Y X z p d g β t q i)=NativeBoolean.ParameterStream.binarySource (by decide:19≤123) params pre:=by
  let b:=reserve dx;let F:=PermissionExposedPublicPowers.family b b;let end_:=top b b
  obtain ⟨D,o,run_,A,h,price,contents⟩:=Stream.physical (by decide:13≤252) F script b end_
  refine ⟨D,o,run_,A,h,price,?_⟩;intro f hm n degree w ell a B E K arg e Y X z p d g β t q i fits
  let v:=sourceDims w ell n a B E d.val K p.val g.val t.val q i;let U:=budget w ell n a B E d.val K p.val g.val t.val q i
  let xs:=completeInput f hm degree arg e Y X z d β;let m:=rows 0 (memory xs) (F.rows v);let C:=end_.eval v
  have be:b.eval v=U:=raw_budget ..
  have cap:U≤C:=by change U≤b.eval v+((inc b).times (inc b)).eval v;rw [be];omega
  obtain ⟨grid,prior⟩:=power_grid b b v (memory xs)
  change Powers m (b.eval v) (b.eval v) C at grid;rw [be] at grid
  change agree (b.eval v) m (memory xs) at prior;rw [be] at prior
  obtain ⟨room,B_,w_,K_,big,half_,_⟩:=ceilings w ell n a B E d.val K p.val g.val t.val q i fits d.isLt
  have visit:=discovered b b (dx 4) (dx 0) (dx 7) (dx 3) (dx 6) target v m C (by rwa [be]) (by rw [be];exact B_)
    (by rw [be];exact w_) (by rw [be];exact K_) (by rw [be];exact big) (by rw [be];exact half_)
  have proof:=physical_target f hm degree arg e Y X z p d g β t q i fits m C cap grid prior
  have read_:=contents v xs (by rw [be];exact (Nat.two_pow_pos a).trans big)
  rw [be] at read_ visit
  have all_:=read_.trans (visit.trans proof)
  have val:=congrArg Fields.word all_
  simpa only [Fields.word_bits] using val

end Paper7.NativePhysicalSlots.File
#print axioms Paper7.NativePhysicalSlots.File.graph_printed
