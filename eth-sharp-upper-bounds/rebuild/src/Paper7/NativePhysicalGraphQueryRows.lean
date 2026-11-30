import Paper7.NativePhysicalDimHeader
import Paper7.NativePhysicalSourceWindows

/-! The public geometry, original argument, and single mode address
determine all real bytes of the original packet query. The proof
reads these sources after the genuine dyadic precomputation. -/
namespace Paper7.NativePhysicalSlots.File
open NativeBinary ModeLabels SelectedRows NativeMoment NativePackets NativePacketPublicSource
open NativeWordJet FinitePrecision WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Flat Interpreter BooleanTree Stream
open PermissionCoordinateInput PermissionJetRingRegisters PermissionJetProductCell PermissionCompanionPolynomial Polynomial
open scoped Polynomial

theorem physical_target (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell a B E K:ℕ} (arg:NativeWords.Word (NativeOrder.Coeff f ell) w) (e:Locations a B E) (Y X:Fin E→Bool)
    (z:Pairs a B) (p:Fin B) (d:Fin a) (g:Fin 64) (β:Address (symbols z d) d.val K) (t:Word (a+1)) (q i:ℕ)
    (fits:2^a≤E+1) (m:ℤ→Bool) (C:ℕ):
    let v:=env w ell n a B E d.val K p.val g.val t.val q i
    let U:=budget w ell n a B E d.val K p.val g.val t.val q i
    let xs:=completeInput f hm degree arg e Y X z d β
    let P:=fromEdges e;let s:=symbols z d;let L:=P.tile s d.val
    let params:=NativePacketThreshold.values (actual P s w ell n d.val K t p g) q i
    let pre:=publicFile f hm degree L s β p g (P.order s d.val p g) (inputBits e z p d g Y X) arg w.size 5
    U≤C→Powers m U U C→agree U m (memory xs)→text_ U m C target v=
      CircuitLanguages.Fields.bits (NativeBoolean.ParameterStream.binarySource (by decide:19≤123) params pre):=by
  let v:=env w ell n a B E d.val K p.val g.val t.val q i;let U:=budget w ell n a B E d.val K p.val g.val t.val q i
  let xs:=completeInput f hm degree arg e Y X z d β
  let D:=(ell+1)*(n+1)*w;let G:=E*edgeWidth a B;let Z:=B*(2*a)*6;let A:=w.size*K*2^(d.val+1)*B
  dsimp only;intro total grid prior
  have all_:=ceilings w ell n a B E d.val K p.val g.val t.val q i fits d.isLt
  obtain ⟨large,pk,_,km,side_,_,charged⟩:=all_
  change 64+2*2^a+w+ell+n+K+q+i<U at large
  change B<U at pk;change K<U at km;change 2^a<U at side_;change D+G+Z+A≤U at charged
  have width_:B.size≤B:=Nat.size_le.mpr Nat.lt_two_pow_self
  have hwidth:w.size≤w:=Nat.size_le.mpr Nat.lt_two_pow_self
  have aSmall:a≤2^a:=Nat.lt_two_pow_self.le
  have hit:xs.length≤U:=by change (completeInput ..).length≤_;rw [input_length];exact charged
  obtain ⟨data,coeff,graph,labels,ex⟩:=actual_windows f hm degree arg e Y X z d β m U hit prior
  obtain ⟨lanes_,modes_,pay_,co_,clen_⟩:=frame w ell n a B E d.val K p.val g.val t.val q i
  change lanes.val v=⟨U,U,D,D+G,B.size,a,E,p.val,d.val,g.val,2^a⟩ at lanes_
  change modeBank.val v=⟨D+G+Z,w.size,K,2^(d.val+1)⟩ at modes_
  change payloadEnd.eval v=D at pay_;change coefficientAt.eval v=ell*(n+1)*w at co_;change ending.eval v=(n+1)*w at clen_
  have h:Located (lanes.val v) m C e Y X z p d g:=by
    rw [lanes_]
    constructor
    · exact grid
    all_goals first | rfl | skip
    · change max (max B.size a) (max p.val (2^a))≤U
      exact max_le (max_le (width_.trans pk.le) (aSmall.trans side_.le)) (max_le (p.isLt.le.trans pk.le) side_.le)
    · change 64≤U;omega
    · change D+(geometry e Y X).length≤C;rw [graph_length];change D+G≤C;omega
    · exact graph
    · change D+G+(words z).length≤C;rw [words_length];change D+G+Z≤C;omega
    · exact labels
  have src:Modes (modeBank.val v) m C z d β w.size:=by
    rw [modes_];refine ⟨rfl,rfl,rfl,?_,ex⟩
    change D+G+Z+(addressFile z d β w.size).length≤C;rw [addressFile,NativeSourceProduct.exponent_length];change D+G+Z+A≤C;omega
  have coeffEnd:ell*(n+1)*w+(n+1)*w=D:=by unfold D;ring
  have clen_le:(n+1)*w≤D:=coeffEnd ▸ Nat.le_add_left _ _
  apply packaged
  · intro j
    have rep:=header_ lanes headDims U v m C e Y X z p d g h side_.le (head_bound e z p d g w ell n K t q i fits) j
    dsimp only at rep
    rw [show v=env w ell n a B E d.val K p.val g.val t.val q i from rfl,identified e z p d g w ell n K t q i] at rep
    exact rep
  · apply payload_written lanes modeBank payloadEnd coefficientAt ending U v m C w.size f hm degree arg e Y X z p d g β h src
      (by omega) side_.le km.le (by omega)
    · rw [pay_];exact le_min (by omega) (by omega)
    · rw [pay_];exact data
    · rw [co_,clen_,coeffEnd];omega
    · rw [clen_];omega
    · rw [co_,clen_];exact coeff

end Paper7.NativePhysicalSlots.File
#print axioms Paper7.NativePhysicalSlots.File.physical_target
