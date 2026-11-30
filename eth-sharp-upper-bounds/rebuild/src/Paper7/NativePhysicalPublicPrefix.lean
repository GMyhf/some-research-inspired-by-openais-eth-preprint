import Paper7.NativePhysicalOriginalFields
import Paper7.NativePhysicalExponentBatch

/-! Compile the complete original public packet prefix from the
physical layout. The same monic coefficient bytes are copied into
the source-product bank, without a second coefficient input. -/
namespace Paper7.NativePhysicalSlots.File
open NativeBinary ModeLabels SelectedRows NativeMoment NativeOriginalSourceFactors NativePackets
open NativeOriginalFilteredMoment NativeWordJet NativePacketPublicSource FinitePrecision
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Stream
open PermissionJetRingRegisters PermissionJetProductCell PermissionCompanionPolynomial Polynomial
open scoped Polynomial

def payloadBytes (l:Lane (Term j)) (s:ModeBank (Term j)) (count coeff clen:Term j):Plan j:=
  .seq (interval (.constant 0) count) (.seq (slotWords l false) (.seq (slotBits l false)
    (.seq (interval (symbolAddr l.labels l.a l.packet l.d false) (.constant 6))
    (.seq (interval (symbolAddr l.labels l.a l.packet l.d true) (.constant 6))
    (.seq (modeRows l s) (.seq (interval coeff clen) (.seq (slotWords l true) (slotBits l true))))))))

theorem physical_symbols (l:Lane (Term j)) (U:ℕ) (v:Fin j→ℕ) (m:ℤ→Bool) (C:ℕ)
    (e:Locations a B E) (Y X:Fin E→Bool) (z:Pairs a B) (p:Fin B) (d:Fin a) (g:Fin 64)
    (h:Located (l.val v) m C e Y X z p d g) (size:6≤U) (b:Bool):
    text_ U m C (interval (symbolAddr l.labels l.a l.packet l.d b) (.constant 6)) v=(BitStream.low 6 (z p b d).val []).reverse:=by
  have av:l.a.eval v=a:=h.slot;have pv:l.packet.eval v=p.val:=h.packet;have dv:l.d.eval v=d.val:=h.layer
  have addr_:(symbolAddr l.labels l.a l.packet l.d b).eval v=l.labels.eval v+6*(p.val*(2*a)+2*d.val+b.toNat):=by rw [sym_addr,av,pv,dv]
  have near:2*d.val+b.toNat<2*a:=by have:=d.isLt;cases b <;>simp only [Bool.toNat_false,Bool.toNat_true] <;>omega
  have reach:p.val*(2*a)+2*d.val+b.toNat+1≤B*(2*a):=by
    have h:=Nat.mul_le_mul_right (2*a) p.isLt;rw [Nat.succ_mul] at h;omega
  have room:=h.labelsRoom
  change l.labels.eval v+(words z).length≤C at room
  rw [words_length,Nat.mul_comm (B*(2*a)) 6] at room
  have br:=Nat.mul_le_mul_left 6 reach
  rw [Nat.mul_add,Nat.mul_one] at br
  rw [interval_ _ _ _ _ _ _ size (by rw [addr_];change l.labels.eval v+6*(p.val*(2*a)+2*d.val+b.toNat)+6≤C;omega),
    addr_,UniversalGenerator.big_list _ _ (z p b d).isLt]
  exact symbol_field z p d b m _ h.labels

theorem payload_written (l:Lane (Term j)) (s:ModeBank (Term j)) (cnt cf clen:Term j) (U:ℕ) (v:Fin j→ℕ) (m:ℤ→Bool) (C H:ℕ)
    (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell a B E K:ℕ} (arg:NativeWords.Word (NativeOrder.Coeff f ell) w)
    (e:Locations a B E) (Y X:Fin E→Bool) (z:Pairs a B) (p:Fin B) (d:Fin a) (g:Fin 64)
    (β:Address (symbols z d) d.val K) (h:Located (l.val v) m C e Y X z p d g) (source:Modes (s.val v) m C z d β H)
    (groups:64≤U) (full:2^a≤U) (modes:K≤U) (width_:H≤U)
    (fits:cnt.eval v≤min U C)
    (data:view m 0 (cnt.eval v)=payloadFile f hm degree arg)
    (cfits:cf.eval v+clen.eval v≤C) (sized:clen.eval v≤U)
    (coeff:view m (cf.eval v) (clen.eval v)=coefficientFile (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f)):
    let P:=fromEdges e;let sym:=symbols z d;let L:=P.tile sym d.val
    text_ U m C (payloadBytes l s cnt cf clen) v=publicFile f hm degree L sym β p g (P.order sym d.val p g) (inputBits e z p d g Y X) arg H 5:=by
  obtain ⟨col,x,row,y⟩:=original_fields l U v m C e Y X z p d g h full
  have labels:=physical_symbols l U v m C e Y X z p d g h (by omega)
  have md:=mode_rows l s U v m C H e Y X z p d g β h source groups modes ((Nat.pow_le_pow_right (by decide) d.isLt).trans full) width_
  have P:=interval_ (.constant 0) cnt U v m C (fits.trans (min_le_left ..)) (by change 0+cnt.eval v≤C;rw [Nat.zero_add];exact fits.trans (min_le_right ..))
  have F:=interval_ cf clen U v m C sized cfits
  have copy:text_ U m C (interval (.constant 0) cnt) v=payloadFile f hm degree arg:=P.trans data
  dsimp only;rw [payloadBytes];simp only [text_,copy,col,x,labels,md,F,coeff,row,y,publicFile,commonFile,NativeSourceProduct.sourceFile,List.append_assoc]
  rfl

end Paper7.NativePhysicalSlots.File
#print axioms Paper7.NativePhysicalSlots.File.payload_written
