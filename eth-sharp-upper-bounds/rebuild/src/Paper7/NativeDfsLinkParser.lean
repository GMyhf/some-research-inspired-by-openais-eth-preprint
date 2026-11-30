import Paper7.NativeDfsLinkAssembler

/-! Decode the self-delimiting actual chooser response, the caller's
own request and its retained creation directory on the single tape. -/
noncomputable section
namespace Paper7.NativeDfsNetwork.Directory.Creation.Assemble
open NativeDfsControl.Parts NativeDfsNetwork.Directory.File.Named NativeBinary
open NativePhysicalSlots.File NativePhysicalSlots.Stream CircuitLanguages CircuitLanguages.Preparation Relativized
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public

def Instance.metadata (I:Instance):List Bool:=Fields.unary I.B++(Fields.unary I.depth++I.parents)
def Instance.links (I:Instance):List Bool:=Counter.Tagged.pairWord I.geo I.refs
def Instance.answer (I:Instance):List Bool:=Fields.unary I.W++I.links
def Instance.caller (I:Instance) (q:List Bool):List Bool:=Counter.Tagged.pairWord q I.metadata
def Instance.file (I:Instance) (q:List Bool):List Bool:=Counter.Tagged.pairWord I.answer (I.caller q)

structure Work (I:Instance) (b u:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (N C:ℕ):Prop where
  cap:N<C
  bound:N<u.eval v
  grid:Powers m (b.eval v) (u.eval v) C
  dims:2*I.B≤u.eval v ∧ I.depth≤u.eval v ∧ I.W≤u.eval v

theorem Work.lift {I:Instance} {b u:Term k} {v:Fin k→ℕ} {m:ℤ→Bool} {N C:ℕ}
    (w:Work I b u v m N C) (i:ℕ):Work I b.up u.up (extend v i) m N C:=by
  refine ⟨w.cap,?_,?_,?_⟩ <;>simpa only [Term.lifted] using (by first|exact w.bound|exact w.grid|exact w.dims)

def dept (b u W B:Term k) (g r hdr:Span k):Plan k:=tagged hdr (many b.up u.up B.up index W.up g.up r.up (rest hdr))
def storage (b u W:Term k) (g r hdr:Span k):Plan k:=tagged hdr (dept b.up u.up W.up index g.up r.up (rest hdr))
def retained (b u W:Term k) (g r caller:Span k):Plan k:=tagged caller (storage b.up u.up W.up g.up r.up (second caller))
def geometry (b u W:Term k) (geom caller:Span k):Plan k:=tagged geom (retained b.up u.up W.up (first geom) (second geom) caller.up)
def width_ (b u:Term k) (ans caller:Span k):Plan k:=tagged ans (geometry b.up u.up index (rest ans) caller.up)
def decode (b u:Term k) (s:Span k):Plan k:=tagged s (width_ b.up u.up (first s) (second s))

theorem dept_ (I:Instance) (valid:I.Valid) (b u W B:Term k) (g r s:Span k) (v:Fin k→ℕ) (m:ℤ→Bool) (N C:ℕ)
    (w:Work I b u v m N C) (wh:W.eval v=I.W) (bh:B.eval v=I.B) (gs:Has g v m N I.geo) (rs:Has r v m N I.refs)
    (ss:Has s v m N (Fields.unary I.depth++I.parents)):
    text_ (u.eval v) m C (dept b u W B g r s) v=I.result:=by
  have h:=unary_within ss C (u.eval v) w.cap w.bound (many b.up u.up B.up index W.up g.up r.up (rest s))
  have ww:=w.lift I.depth
  apply h.1.trans
  have e:=many_rows I valid b.up u.up B.up index W.up g.up r.up (rest s) (extend v I.depth) m N C
    (gs.lift _) (rs.lift _) h.2 (by simp only [Term.lifted,index_value,bh,wh,and_self]) ww.cap ww.bound ww.grid ww.dims
  simpa only [Term.lifted] using e

theorem storage_ (I:Instance) (valid:I.Valid) (b u W:Term k) (g r s:Span k) (v:Fin k→ℕ) (m:ℤ→Bool) (N C:ℕ)
    (w:Work I b u v m N C) (wh:W.eval v=I.W) (gs:Has g v m N I.geo) (rs:Has r v m N I.refs)
    (ss:Has s v m N I.metadata):text_ (u.eval v) m C (storage b u W g r s) v=I.result:=by
  have h:=unary_within (show Has s v m N (Fields.unary I.B++(Fields.unary I.depth++I.parents)) from ss) C (u.eval v) w.cap w.bound
    (dept b.up u.up W.up index g.up r.up (rest s))
  apply h.1.trans
  have e:=dept_ I valid b.up u.up W.up index g.up r.up (rest s) _ m N C (w.lift _) (by rw [Term.lifted,wh])
    (index_value ..) (gs.lift _) (rs.lift _) h.2
  simpa only [Term.lifted] using e

theorem retained_ (I:Instance) (valid:I.Valid) (q:List Bool) (b u W:Term k) (g r s:Span k) (v:Fin k→ℕ) (m:ℤ→Bool) (N C:ℕ)
    (w:Work I b u v m N C) (wh:W.eval v=I.W) (gs:Has g v m N I.geo) (rs:Has r v m N I.refs)
    (ss:Has s v m N (I.caller q)):text_ (u.eval v) m C (retained b u W g r s) v=I.result:=by
  have h:=pair_within (show Has s v m N (Counter.Tagged.pairWord q I.metadata) from ss) C (u.eval v) w.cap w.bound
    (storage b.up u.up W.up g.up r.up (second s))
  apply h.1.trans
  have e:=storage_ I valid b.up u.up W.up g.up r.up (second s) _ m N C (w.lift _) (by rw [Term.lifted,wh]) (gs.lift _) (rs.lift _) h.2.2
  simpa only [Term.lifted] using e

theorem geometry_ (I:Instance) (valid:I.Valid) (q:List Bool) (b u W:Term k) (s caller:Span k) (v:Fin k→ℕ) (m:ℤ→Bool) (N C:ℕ)
    (w:Work I b u v m N C) (wh:W.eval v=I.W) (main:Has s v m N I.links) (src:Has caller v m N (I.caller q)):
    text_ (u.eval v) m C (geometry b u W s caller) v=I.result:=by
  have h:=pair_within (show Has s v m N (Counter.Tagged.pairWord I.geo I.refs) from main) C (u.eval v) w.cap w.bound
    (retained b.up u.up W.up (first s) (second s) caller.up)
  apply h.1.trans
  have e:=retained_ I valid q b.up u.up W.up (first s) (second s) caller.up _ m N C (w.lift _) (by rw [Term.lifted,wh])
    h.2.1 h.2.2 (src.lift _)
  simpa only [Term.lifted] using e

theorem width_value (I:Instance) (valid:I.Valid) (q:List Bool) (b u:Term k) (s caller:Span k) (v:Fin k→ℕ) (m:ℤ→Bool) (N C:ℕ)
    (w:Work I b u v m N C) (main:Has s v m N I.answer) (src:Has caller v m N (I.caller q)):
    text_ (u.eval v) m C (width_ b u s caller) v=I.result:=by
  have h:=unary_within (show Has s v m N (Fields.unary I.W++I.links) from main) C (u.eval v) w.cap w.bound
    (geometry b.up u.up index (rest s) caller.up)
  apply h.1.trans
  have e:=geometry_ I valid q b.up u.up index (rest s) caller.up _ m N C (w.lift _) (index_value ..) h.2 (src.lift _)
  simpa only [Term.lifted] using e

theorem decoded_file (I:Instance) (valid:I.Valid) (q:List Bool) (b u:Term k) (s:Span k) (v:Fin k→ℕ) (m:ℤ→Bool) (N C:ℕ)
    (w:Work I b u v m N C) (main:Has s v m N (I.file q)):text_ (u.eval v) m C (decode b u s) v=I.result:=by
  have h:=pair_within (show Has s v m N (Counter.Tagged.pairWord I.answer (I.caller q)) from main) C (u.eval v) w.cap w.bound
    (width_ b.up u.up (first s) (second s))
  apply h.1.trans
  have e:=width_value I valid q b.up u.up (first s) (second s) _ m N C (w.lift _) h.2.1 h.2.2
  simpa only [Term.lifted] using e

end Paper7.NativeDfsNetwork.Directory.Creation.Assemble
#print axioms Paper7.NativeDfsNetwork.Directory.Creation.Assemble.decoded_file
