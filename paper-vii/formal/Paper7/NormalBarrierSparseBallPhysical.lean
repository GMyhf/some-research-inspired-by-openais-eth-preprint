import Paper7.NormalBarrierBallPointFile
import Paper7.NormalBarrierBallScan
import Paper7.NormalBarrierLowWeightRawRequest
import Paper7.BackdoorPhysicalOrdinaryReturn
import Paper7.BackdoorPhysicalCountRoundMaps

namespace Paper7.NormalBarrier.SparsePhysical
open LowWeight LowWeight.Physical CircuitEncoding NativeBinary CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Public Interpreter Flat
open PermissionBareRecordRelation
open CapacityPatternsFinite (volume)

def zeros (xs:List Bool):=xs.map (!·)
theorem bit_zeros (xs:List Bool) (i:ℕ) (hi:i<xs.length):bit (zeros xs) i= !bit xs i:=by
  simp only [zeros,bit,List.getElem?_map,List.getElem?_eq_getElem hi,Option.map_some,Option.getD_some]
def H (s w:Term k):=(maskAt s).plus w
def inverted (b:Term k):Rel (k+1):=.not (.read (b.up.plus index))
def query (s w:Term k):=Point.evaluate s w (H s w) (inverted (maskAt s))
def out (s w:Term k):=Point.outAt s w (H s w)
def job:Family 3:=Scan.code (query (.var 0) (.var 1)) (out (.var 0) (.var 1)) (maskAt (.var 0)) (.var 1) (.var 2)
def value (C:Circuit (Fin w)) (xs:List Bool):=C.eval (inputs w (zeros xs))
def ball (C:Circuit (Fin w)) (d:ℕ):=(states w d).any (value C)

theorem reader (s W:Term k) (v:Fin k→ℕ) (C:Circuit (Fin w)) (size_:s.eval v=(sourceFile C).length) (wid:W.eval v=w):
    Scan.Reader (query s W) (out s W) (maskAt s) W v (initial C) (value C):=by
  let b:=maskAt s;let h:=H s W
  have b_:b.eval v=2+(sourceFile C).length:=by change 2+s.eval v=_;rw [size_]
  have h_:h.eval v=b.eval v+w:=by change b.eval v+W.eval v=_;rw [wid]
  refine ⟨by change 2≤2+s.eval v;omega,?_⟩;intro m xs len held mask
  have length_:xs.length=w:=len.trans wid
  have src:CodeReady C m:=by
    intro i hi
    exact (held (2+i) (by omega) (by change 2+i<b.eval v;omega)).trans ((seeded C).1 i hi)
  have truth (i:ℕ) (hi:i<w):(inverted b).holds (extend v i) m (h.eval v) ↔ bit (zeros xs) i=true:=by
    change (¬((b.up.plus index).eval (extend v i)<h.eval v ∧ m ((b.up.plus index).eval (extend v i))=true))↔_
    have row:(b.up.plus index).eval (extend v i)=b.eval v+i:=by change b.up.eval (extend v i)+index.eval (extend v i)=_;rw [Term.lifted,index_value]
    rw [row,and_iff_right (by omega),mask i (wid ▸ hi),bit_zeros xs i (by omega)]
    simp
  have work:=Point.observed s W h (inverted b) v m C (zeros xs) size_ wid (by simpa [zeros] using length_)
    (by rw [size_,h_,b_];omega) src truth
  exact ⟨work.1,fun i hi=>work.2 i (by change i<b.eval v+W.eval v at hi;omega)⟩

theorem visits_ (C:Circuit (Fin w)) (d:ℕ):
    let m:=initial C;let old:=QuadraticVerifier.RankReduction.Physical.Walsh.Replay.iterateRows (job.rows (params C d)) m
    let B:=volume w d
    (∀i<B-1,old (i+1) 0=false) ∧ old B 0=true ∧ old B 1=ball C d:=by
  let v:=params C d;let s:=((.var 0):Term 3);let W:=((.var 1):Term 3);let D:=((.var 2):Term 3)
  have rd:=reader s W v C rfl rfl
  exact (Scan.evaluated (query s W) (out s W) (maskAt s) W D v (initial C) (value C) rd (seeded C).2.1 (seeded C).2.2.2).2

end Paper7.NormalBarrier.SparsePhysical
#print axioms Paper7.NormalBarrier.SparsePhysical.visits_

