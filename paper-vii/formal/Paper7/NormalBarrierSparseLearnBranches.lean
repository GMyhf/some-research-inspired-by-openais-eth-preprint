import Paper7.NormalBarrierSparseLearnState
import Paper7.NormalBarrierSparseLearnWrite

namespace Paper7.NormalBarrier.SparseLearner
open LowWeight LowWeight.Physical
open SparseRecognition (Support)
open NativeDfsControl.Files NativeBinary CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
def testZ (s:Cursor w):=if s.phase=.pin then changeSet s.Z s.pos true else s.Z
def radius (a:Case):=if a.cur.phase=.confirm then 0 else a.k
def query (a:Case):Input:=SparseResidual.request a.C (testZ a.cur) a.cur.O a.cur.terms.length (radius a) (atRow a.cur.terms)
def flag (a:Case):Bool:=SparseResidual.testValue a.C (testZ a.cur) a.cur.O a.cur.terms.length (radius a) (atRow a.cur.terms)
inductive Signal (w:ℕ) where
  | live (c:Cursor w)
  | done_ (terms:List (Support w))
def encode (a:Case):Signal a.w→Word
  | .live c=>false::state (withCursor a c)
  | .done_ ts=>true::found ts

def pinStep (s:Cursor w) (bit:Bool):Cursor w:=
  {s with pos:=s.pos+1,phase:=if s.pos+1<w then .pin else .confirm,
          Z:=if bit then changeSet s.Z s.pos true else s.Z,
          O:=if bit then s.O else changeSet s.O s.pos true}
def probeStep (s:Cursor w):Cursor w:={s with phase:=if w=0 then .confirm else .pin}
def reported (s:Cursor w) :=s.terms++[s.O]
def advance (s:Cursor w) (bit:Bool):Signal w:=
  match s.phase with
  | .probe=>if s.fuel=0 then .done_ s.terms else if bit then .live (probeStep s) else .done_ s.terms
  | .pin=>.live (pinStep s bit)
  | .confirm=>if bit then
      if s.fuel≤1 then .done_ (reported s) else .live (fresh w (s.fuel-1) (reported s))
    else .done_ []
def next (a:Case):=advance a.cur (flag a)
def output (a:Case):Word:=encode a (next a)
def response (a:Case):Word:=pair [flag a] (input a)

end Paper7.NormalBarrier.SparseLearner
#print axioms Paper7.NormalBarrier.SparseLearner.advance

