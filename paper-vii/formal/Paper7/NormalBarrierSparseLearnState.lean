import Paper7.NormalBarrierSparseResidualFile
import Paper7.NormalBarrierSparseResidualSemantics
import Paper7.NativeDfsParameterTuple

namespace Paper7.NormalBarrier.SparseLearner
open LowWeight LowWeight.Physical
open SparseRecognition (Support)
open CircuitEncoding NativeDfsControl.Files NativeBinary CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

inductive Phase | probe | pin | confirm deriving DecidableEq,Repr
structure Cursor (w:ℕ) where
  fuel:ℕ
  pos:ℕ
  phase:Phase
  Z:Support w
  O:Support w
  terms:List (Support w)
structure Case where
  w:ℕ
  C:Circuit (Fin w)
  k:ℕ
  cur:Cursor w

def atRow (terms:List (Support w)) (j:ℕ):Support w:=terms[j]?.getD ∅
def masks (terms:List (Support w)):=terms.flatMap asList
theorem of_rows (terms:List (Support w)):SparseResidual.table terms.length (atRow terms)=masks terms:=by
  change (List.range terms.length).flatMap (fun j=>asList (atRow terms j))=terms.flatMap asList
  have get:(List.range terms.length).map (atRow terms)=terms:=by
    apply List.ext_getElem (by simp);intro j hj h
    simp only [List.getElem_map,List.getElem_range,atRow,List.getElem?_eq_getElem h,Option.getD_some]
  rw [←List.flatMap_map,get]
theorem masks_size (terms:List (Support w)):(masks terms).length=terms.length*w:=
  (of_rows terms) ▸ SparseResidual.table_size terms.length (atRow terms)

def found (terms:List (Support w)):=pair (tally terms.length) (masks terms)
def numbers (a:Case):Fin 5→ℕ:=![a.w,a.k,a.cur.fuel,a.cur.pos,a.cur.terms.length]
def bundle (ns:Fin 5→ℕ) (probe pin:Bool) (code z o records:Word):Word:=
  pair (tuple ns) (pair [probe] (pair [pin] (pair code (pair z (pair o records)))))
def state (a:Case):Word:=
  bundle (numbers a) (decide (a.cur.phase=.probe)) (decide (a.cur.phase=.pin))
    (sourceFile a.C) (asList a.cur.Z) (asList a.cur.O) (masks a.cur.terms)
def withCursor (a:Case) (cur:Cursor a.w):Case:=⟨a.w,a.C,a.k,cur⟩
def fresh (w fuel:ℕ) (terms:List (Support w)):Cursor w:=⟨fuel,0,.probe,∅,∅,terms⟩
def firstCursor (w t:ℕ):Cursor w:=fresh w t []
def input (a:Case):Word:=false::state a

end Paper7.NormalBarrier.SparseLearner
#print axioms Paper7.NormalBarrier.SparseLearner.of_rows
#print axioms Paper7.NormalBarrier.SparseLearner.masks_size

