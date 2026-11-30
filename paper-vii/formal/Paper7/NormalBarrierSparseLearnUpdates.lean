import Paper7.NormalBarrierSparseLearnAccess

noncomputable section
namespace Paper7.NormalBarrier.SparseLearner
open LowWeight LowWeight.Physical
open SparseRecognition (Support)
open NativeDfsControl.Files NativeBinary CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem replace_cursor {src:α→Word} {p:α→Case} (H:Access src p) (g:∀i,Cursor (p i).w)
    (fuel:Prints src (fun i=>tally (g i).fuel)) (pos:Prints src (fun i=>tally (g i).pos))
    (count:Prints src (fun i=>tally (g i).terms.length))
    (probe:Prints src (fun i=>[decide ((g i).phase=.probe)])) (pin:Prints src (fun i=>[decide ((g i).phase=.pin)]))
    (zero:Prints src (fun i=>asList (g i).Z)) (one:Prints src (fun i=>asList (g i).O))
    (rec_:Prints src (fun i=>masks (g i).terms)):
    Prints src (fun i=>state (withCursor (p i) (g i))):=by
  apply assemble;refine ⟨?_,probe,pin,H.code,zero,one,rec_⟩
  intro j;fin_cases j <;>first|exact H.number 0|exact H.number 1|exact fuel|exact pos|exact count

theorem zero_flag {src:α→Word} {n:α→ℕ} (f:Prints src (fun i=>tally (n i))):
    Prints src (fun i=>[decide (n i=0)]):=by
  apply (f.ifEmpty (constant src [true]) (constant src [false])).congr
  intro i;simp only [tally,List.length_replicate];by_cases h:n i=0 <;>simp [h]

theorem below {src:α→Word} {a b:α→ℕ} (x:Prints src (fun i=>tally (a i))) (y:Prints src (fun i=>tally (b i))):
    Prints src (fun i=>[decide (a i<b i)]):=by
  apply ((x.both y).then_ (lessThan _ _)).congr
  intro i;simp only [tally,List.length_replicate]

theorem minus1 {src:α→Word} {n:α→ℕ} (f:Prints src (fun i=>tally (n i))):Prints src (fun i=>tally (n i-1)):=by
  apply ((f.both (constant src [true])).then_ (difference _ _)).congr
  intro i;simp only [tally,List.length_replicate,List.length_cons,List.length_nil]

theorem probed {src:α→Word} {a:α→Case} (H:Access src a):
    Prints src (fun i=>state (withCursor (a i) (probeStep (a i).cur))):=by
  apply replace_cursor H (fun i=>probeStep (a i).cur) (H.number 2) (H.number 3) (H.number 4) _ _ H.zero H.one H.rows_
  · apply (constant src [false]).congr;intro i;by_cases z:(a i).w=0 <;>simp [probeStep,z]
  · apply (negated (zero_flag (H.number 0))).congr;intro i;by_cases z:(a i).w=0 <;>simp [probeStep,z,numbers]

theorem pinned {src:α→Word} {a:α→Case} (H:Access src a) (b:α→Bool) (bit:Prints src (fun i=>[b i])):
    Prints src (fun i=>state (withCursor (a i) (pinStep (a i).cur (b i)))):=by
  let g:=fun i=>pinStep (a i).cur (b i)
  have next_:Prints src (fun i=>tally ((a i).cur.pos+1)):=(H.number 3).successor
  have fits:=below next_ (H.number 0)
  have z:=edit (fun i=>⟨(a i).w,(a i).cur.Z,(a i).cur.pos⟩) (H.number 3) H.zero true
  have o:=edit (fun i=>⟨(a i).w,(a i).cur.O,(a i).cur.pos⟩) (H.number 3) H.one true
  apply replace_cursor H g (H.number 2) next_ (H.number 4) _ _ _ _ H.rows_
  · apply (constant src [false]).congr;intro i;by_cases h:(a i).cur.pos+1<(a i).w <;>simp [g,pinStep,h]
  · apply fits.congr;intro i;by_cases h:(a i).cur.pos+1<(a i).w <;>simp [g,pinStep,h,numbers]
  · apply (NativeDfsLeaf.MaskFile.choose bit z H.zero).congr;intro i;cases e:b i <;>simp [g,pinStep,e]
  · apply (NativeDfsLeaf.MaskFile.choose bit H.one o).congr;intro i;cases e:b i <;>simp [g,pinStep,e]

theorem appended {src:α→Word} {a:α→Case} (H:Access src a):Prints src (fun i=>masks (reported (a i).cur)):=by
  apply (H.rows_.append H.one).congr;intro i;simp [reported,masks]

theorem restarted {src:α→Word} {a:α→Case} (H:Access src a):
    Prints src (fun i=>state (withCursor (a i) (fresh (a i).w ((a i).cur.fuel-1) (reported (a i).cur)))):=by
  have cleared:=empty_mask (fun i=>(a i).w) (H.number 0)
  have count:Prints src (fun i=>tally (reported (a i).cur).length):=
    ((H.number 4).successor).congr (fun i=>by simp [reported,numbers])
  exact replace_cursor H _ (minus1 (H.number 2)) (constant src []) count
    (constant src [true]) (constant src [false]) cleared cleared (appended H)

end Paper7.NormalBarrier.SparseLearner
#print axioms Paper7.NormalBarrier.SparseLearner.probed
#print axioms Paper7.NormalBarrier.SparseLearner.pinned
#print axioms Paper7.NormalBarrier.SparseLearner.restarted

