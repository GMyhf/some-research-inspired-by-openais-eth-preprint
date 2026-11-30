import Paper7.MainUniformRaster

/-! The moving row and column counters operate on the same original
record. Each visit reads one output bit and advances only its physical
bounded cursor. -/
noncomputable section
namespace Paper7.UniformStream.Raster
open NativeDfsControl NativeDfsControl.Files
open NativeDfsLeaf.MaskFile (mask)
abbrev Rows {α:Type} (w:α→ℕ):=Σp,Fin (2^w p)
abbrev Visits {α:Type} (w h:α→ℕ):=Live (fun p=>count (w p) (h p))

theorem worker {α:Type} (s:α→Word) (w h:α→ℕ) (words_:α→ℕ→Word)
    (height:Prints s (fun p=>tally (h p)))
    (rows_:Prints (fun j:Rows w=>request s w j.1 j.2.val) (fun j=>words_ j.1 j.2.val))
    (sizes:∀p i,i<2^w p→(words_ p i).length=h p+1):
    Prints (fun j:Visits w h=>state s w h j.1 j.2.val)
      (fun j=>sample words_ h j.1 j.2.val::decide (j.2.val+1=count (w j.1) (h j.1))::state s w h j.1 (j.2.val+1)):=by
  let src:=fun j:Visits w h=>state s w h j.1 j.2.val
  let rr:=fun j:Visits w h=>row (h j.1) j.2.val
  let cc:=fun j:Visits w h=>col (h j.1) j.2.val
  let id_:=fun j:Visits w h=>(⟨j.1,⟨rr j,row_lt j.2.isLt⟩⟩:Rows w)
  let live:=fun j:Visits w h=>(⟨w j.1,rr j,row_lt j.2.isLt⟩:NativeDfsLeaf.MaskFile.Cursor)
  have req:Prints src (fun j=>request s w j.1 (rr j)):=(copy src).first
  have hdr:Prints src (fun j=>s j.1):=req.first
  have bank:Prints src (fun j=>mask (w j.1) (rr j)):=req.second
  have coord:Prints src (fun j=>tally (cc j)):=(copy src).second
  have localH:=hdr.then_ (height.reindex Sigma.fst)
  have last_:Prints src (fun j=>[decide (cc j=h j.1)]):=by
    have diff:Prints src (fun j=>tally (h j.1-cc j)):=
      ((localH.both coord).then_ (difference _ _)).congr (fun i=>by simp only [tally,List.length_replicate,Function.comp_apply])
    apply (diff.ifEmpty (constant src [true]) (constant src [false])).congr
    intro j;have le_:cc j≤h j.1:=col_le ..;by_cases edge:cc j=h j.1
    · simp [tally,edge]
    · have ne:h j.1-cc j≠0:=by omega
      simp only [tally,List.length_replicate,ne,edge,if_false,decide_false]
  let value:=fun j:Visits w h=>words_ j.1 (rr j)
  have record_:Prints src value:=req.then_ (rows_.reindex id_)
  have test:=read_bit src cc value coord record_ (by
    intro j;have e:cc j≤h j.1:=col_le ..;rw [show (value j).length=h j.1+1 from sizes _ _ (row_lt j.2.isLt)];omega)
  have adv:=bank.then_ (NativeDfsLeaf.MaskFile.advanced.reindex live)
  let ov:=fun j:Visits w h=>decide (rr j+1=2^w j.1)
  let fresh:=fun j:Visits w h=>mask (w j.1) (rr j+1)
  have flag:Prints src (fun j=>[ov j]):=adv.then_ (NativeDfsLeaf.MaskFile.takeBit ov fresh)
  have update:Prints src fresh:=adv.then_ (dropOne ov fresh)
  have left_:=flag.append ((hdr.both update).both (constant src []))
  have right_:=((req.both coord.successor).tag false)
  have choose_:=NativeDfsLeaf.MaskFile.choose last_ left_ right_
  apply (test.append choose_).congr;intro j
  have ij:=step (h j.1) j.2.val
  have end_:=done_iff j.2.isLt
  by_cases edge:cc j=h j.1
  · change col (h j.1) j.2.val=h j.1 at edge
    rw [if_pos edge] at ij
    have rp:=congrArg Prod.fst ij;have cp:=congrArg Prod.snd ij
    dsimp only at rp cp
    change [sample words_ h j.1 j.2.val]++(if decide (col (h j.1) j.2.val=h j.1) then _ else _)=_
    rw [decide_eq_true edge,if_pos rfl]
    simp only [List.cons_append,List.nil_append,ov,fresh,rr,request,state,←rp,←cp,
      end_,edge,true_and,tally,List.replicate_zero]
  · change col (h j.1) j.2.val≠h j.1 at edge
    rw [if_neg edge] at ij
    have rp:=congrArg Prod.fst ij;have cp:=congrArg Prod.snd ij
    dsimp only at rp cp
    change [sample words_ h j.1 j.2.val]++(if decide (col (h j.1) j.2.val=h j.1) then _ else _)=_
    rw [decide_eq_false edge,if_neg (by decide:false≠true)]
    simp only [List.singleton_append,rr,cc,state,←rp,←cp,end_,edge,false_and,decide_false]

end Paper7.UniformStream.Raster
#print axioms Paper7.UniformStream.Raster.worker
