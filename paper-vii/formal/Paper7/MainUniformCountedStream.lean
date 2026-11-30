import Paper7.MainUniformRasterEmitter
import Paper7.NativeValueTotalFile

/-! Stream exactly an input-dependent number of fixed-size records.
The current row has a little-endian binary index. The terminal-row
test runs on the real source and index and may stop inside the cube. -/
noncomputable section
namespace Paper7.MainUniform.Range
open NativeDfsControl NativeDfsControl.Files UniformStream UniformStream.Raster
open NativeDfsLeaf.MaskFile (mask)
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def visits (n h:ℕ):ℕ:=n*(h+1)
abbrev Indices {α:Type} (n:α→ℕ):=Σp,Fin (n p)
abbrev Grid {α:Type} (n h:α→ℕ):=UniformStream.Live (fun p=>visits (n p) (h p))
theorem row_bound {z h n:ℕ} (live:z<visits n h):row h z<n:=(Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr live
theorem complete_iff {n h z:ℕ} (live:z<visits n h):
    z+1=visits n h ↔ col h z=h ∧ row h z+1=n:=by
  have J:=step h z;have before:=row_bound live
  have final_:row h (visits n h)=n:=Nat.mul_div_cancel _ (Nat.succ_pos _)
  constructor
  · intro end_;rw [end_,final_] at J
    split at J
    · exact ⟨by assumption,congrArg Prod.fst J⟩
    · have eq_:row h z=n:=congrArg Prod.fst J;omega
  · rintro ⟨col_,row_⟩
    have e:=Nat.mod_add_div z (h+1)
    change col h z+(h+1)*row h z=z at e
    rw [col_] at e;rw [visits,←row_,Nat.succ_mul];nlinarith only [e]

theorem worker {α:Type} (s:α→Word) (w h n:α→ℕ) (words_:α→ℕ→Word)
    (cap:∀p,n p≤2^w p)
    (height:Prints s (fun p=>tally (h p)))
    (rows_:Prints (fun j:Indices n=>request s w j.1 j.2.val) (fun j=>words_ j.1 j.2.val))
    (lastRow:Prints (fun j:Indices n=>request s w j.1 j.2.val) (fun j=>[decide (j.2.val+1=n j.1)]))
    (sizes:∀p i,i<n p→(words_ p i).length=h p+1):
    Prints (fun j:Grid n h=>state s w h j.1 j.2.val)
      (fun j=>sample words_ h j.1 j.2.val::decide (j.2.val+1=visits (n j.1) (h j.1))::state s w h j.1 (j.2.val+1)):=by
  let src:=fun j:Grid n h=>state s w h j.1 j.2.val
  let rr:=fun j:Grid n h=>row (h j.1) j.2.val
  let cc:=fun j:Grid n h=>col (h j.1) j.2.val
  let id_:=fun j:Grid n h=>(⟨j.1,⟨rr j,row_bound j.2.isLt⟩⟩:Indices n)
  let live:=fun j:Grid n h=>(⟨w j.1,rr j,(row_bound j.2.isLt).trans_le (cap j.1)⟩:NativeDfsLeaf.MaskFile.Cursor)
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
  let value:=fun j:Grid n h=>words_ j.1 (rr j)
  have record_:Prints src value:=req.then_ (rows_.reindex id_)
  have test:=read_bit src cc value coord record_ (by
    intro j;have e:cc j≤h j.1:=col_le ..;rw [show (value j).length=h j.1+1 from sizes _ _ (row_bound j.2.isLt)];omega)
  have adv:=bank.then_ (NativeDfsLeaf.MaskFile.advanced.reindex live)
  let ov:=fun j:Grid n h=>decide (rr j+1=2^w j.1)
  let fresh:=fun j:Grid n h=>mask (w j.1) (rr j+1)
  have flag:Prints src (fun j=>[decide (rr j+1=n j.1)]):=req.then_ (lastRow.reindex id_)
  have update:Prints src fresh:=adv.then_ (dropOne ov fresh)
  have left_:=flag.append ((hdr.both update).both (constant src []))
  have right_:=((req.both coord.successor).tag false)
  have choose_:=NativeDfsLeaf.MaskFile.choose last_ left_ right_
  apply (test.append choose_).congr;intro j
  have ij:=step (h j.1) j.2.val
  have end_:=complete_iff j.2.isLt
  by_cases edge:cc j=h j.1
  · change col (h j.1) j.2.val=h j.1 at edge
    rw [if_pos edge] at ij
    have rp:=congrArg Prod.fst ij;have cp:=congrArg Prod.snd ij
    dsimp only at rp cp
    change [sample words_ h j.1 j.2.val]++(if decide (col (h j.1) j.2.val=h j.1) then _ else _)=_
    rw [decide_eq_true edge,if_pos rfl]
    simp only [List.cons_append,List.nil_append,fresh,rr,request,state,←rp,←cp,
      end_,edge,true_and,tally,List.replicate_zero]
  · change col (h j.1) j.2.val≠h j.1 at edge
    rw [if_neg edge] at ij
    have rp:=congrArg Prod.fst ij;have cp:=congrArg Prod.snd ij
    dsimp only at rp cp
    change [sample words_ h j.1 j.2.val]++(if decide (col (h j.1) j.2.val=h j.1) then _ else _)=_
    rw [decide_eq_false edge,if_neg (by decide:false≠true)]
    simp only [List.singleton_append,rr,cc,state,←rp,←cp,end_,edge,false_and,decide_false]

theorem generate {α:Type} (s:α→Word) (w h n:α→ℕ) (words_:α→ℕ→Word)
    (positive:∀p,0<n p) (cap:∀p,n p≤2^w p)
    (width:Prints s (fun p=>tally (w p))) (height:Prints s (fun p=>tally (h p)))
    (rows_:Prints (fun j:Indices n=>request s w j.1 j.2.val) (fun j=>words_ j.1 j.2.val))
    (lastRow:Prints (fun j:Indices n=>request s w j.1 j.2.val) (fun j=>[decide (j.2.val+1=n j.1)]))
    (sizes:∀p i,i<n p→(words_ p i).length=h p+1):
    ∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∀p,let P:=n p*(A*((s p).length+1)^e)
      ∃t≤P,FileCall.Returns D o (Fields.word (s p)) (Fields.word (UniformStream.file (fun i=>visits (n i) (h i)) (sample words_ h) p)) t P:=by
  have zero:Prints s (fun p=>mask (w p) 0):=by
    apply (width.then_ (substitute _ (fun _=>[false]))).congr;intro p
    rw [←List.map_eq_flatMap,List.map_const',NativeDfsLeaf.MaskFile.mask,NativeBinary.low_zero]
    simp only [tally,List.length_replicate]
  have init:Prints s (fun p=>state s w h p 0):=by
    apply (((copy s).both zero).both (constant s [])).congr;intro p
    simp [state,row,col,request,tally]
  obtain ⟨B,b,wBound⟩:=width.size_bound
  obtain ⟨C,c,hBound⟩:=height.size_bound
  let L:=fun n:ℕ=>4*n+2*(B*(n+1)^b)+C*(n+1)^c+3
  have bounded:PolyBound L:=by
    dsimp only [L];repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨K,k,limit⟩:=bounded
  obtain ⟨D,o,A,e,go⟩:=UniformStream.emit s (fun p=>visits (n p) (h p)) (state s w h) (sample words_ h)
    (fun p=>Nat.mul_pos (positive p) (Nat.succ_pos _)) init (worker s w h n words_ cap height rows_ lastRow sizes)
    K k (by
      intro p j _
      apply le_trans _ (limit (s p).length)
      have hw:=wBound p;have hh:=hBound p;have cc:=col_le (h p) j
      simp only [tally,List.length_replicate] at hw hh
      simp only [state,request,L,NativeDfsLeaf.Product.pair_size,NativeDfsLeaf.MaskFile.size,tally,List.length_replicate]
      omega)
  have price:PolyBound (fun n=>((C*(n+1)^c)+1)*(A*(n+1)^e)):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨E,d,pay⟩:=price
  refine ⟨D,o,E,d,?_⟩;intro p
  obtain ⟨t,ht,ok⟩:=go p
  have small:=hBound p
  simp only [tally,List.length_replicate] at small
  have cap:(visits (n p) (h p))*(A*((s p).length+1)^e)≤n p*(E*((s p).length+1)^d):=by
    rw [visits,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ (Nat.succ_le_succ small)).trans (pay _))
  exact ⟨t,ht.trans cap,space_mono ok cap⟩


end Paper7.MainUniform.Range
#print axioms Paper7.MainUniform.Range.worker
#print axioms Paper7.MainUniform.Range.generate
