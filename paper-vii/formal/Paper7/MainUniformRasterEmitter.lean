import Paper7.MainUniformRasterWorker
import Paper7.NativeDfsLeafProductLoop

/-! The working transducer for a whole rectangular file. One clock and
one standard output tape account for every returned word and its index. -/
noncomputable section
namespace Paper7.UniformStream.Raster
open NativeDfsControl NativeDfsControl.Files
open NativeDfsLeaf.MaskFile (mask)
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def tables {α:Type} (w h:α→ℕ) (word:α→ℕ→Word) (p:α):Word:=
  UniformStream.file (fun p=>count (w p) (h p)) (sample word h) p

theorem generate {α:Type} (s:α→Word) (w h:α→ℕ) (words_:α→ℕ→Word)
    (width:Prints s (fun p=>tally (w p))) (height:Prints s (fun p=>tally (h p)))
    (rows_:Prints (fun j:Rows w=>request s w j.1 j.2.val) (fun j=>words_ j.1 j.2.val))
    (sizes:∀p i,i<2^w p→(words_ p i).length=h p+1):
    ∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∀p,let P:=2^w p*(A*((s p).length+1)^e)
      ∃t≤P,FileCall.Returns D o (Fields.word (s p)) (Fields.word (tables w h words_ p)) t P:=by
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
  obtain ⟨D,o,A,e,go⟩:=UniformStream.emit s (fun p=>count (w p) (h p)) (state s w h) (sample words_ h)
    (fun p=>Nat.mul_pos (Nat.two_pow_pos _) (Nat.succ_pos _)) init (worker s w h words_ height rows_ sizes)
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
  have cap:(count (w p) (h p))*(A*((s p).length+1)^e)≤2^w p*(E*((s p).length+1)^d):=by
    rw [count,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ (Nat.succ_le_succ small)).trans (pay _))
  exact ⟨t,ht.trans cap,space_mono ok cap⟩

theorem lookup {α:Type} (w h:α→ℕ) (word:α→ℕ→Word) (p:α) (i:Fin (2^w p)) (j:Fin (h p+1)):
    (tables w h word p)[i.val*(h p+1)+j.val]?=(word p i.val)[j.val]?
    ↔ j.val<(word p i.val).length:=by
  let d:=h p+1;let a:=i.val*d+j.val
  have dp:0<d:=Nat.succ_pos _
  have inside:a<count (w p) (h p):=by
    have next_:i.val*d+j.val<(i.val+1)*d:=by rw [Nat.succ_mul];omega
    exact next_.trans_le (Nat.mul_le_mul_right d i.isLt)
  have index:(row (h p) a,col (h p) a)=(i.val,j.val):=by
    change ((i.val*d+j.val)/d,(i.val*d+j.val)%d)=_
    rw [Nat.add_comm (i.val*d) j.val,Nat.mul_comm i.val d,Nat.add_mul_div_left _ _ dp,Nat.div_eq_of_lt j.isLt,
      Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt j.isLt]
  have row_:=congrArg Prod.fst index;have col_:=congrArg Prod.snd index
  dsimp only at row_ col_
  change ((List.range (count (w p) (h p))).map (fun z=>sample word h p z))[a]?=_↔_
  rw [List.getElem?_eq_getElem (by simpa only [List.length_map,List.length_range] using inside),List.getElem_map,List.getElem_range]
  simp only [sample,row_,col_]
  by_cases small:j.val<(word p i.val).length
  · simp [small]
  · rw [List.getElem?_eq_none (by omega),Option.getD_none];simp [small]

end Paper7.UniformStream.Raster
#print axioms Paper7.UniformStream.Raster.generate
#print axioms Paper7.UniformStream.Raster.lookup
