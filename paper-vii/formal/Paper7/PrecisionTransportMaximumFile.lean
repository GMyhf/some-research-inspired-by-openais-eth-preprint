import Paper7.NativeValueAddressList
import Paper7.NativeValueChoiceBudgets
import Paper7.NativeValueTotalFile
import Paper7.NativePublicNumberArithmetic

/-! A finite polynomially addressable public vector of unary words
has an ordinary maximum program. It constructs every genuine entry
on its indexed source and folds the resulting self-delimiting file. -/
noncomputable section
namespace Paper7.NativeRow.PublicFile.Maximum
open NativeDfsControl NativeDfsControl.Files NativeValueOracle
  NormalBarrier.QuotientRecovery CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical
attribute [local irreducible] Prints Computes
def largest:List ℕ→ℕ
  | []=>0
  | x::xs=>max x (largest xs)
theorem appendage (xs:List ℕ) (z:ℕ):largest (xs++[z])=max (largest xs) z:=by
  induction xs with
  | nil=>simp [largest]
  | cons x xs ih=>change max x (largest (xs++[z]))=max (max x (largest xs)) z;rw [ih,max_assoc]
theorem kept (xs:List ℕ):largest xs≤xs.sum:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>exact max_le (Nat.le_add_right x _) (ih.trans (Nat.le_add_left _ _))
def entries (xs:List ℕ):=xs.map tally
def acc (xs:List ℕ) (j:ℕ):=tally (largest (xs.take j))
theorem step:Computes (FoldFiles.ask entries acc) (FoldFiles.got entries acc):=by
  let src:=FoldFiles.ask entries acc
  let T:=FoldFiles.Live entries
  let old:=fun p:T=>largest (p.1.take p.2.val)
  let now:=fun p:T=>p.1[p.2.val]'(by simpa only [entries,List.length_map] using p.2.isLt)
  have prior:Prints src (fun p=>tally (old p)):=(copy src).second
  have token:Prints src (fun p=>tally (now p)):=((copy src).first).congr (by intro p;exact List.getElem_map tally)
  have extra:=NativePublicNumbers.sub src now old token prior
  apply (prior.tallyAdd extra).computes.congr;intro p;apply congrArg tally
  have room:p.2.val<p.1.length:=by simpa only [entries,List.length_map] using p.2.isLt
  change old p+(now p-old p)=largest (p.1.take (p.2.val+1))
  rw [List.take_succ_eq_append_getElem room,appendage];change old p+(now p-old p)=max (old p) (now p);omega
theorem file:Prints (fun xs:List ℕ=>FoldFiles.frames (entries xs)) (fun xs=>tally (largest xs)):=by
  let src:=fun xs:List ℕ=>FoldFiles.frames (entries xs)
  have lim (xs:List ℕ) (j:ℕ) (_:j≤(entries xs).length):(acc xs j).length≤1*((FoldFiles.base entries acc xs).length+1)^1:=by
    have portion:(xs.take j).sum≤xs.sum:=by
      calc _≤(xs.take j).sum+(xs.drop j).sum:=Nat.le_add_right _ _
           _=xs.sum:=by rw [←List.sum_append,List.take_append_drop]
    have h:=(kept (xs.take j)).trans portion
    have len:(FoldFiles.frames (entries xs)).length=2*xs.sum+xs.length:=by
      rw [Addresses.frame_length,entries,List.length_map,List.map_map];simp only [Function.comp_def,tally,List.length_replicate];rw [show (fun x:ℕ=>x)=id from rfl,List.map_id]
    change (tally _).length≤1*((Files.pair (FoldFiles.frames (entries xs)) (acc xs 0)).length+1)^1
    rw [NativeDfsLeaf.Product.pair_size,len,tally,List.length_replicate,one_mul,pow_one];omega
  have work:=FoldFiles.polynomial entries acc step 1 1 lim
  have prep:Prints src (FoldFiles.base entries acc):=((copy src).both (constant src [])).congr (fun _=>rfl)
  apply NativeValueOracle.Capped.totalize ((prep.computes.then_ work).congr ?_);intro xs
  unfold acc entries;rw [List.length_map,List.take_length]
theorem vector {α:Type} (src:α→Files.Word) (n:α→ℕ) (f:(x:α)→Fin (n x)→ℕ)
    (size:Prints src (fun x=>tally (n x)))
    (term:Prints (fun x:Σq,Fin (n q)=>Files.pair (src x.1) (tally x.2.val)) (fun x=>tally (f x.1 x.2))):
    Prints src (fun x=>tally ((Finset.univ:Finset (Fin (n x))).sup (f x))):=by
  let numbers:=fun x=>(List.finRange (n x)).map (f x)
  have whole:=ChoiceGrid.collect src n (fun q j=>Files.pair (tally (f q j)) []) size (term.both (constant _ []))
  have typed:Prints src (fun x=>FoldFiles.frames (entries (numbers x))):=whole.congr (by
    intro x;rw [Addresses.flat,entries,List.flatMap_map,List.flatMap_map];rfl)
  have same {m} (l:List (Fin m)) (g:Fin m→ℕ):largest (l.map g)=l.toFinset.sup g:=by
    induction l with
    | nil=>rfl
    | cons i xs ih=>simp only [List.map_cons,largest,List.toFinset_cons,Finset.sup_insert,ih]
  apply (typed.then_ (file.reindex numbers)).congr;intro x;apply congrArg tally
  rw [show largest (numbers x)=_ from same _ _];congr 1;ext i;simp
end Paper7.NativeRow.PublicFile.Maximum
#print axioms Paper7.NativeRow.PublicFile.Maximum.vector
