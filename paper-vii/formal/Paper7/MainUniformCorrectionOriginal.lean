import Paper7.MainUniformCountedStream
import Paper7.MainUniformCorrectionMachine
import Paper7.MainUniformCorrectionDomain

/-! All source corrections, end to end. From n and q alone the
ordinary stream visits one binary rank per admissible touched/deleted
pair and emits the two bits of each declared variable in order. -/
noncomputable section
namespace Paper7.MainUniform.Corrections
open NativeDfsControl NativeDfsControl.Files NativeBinary Numbers UniformStream.Raster
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsLeaf.MaskFile (mask)
open NativeValueOracle.Capped (totalize)

structure Table where
  n : ℕ
  q : ℕ
  positive : 0<n
namespace Table
def w (p:Table):ℕ:=2*p.n+4
def h (p:Table):ℕ:=2*p.n-1
def C (p:Table):ℕ:=total p.n p.q
def source (p:Table):Word:=pair (tally p.n) (tally p.q)
def data_ (p:Table) (i:ℕ):Word:=packed (word p.n p.q i)
def file (p:Table):Word:=UniformStream.file (fun i:Table=>Range.visits i.C i.h) (sample data_ h) p
def slice (p:Table) (i:ℕ):Word:=(p.file.drop (i*(2*p.n))).take (2*p.n)
theorem size_row (p:Table):p.h+1=2*p.n:=by unfold h;have:=p.positive;omega
theorem capacity (p:Table):p.C<2^p.w:=space p.n p.n p.q le_rfl
theorem width:N source w:=plus (mul (const source 2) (copy source).computes.first) (const source 4)
theorem high:N source h:=minus (mul (const source 2) (copy source).computes.first) (const source 1)
theorem size_data (p:Table) (i:ℕ):(p.data_ i).length=p.h+1:=by rw [size_row,data_,length_packed,length_word]
theorem count_:Words.Out source w (fun p=>(p.C:ℤ)):=count source w Table.n Table.q (fun _=>Nat.succ_pos _) (fun p=>by
  have h:2^2≤2^p.w:=Nat.pow_le_pow_right (by decide) (by change 2≤2*p.n+4;omega)
  omega) width (copy source).computes.first (copy source).computes.second

abbrev Index:=Range.Indices Table.C
def raw (i:Index):Word:=request source w i.1 i.2.val
def query (i:Index):Query:=⟨i.1.n,i.1.q,i.2.val,i.1.positive,i.2.isLt⟩
theorem old:Computes raw (source∘Sigma.fst):=(copy raw).computes.first
theorem rank_:Words.Out raw (w∘Sigma.fst) (fun i=>(i.2.val:ℤ)):=by
  apply (copy raw).computes.second.congr;intro i
  simp only [Int.cast_natCast,encode_cast];rfl
theorem request_query:Computes raw (Query.file∘query):=by
  have rn:Computes raw (fun i=>encode i.1.w (i.2.val:FinitePrecision.Word i.1.w)):=rank_.congr (fun i=>by simp only [Int.cast_natCast,Function.comp_apply])
  exact old.first.both (old.second.both rn)
theorem record_:Computes raw (fun i=>i.1.data_ i.2.val):=request_query.then_ (unrank.reindex query)

theorem last_:Computes raw (fun i=>[decide (i.2.val+1=i.1.C)]):=by
  have w_:=old.then_ (width.reindex Sigma.fst)
  have one:=Taylor.one_ raw (w∘Sigma.fst) (fun _=>Nat.succ_pos _) w_
  have plus_:Words.Out raw (w∘Sigma.fst) (fun i=>((i.2.val+1:ℕ):ℤ)):=by
    apply (Words.arithmetic raw (w∘Sigma.fst) _ _ .add rank_ one).congr;intro i;simp only [Words.operation,Nat.cast_add,Nat.cast_one]
  have less:=BinaryOrder.less_ raw (w∘Sigma.fst) (fun i=>i.2.val+1) (C∘Sigma.fst)
    (fun i=>(Nat.succ_le_of_lt i.2.isLt).trans_lt i.1.capacity) (fun i=>i.1.capacity) plus_ (old.then_ (count_.reindex Sigma.fst))
  apply (Loops.choose less (constant raw [false]).computes (constant raw [true]).computes).congr
  intro i;dsimp only [Function.comp_apply];simp only [decide_eq_true_eq]
  have bound:=i.2.isLt
  by_cases h:i.2.val+1 < i.1.C
  · simp [h,Nat.ne_of_lt h]
  · have e:i.2.val+1=i.1.C:=by omega
    simp [e]

theorem compiled:∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∀p:Table,
    let P:=MainVisits.corrections p.n p.q*(A*(p.source.length+1)^e)
    ∃t≤P,FileCall.Returns D o (Fields.word p.source) (Fields.word p.file) t P:=by
  obtain ⟨D,o,A,e,go⟩:=Range.generate source w h C data_ (fun p=>total_pos p.n p.q) (fun p=>p.capacity.le)
    (totalize width) (totalize high) (totalize record_) (totalize last_) (fun p i _=>p.size_data i)
  refine ⟨D,o,A,e,?_⟩;intro p;rw [original_count];exact go p

theorem at_ (p:Table) (i:Fin p.C) (j:Fin (p.h+1)):
    p.file[i.val*(p.h+1)+j.val]?=(p.data_ i.val)[j.val]?:=by
  let d:=p.h+1;let a:=i.val*d+j.val
  have dp:0<d:=Nat.succ_pos _
  have live:a<Range.visits p.C p.h:=by
    have x:i.val*d+j.val<(i.val+1)*d:=by rw [Nat.succ_mul];omega
    exact x.trans_le (Nat.mul_le_mul_right d i.isLt)
  have index_:(row p.h a,col p.h a)=(i.val,j.val):=by
    change ((i.val*d+j.val)/d,(i.val*d+j.val)%d)=_
    rw [Nat.add_comm (i.val*d) j.val,Nat.mul_comm i.val d,Nat.add_mul_div_left _ _ dp,Nat.div_eq_of_lt j.isLt,
      Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt j.isLt]
  have rr:=congrArg Prod.fst index_;have cc:=congrArg Prod.snd index_;dsimp only at rr cc
  change ((List.range (Range.visits p.C p.h)).map (fun z=>sample data_ h p z))[a]?=_
  rw [List.getElem?_eq_getElem (by simpa only [List.length_map,List.length_range] using live),List.getElem_map,List.getElem_range]
  simp only [sample,rr,cc]
  have fit:j.val<(p.data_ i.val).length:=by rw [size_data];exact j.isLt
  simp [fit]

theorem slice_eq (p:Table) (i:Fin p.C):p.slice i.val=p.data_ i.val:=by
  apply List.ext_getElem?;intro j
  by_cases h:j<2*p.n
  · have row_:j<p.h+1:=p.size_row ▸ h
    change ((p.file.drop (i.val*(2*p.n))).take (2*p.n))[j]?=_
    rw [List.getElem?_take_of_lt h,List.getElem?_drop,←p.size_row]
    exact p.at_ i ⟨j,row_⟩
  · change ((p.file.drop (i.val*(2*p.n))).take (2*p.n))[j]?=_
    rw [List.getElem?_take_eq_none (Nat.le_of_not_gt h),List.getElem?_eq_none (by rw [size_data,size_row];omega)]

theorem packed_injective:Function.Injective packed:=by
  intro xs;induction xs with
  | nil=>
    intro ys h
    have e:=congrArg List.length h
    rw [length_packed,length_packed] at e;have z:ys.length=0:=by change 2*0=2*ys.length at e;omega
    exact (List.length_eq_zero_iff.mp z).symm
  | cons a xs ih=>
    intro ys h
    cases ys with
    | nil=>have e:=congrArg List.length h;rw [length_packed,length_packed] at e;simp at e
    | cons b ys=>
      cases a with
      | none=>cases b with
              | none=>exact congrArg (none::·) (ih (List.cons.inj (List.cons.inj h).2).2)
              | some b=>simp [packed,bits] at h
      | some a=>cases b with
                | none=>simp [packed,bits] at h
                | some b=>
                  have tail:=List.cons.inj (List.cons.inj h).2
                  rw [tail.1,ih tail.2]

theorem original:∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∀p:Table,
    let P:=MainVisits.corrections p.n p.q*(A*(p.source.length+1)^e)
    ∃t≤P,FileCall.Returns D o (Fields.word p.source) (Fields.word p.file) t P ∧
      p.file.length=MainVisits.corrections p.n p.q*(2*p.n) ∧
      ∀E D':Finset (Fin p.n),E.card≤p.q→D'⊆E→∃!i:Fin p.C,p.slice i.val=packed (fromSets E D'):=by
  obtain ⟨D,o,A,e,go⟩:=compiled;refine ⟨D,o,A,e,?_⟩;intro p
  obtain ⟨t,ht,ok⟩:=go p;refine ⟨t,ht,ok,?_,?_⟩
  · simp only [file,UniformStream.file,NormalBarrier.QuotientRecovery.Collection.Stream.bytes_len,Range.visits,
      size_row,original_count,C]
  · intro E D sub bound
    let s:=fromSets E D
    obtain ⟨k,e⟩:=inverse s p.q (by simpa only [s,charged] using sub)
    rw [show s.length=p.n from size_sets E D] at k e
    let i:Fin p.C:=⟨rank p.q s,k⟩
    refine ⟨i,?_,?_⟩
    · change p.slice i.val=packed s
      rw [p.slice_eq i];exact congrArg packed e
    · intro a eq_;change p.slice a.val=packed s at eq_;rw [p.slice_eq a] at eq_
      have marked:word p.n p.q a.val=s:=packed_injective eq_
      exact Fin.ext ((rank_word p.n p.q a.val a.isLt).symm.trans (congrArg (rank p.q) marked))

end Table
end Paper7.MainUniform.Corrections
#print axioms Paper7.MainUniform.Corrections.Table.compiled
#print axioms Paper7.MainUniform.Corrections.Table.original
