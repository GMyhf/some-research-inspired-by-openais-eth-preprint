import Paper7.MainUniformScanEntries

/-! Concatenable length-framed records. The variable-index reader advances
through real suffixes of the input tape and accepts variable record lengths. -/
noncomputable section
namespace Paper7.MainUniform.Records
open NativeDfsControl NativeDfsControl.Files Numbers Labels NativeValueOracle.Capped

def box (x:Word):Word:=pair x []
def serial (xs:List Word):Word:=xs.flatMap box

theorem cons (x:Word) (xs:List Word):serial (x::xs)=pair x (serial xs):=by
  simp [serial,box,pair,CircuitLanguages.Relativized.Counter.Tagged.pairWord,List.append_assoc]
theorem append (a b:List Word):serial (a++b)=serial a++serial b:=List.flatMap_append

theorem box_bound (x:Word):(box x).length=2*x.length+1:=by simp only [box,NativeDfsLeaf.Product.pair_size,List.length_nil,Nat.add_zero]
theorem rows_le (xs:List Word):xs.length≤(serial xs).length:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>rw [cons,NativeDfsLeaf.Product.pair_size,List.length_cons];omega

theorem box_ {α:Type} {s a:α→Word} (payload:Computes s a):Computes s (box∘a):=payload.both (constant s []).computes

structure Read where
  rows : List Word
  i : Fin rows.length
namespace Read
def file (p:Read):Word:=pair (tally p.i.val) (serial p.rows)
def tail (p:Read) (j:ℕ):Word:=serial (p.rows.drop j)
def last (p:Read) : ℕ→Word
  | 0=>[]
  | j+1=>(p.rows[j]?).getD []
def frame (p:Read) (j:ℕ):Word:=pair (tally p.i.val) (pair (tally j) (pair (p.tail j) (p.last j)))

theorem peel (p:Read) {j:ℕ} (small:j<p.rows.length):p.tail j=pair (p.last (j+1)) (p.tail (j+1)):=by
  unfold tail;rw [←List.getElem_cons_drop small,cons];simp only [last,List.getElem?_eq_getElem small,Option.getD_some]

theorem tail_size (p:Read) (j:ℕ):(p.tail j).length≤(serial p.rows).length:=by
  have same:=List.take_append_drop j p.rows;have eq_:=congrArg (fun a:List Word=>(serial a).length) same
  change (serial (p.rows.take j++p.rows.drop j)).length=(serial p.rows).length at eq_
  rw [append,List.length_append] at eq_;dsimp only [tail];omega

theorem last_size (p:Read) {j:ℕ} (bound:j≤p.i.val+1):(p.last j).length≤(serial p.rows).length:=by
  cases j with
  | zero=>exact Nat.zero_le _
  | succ j=>
    have small:j<p.rows.length:=by have h:=p.i.isLt;omega
    have size_:=p.tail_size j;rw [p.peel small,NativeDfsLeaf.Product.pair_size] at size_;omega

abbrev Live:=Σp:Read,Fin (p.i.val+1)
def src (z:Live):Word:=z.1.frame z.2.val
theorem step:Computes src (fun z=>decide (z.2.val+1=z.1.i.val+1)::z.1.frame (z.2.val+1)):=by
  have old:Computes src src:=(copy src).computes
  have end_:N src (fun z=>z.1.i.val):=old.first
  have count:N src (fun z=>z.2.val):=old.second.first
  have remain:Computes src (fun z=>pair (z.1.last (z.2.val+1)) (z.1.tail (z.2.val+1))):=
    old.second.second.first.congr (fun z=>z.1.peel ((Nat.le_of_lt_succ z.2.isLt).trans_lt z.1.i.isLt))
  have next:=plus count (const src 1)
  apply ((equals next (plus end_ (const src 1))).append (end_.both (next.both (remain.second.both remain.first)))).congr
  intro z;simp only [frame,List.cons_append,List.nil_append]

theorem computed:Computes file (fun p=>p.rows[p.i.val]):=by
  have size_ (p:Read) (j:ℕ) (bound:j≤p.i.val+1):(p.frame j).length≤10*(p.file.length+1)^1:=by
    have a:=p.tail_size j;have b:=p.last_size bound
    simp only [frame,file,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate,pow_one];omega
  have init:Prints file (fun p=>p.frame 0):=by
    apply ((copy file).first.both ((constant file []).both ((copy file).second.both (constant file [])))).congr
    intro p;simp only [frame,tail,last,List.drop_zero];rfl
  have done_:Prints (fun p:Read=>p.frame (p.i.val+1)) (fun p=>p.rows[p.i.val]):=by
    apply (copy _).second.second.second.congr;intro p;simp only [last,List.getElem?_eq_getElem p.i.isLt,Option.getD_some]
  apply Loops.bounded file _ (fun p=>p.i.val+1) frame (fun _=>Nat.succ_pos _) 10 1 size_ 1 1 _ init done_ step
  intro p;simp only [file,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate,Nat.one_mul,pow_one];omega
end Read

theorem get_ {α:Type} (s:α→Word) (xs:α→List Word) (i:(x:α)→Fin (xs x).length)
    (data_:Computes s (fun x=>serial (xs x))) (index:N s (fun x=>(i x).val)):
    Computes s (fun x=>(xs x)[(i x).val]):=
  (index.both data_).then_ (Read.computed.reindex (fun x=>(⟨xs x,i x⟩:Read)))
end Paper7.MainUniform.Records
#print axioms Paper7.MainUniform.Records.get_
