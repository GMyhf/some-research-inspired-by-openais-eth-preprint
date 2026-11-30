import Paper7.NativeValueChoiceBudgets
import Paper7.NativeDfsComparedFields
import Paper7.MainUniformFilterFirst
import Paper7.CircuitLanguageScratchFiles
import Paper7.NativeDfsFileSplit

/-! Read the first actual framed query and the remaining bytes from
a nonempty batch. The first zero continuation flag is located by the
ordinary transducer, including when that query has empty payload. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.RecordHead
open NativeDfsControl NativeDfsControl.Files NativeValueOracle
open CircuitLanguages CircuitLanguages.Preparation MainUniform Numbers Scratch.Map

attribute [local irreducible] Prints Computes
abbrev Num {α:Type}(s:α→Files.Word)(n:α→ℕ):=Prints s (fun x=>tally (n x))
abbrev Flag {α:Type}(s:α→Files.Word)(b:α→Bool):=Prints s (fun x=>[b x])
def indexed {α:Type}(s:α→Files.Word)(n:α→ℕ)(x:(a:α)×Fin (n a)):=pair (s x.1) (tally x.2.val)
theorem vector {α:Type}(s:α→Files.Word)(n:α→ℕ)(b:(a:α)→Fin (n a)→Bool)
    (len:Num s n)(each:Flag (indexed s n) (fun p=>b p.1 p.2)):
    Prints s (fun x=>List.ofFn (b x)):=by
  apply (ChoiceGrid.collect s n (fun x i=>[b x i]) len each).congr
  intro x;rw [List.ofFn_eq_map,List.map_eq_flatMap]
theorem at_bit {α:Type}{s w:α→Files.Word}{j:α→ℕ}(raw:Prints s w)(idx:Num s j):
    Flag s (fun x=>(w x)[j x]?.getD false):=by
  let valid:=fun x=>decide (j x<(w x).length)
  have test:Flag s valid:=Capped.totalize (Numbers.lt_ idx.computes raw.length_.computes)
  apply chooseOn s _ valid test
  · let ok:={x:α//valid x=true}
    exact UniformStream.Raster.read_bit _ (j∘Subtype.val) (w∘Subtype.val) (idx.reindex Subtype.val)
      (raw.reindex Subtype.val) (fun z:ok=>of_decide_eq_true z.property)
  · apply (constant _ [false]).congr
    intro z
    have far:(w z.1).length≤j z.1:=Nat.le_of_not_gt (of_decide_eq_false z.property)
    simp [List.getElem?_eq_none far]
abbrev Entry:=Files.Word×Files.Word
def source (x:Entry):Files.Word:=record x.1++x.2
private theorem cons_ (b:Bool) (q tail_:Files.Word):source (b::q,tail_)=true::b::source (q,tail_):=rfl
private theorem before (q tail_:Files.Word) (i:ℕ) (hi:i<q.length):
    (source (q,tail_))[2*i]?=some true:=by
  induction q generalizing i with
  | nil=>simp at hi
  | cons b q ih=>
    cases i with
    | zero=>rfl
    | succ n=>
      rw [cons_,show 2*(n+1)=(2*n+1)+1 by omega]
      change (source (q,tail_))[2*n]?=some true
      exact ih n (Nat.lt_of_succ_lt_succ hi)
private theorem stop (q tail_:Files.Word):(source (q,tail_))[2*q.length]?=some false:=by
  induction q with
  | nil=>rfl
  | cons b q ih=>
    rw [cons_,List.length_cons,show 2*(q.length+1)=(2*q.length+1)+1 by omega]
    exact ih
private theorem payload (q tail_:Files.Word) (i:ℕ) (hi:i<q.length):
    (source (q,tail_))[2*i+1]?=some q[i]:=by
  induction q generalizing i with
  | nil=>simp at hi
  | cons b q ih=>
    cases i with
    | zero=>rfl
    | succ n=>
      rw [cons_,show 2*(n+1)+1=((2*n+1)+1)+1 by omega]
      exact ih n (Nat.lt_of_succ_lt_succ hi)
def flag (x:Entry) (i:Fin (source x).length):Bool:=!((source x)[2*i.val]?.getD false)
theorem enough (x:Entry):x.1.length<(source x).length:=by
  simp only [source,record,List.length_append,pairs_size,List.length_singleton]
  omega
theorem length_code (x:Entry):FilterRank.firstCode (flag x)=x.1.length+1:=by
  let k:Fin (source x).length:=⟨x.1.length,enough x⟩
  have hit:flag x k=true:=by simp [flag,k,stop x.1 x.2]
  have earlier:FilterRank.before (flag x) k.val=0:=by
    apply (FilterRank.before_zero _ _).mpr
    intro i hi
    have lt_:i.val<x.1.length:=hi
    simp [flag,before x.1 x.2 i.val lt_]
  rw [FilterRank.firstCode,(FilterRank.first_flag _ _).mp ⟨hit,earlier⟩];rfl
private theorem flags:Prints source (fun x=>List.ofFn (flag x)):=by
  let s:=indexed source (fun x=>(source x).length)
  have name:Num s (fun z=>z.2.val):=(copy s).second
  have data_:=at_bit (copy s).first (name.tallyTimes 2)
  have inv:=data_.then_ (substitute _ (fun b=>[!b]))
  apply vector source _ flag (copy source).length_
  apply inv.congr
  intro z
  simp [flag]
theorem length_file:Num source (fun x=>x.1.length):=by
  let n:=fun x=>(source x).length
  have first_:=FilterRank.first_ source n flag (fun x=>(Nat.zero_le _).trans_lt (enough x))
    (copy source).length_.computes flags.computes
  apply (Capped.totalize (Numbers.minus first_ (Numbers.const source 1))).congr
  intro x
  change tally (FilterRank.firstCode (flag x)-1)=tally x.1.length
  rw [length_code];simp
theorem head_file:Prints source Prod.fst:=by
  let n:=fun x:Entry=>x.1.length
  let s:=indexed source n
  have ix:Num s (fun z=>z.2.val):=(copy s).second
  have raw:=at_bit (copy s).first (ix.tallyTimes 2).successor
  let b:=fun (x:Entry) (i:Fin (n x))=>x.1[i]
  have read_:Flag s (fun z=>b z.1 z.2):=by
    apply raw.congr
    intro z
    change [(source (z.1.1,z.1.2))[2*z.2.val+1]?.getD false]=[z.1.1[z.2.val]]
    rw [payload z.1.1 z.1.2 z.2.val z.2.isLt]
    rfl
  apply (vector source n b length_file read_).congr
  intro x;exact List.ofFn_get x.1
theorem tail_file:Prints source Prod.snd:=by
  let size_:=fun x:Entry=>tally (2*x.1.length+1)
  have count_:Prints source size_:=(length_file.tallyTimes 2).successor
  exact (count_.both (copy source)).then_ (splitAt_ (fun x:Entry=>record x.1) Prod.snd size_
    (fun x=>by simp [size_,tally,record,pairs_size])).second
end Paper7.OrdinaryMenuPublic.RecordHead
#print axioms Paper7.OrdinaryMenuPublic.RecordHead.head_file
#print axioms Paper7.OrdinaryMenuPublic.RecordHead.tail_file
