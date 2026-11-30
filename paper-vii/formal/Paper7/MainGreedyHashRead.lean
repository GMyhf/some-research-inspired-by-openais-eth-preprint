import Paper7.MainGreedyHashMatrices
import Paper7.MainGreedyHashCopies

/-! Decode the three nested on-file list lengths and every fixed-width name.
The ordinary numeric service interface can therefore be instantiated by
computing the natural common-zero count on the decoded polynomial system. -/
namespace Paper7.MainGreedy

abbrev Reader (α:Type):=List Bool→Option (α×List Bool)
def readN {α:Type} (g:Reader α):ℕ→Reader (List α)
  | 0,bs=>some ([],bs)
  | j+1,bs=>do let (a,ys)←g bs;let (as,tail)←readN g j ys;return (a::as,tail)
def readList {α:Type} (g:Reader α):Reader (List α):=fun bs=>do
  let (q,rest)←BitStream.readUnary bs;readN g q rest

theorem header_ok (q:ℕ) (tail:List Bool):header q++tail=BitStream.unary q tail:=by
  induction q with
  | zero=>rfl
  | succ q ih=>change true::(header q++tail)=true::BitStream.unary q tail;rw [ih]

theorem inverse_list {α:Type} (f:α→List Bool) (g:Reader α) (ok:∀a tail,g (f a++tail)=some (a,tail))
    (ls:List α) (tail:List Bool):readList g (binaryList f ls++tail)=some (ls,tail):=by
  have inv (xs:List α) (bs:List Bool):readN g xs.length (xs.flatMap f++bs)=some (xs,bs):=by
    induction xs with
    | nil=>rfl
    | cons a xs ih=>simp [List.flatMap_cons,List.append_assoc,readN,ok,ih]
  unfold binaryList;rw [List.append_assoc,header_ok,readList,BitStream.unary_inverse];exact inv ls tail

theorem low_tail (w v:ℕ) (tail:List Bool):BitStream.low w v []++tail=BitStream.low w v tail:=by
  induction w generalizing v with
  | zero=>rfl
  | succ w ih=>simp only [BitStream.low,List.cons_append,ih]

def readWord (n:ℕ):Reader (List (SparsePoly n)):=readList (readList (readList (BitStream.address n).parse))

theorem inverse (n:ℕ) (S:List (SparsePoly n)) (tail:List Bool):readWord n (word S++tail)=some (S,tail):=by
  apply inverse_list;intro r tr;apply inverse_list;intro t tt;apply inverse_list;intro i bs
  rw [nameBits,low_tail];exact (BitStream.address n).parse_put i bs

theorem unambiguous (n:ℕ):Function.Injective (@word n):=by
  intro a b same
  have e:=congrArg (fun u=>readWord n (u++[])) same
  simpa only [inverse,Option.some.injEq,Prod.mk.injEq,and_true] using e

noncomputable def reference (n:ℕ) (source:List Bool):List Bool:=
  match readWord n source with
  | some (S,[])=>BitStream.low (n+1) (unweighted S) []
  | _=>[]

theorem reference_on (n:ℕ) (S:List (SparsePoly n)):reference n (word S)=BitStream.low (n+1) (unweighted S) []:=by
  have h:=inverse n S [];rw [List.append_nil] at h;rw [reference,h]

end Paper7.MainGreedy
#print axioms Paper7.MainGreedy.unambiguous

#print axioms Paper7.MainGreedy.reference_on
