import Paper7.RegionDeploymentTransitions
/-! Initialize the ordinary table controller from the original wire file.
The region count, interface counter and table contents need no extra input. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Source
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf

def boot (x:Source):Row:=
  ⟨x.limit,x.original,0,head_ x.rows,rest_ x.rows,
   MaskFile.mask (head_ x.rows).ports 0,[]⟩

theorem begun:Prints original (fun x=>x.boot.state):=by
  let rd:=copy original
  have tail_:Prints original (fun x=>tailFile x.rows):=rd.second
  have normalized:Prints original (fun x=>tailFile (head_ x.rows::rest_ x.rows)):=by
    apply (tail_.ifEmpty (constant original (tailFile [fallback])) tail_).congr
    intro x;cases h:x.rows with
    | nil=>rfl
    | cons r tail=>rw [if_neg (fun e=>List.cons_ne_nil _ _ ((empty_iff _).mp e))];rfl
  have size_:Prints original (fun x=>tally (head_ x.rows).ports):=
    normalized.first.first.then_ (tuple_field (fun x:Source=>(head_ x.rows).params) 0)
  have addr:Prints original (fun x=>MaskFile.mask (head_ x.rows).ports 0):=
    (zero_word size_).congr (fun _=>(NativeBinary.low_zero _).symm)
  have bound:Prints original (fun x=>tally x.limit):=rd.length_.successor.successor
  exact (bound.both rd).both ((constant original []).both (normalized.both (addr.both (constant original []))))

theorem boot_file:Prints original (fun x=>decide (x.rows.length=0)::x.boot.state):=by
  have raw:Prints original (fun x=>tailFile x.rows):=(copy original).second
  have flag:=raw.ifEmpty (constant original [true]) (constant original [false])
  apply (flag.append begun).congr;intro x
  by_cases empty:x.rows=[]
  · simp only [empty,tailFile,records,List.map_nil,List.length_nil,if_pos,decide_true,List.singleton_append]
  · have a:(tailFile x.rows).length≠0:=fun e=>empty ((empty_iff _).mp e)
    have b:x.rows.length≠0:=fun e=>empty (List.length_eq_zero_iff.mp e)
    rw [if_neg a,decide_eq_false b];rfl

theorem boot_eq (x:Source) (f:x.Values) (live:0<x.total): x.state f 0=x.boot.state:=by
  have reg:x.region 0=head_ x.rows:=by unfold region head_;cases x.rows <;>rfl
  have tail:x.rows.drop 1=rest_ x.rows:=by cases x.rows <;>rfl
  rw [state,if_pos live];unfold item boot
  simp only [x.initialized.1,x.initialized.2,reg,tail];rfl

theorem total_zero (x:Source):x.total=0↔x.rows.length=0:=by
  constructor
  · intro h;have low:=x.offset_le x.rows.length;change _≤x.total at low;omega
  · intro h;change x.offset x.rows.length=0;rw [h];rfl

theorem final_state (x:Source) (f:x.Values):x.state f x.total=bank (x.earlier f x.total):=if_neg (Nat.lt_irrefl _)

end Paper7.RegionHierarchy.Deployment.Source
#print axioms Paper7.RegionHierarchy.Deployment.Source.boot_file
