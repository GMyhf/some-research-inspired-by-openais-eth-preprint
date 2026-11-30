import Paper7.NativeDfsRootDirectFile
import Paper7.NativeDfsGroupFrame
/-! Every actual descent appends exactly one creation record to the
typed ancestral directory. An inherited combined vertex continues to
reference its old record and ordinal. A new packet references precisely
the just-written ticket and its own original packet ordinal. -/
noncomputable section
namespace Paper7.NativeDfsActive.History
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.Archive NativeDfsNetwork
open NativeDfsNetwork.Directory NativeDfsNetwork.Directory.Creation NativePhysicalSlots.Packing NativeGraphLabels
open NativeDfsLeaf.OwnerFile CircuitLanguages.Preparation

inductive Site where
  | original
  | packet (ticket:Ticket)
def Site.bytes (g:OriginalGraph):Site→Word
  | .original=>g.head
  | .packet z=>z.record
def Site.limit (g:OriginalGraph):Site→ℕ
  | .original=>g.V+g.H
  | .packet z=>packets z.q.s.tag
def setAt (old:ℕ→Site) (depth:ℕ) (item:Site) (j:ℕ):Site:=if j=depth then item else old j

theorem append_book (g:OriginalGraph) (B depth:ℕ) (old:ℕ→Site) (item:Site):
    book (frames B (depth+1) (fun j=>Site.bytes g (setAt old depth item j)))=
      book (frames B depth (fun j=>Site.bytes g (old j)))++stamp (CircuitEncoding.Code.field B depth) (item.bytes g):=by
  have prev:(List.range depth).map (fun j=>(FiniteThreshold.digits B j,Site.bytes g (setAt old depth item j)))=
      (List.range depth).map (fun j=>(FiniteThreshold.digits B j,Site.bytes g (old j))):=by
    apply List.map_congr_left;intro j hj;rw [setAt,if_neg (Nat.ne_of_lt (List.mem_range.mp hj))]
  rw [frames,List.range_succ,List.map_append,List.map_singleton,prev]
  simp only [book,List.flatMap_append,List.flatMap_singleton,setAt]
  rfl

structure Trace (g:OriginalGraph) (n:Node) where
  site:ℕ→Site
  media:n.book=book (frames n.B (n.depth+1) (fun j=>(site j).bytes g))
  depthBound:n.depth+1≤2^n.B
  atVertex:∀i:Fin (n.graph.V+n.graph.H),let o:=n.origin i.val
    o.1≤n.depth ∧ o.2<(site o.1).limit g ∧ o.2<2^n.B

def initial (g:OriginalGraph):Trace g g.start.node where
  site _:=.original
  media:=g.book
  depthBound:=Nat.two_pow_pos _
  atVertex i:=by
    have le:g.V+g.H≤g.width:=by change _≤7*(g.V+g.H)+24*g.E+1;omega
    exact ⟨le_rfl,i.isLt,i.isLt.trans (le.trans_lt Nat.lt_two_pow_self)⟩

theorem old_ref (q:Group) (i:Fin (childV q.r q.c q.g)):
    q.origins i.val=q.z.origins (parentID q.r q.c q.g ((oldNumber q.r q.c q.g).symm i)).val:=by
  rw [Group.origins,refs,dif_pos i.isLt];rfl

theorem new_ref (q:Group) (i:ℕ) (hi : childV q.r q.c q.g ≤ i):q.origins i=(q.s.depth+1,i-childV q.r q.c q.g):=by
  rw [Group.origins,refs,dif_neg (Nat.not_lt.mpr hi)];rfl

def next (g:OriginalGraph) (z:Ticket) (prev:Trace g z.q.z.node):Trace g z.next where
  site:=setAt prev.site (z.q.s.depth+1) (.packet z)
  media:=by
    change z.q.z.book++stamp z.key z.record=book (frames z.q.z.B ((z.q.s.depth+1)+1) (fun j=>(setAt prev.site (z.q.s.depth+1) (.packet z) j).bytes g))
    rw [append_book,show z.q.z.book=book (frames z.q.z.B (z.q.s.depth+1) (fun j=>(prev.site j).bytes g)) from prev.media];rfl
  depthBound:=z.q.depth_
  atVertex i:=by
    let q:=z.q;let n:=childV q.r q.c q.g
    change (q.origins i.val).1≤q.s.depth+1 ∧ (q.origins i.val).2<(setAt prev.site (q.s.depth+1) (.packet z) (q.origins i.val).1).limit g ∧ (q.origins i.val).2<2^q.z.B
    by_cases old:i.val<n
    · let v:=parentID q.r q.c q.g ((oldNumber q.r q.c q.g).symm ⟨i.val,old⟩)
      have eq:q.origins i.val=q.z.origins v.val:=old_ref q ⟨i.val,old⟩
      obtain ⟨depth,valid_,fits⟩:=prev.atVertex v
      change (q.z.origins v.val).1≤q.s.depth at depth
      rw [eq,setAt,if_neg (show (q.z.origins v.val).1≠q.s.depth+1 by omega)]
      exact ⟨depth.trans (Nat.le_succ _),valid_,fits⟩
    · have eq:=new_ref q i.val (Nat.le_of_not_gt old)
      have ix:i.val<n+packets q.s.tag:=i.isLt
      have pk:i.val-n<packets q.s.tag:=by omega
      have cap:packets q.s.tag*2^q.s.a≤3*q.s.E:=(packed q.s.x q.s.y q.s.scale q.s.delta q.s.depth q.s.pos q.s.large q.s.active q.s.left q.s.right).2.1
      have count:packets q.s.tag≤3*q.s.E:=(Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans cap
      have ch:=q.size_
      change 7*(q.s.V+q.s.H)+24*q.s.E≤charge q.z.rootV q.z.rootE at ch
      have fits:packets q.s.tag≤q.z.B:=by change _≤charge q.z.rootV q.z.rootE+1;omega
      rw [eq,setAt,if_pos rfl]
      exact ⟨le_rfl,pk,pk.trans (fits.trans_lt Nat.lt_two_pow_self)⟩

end Paper7.NativeDfsActive.History
#print axioms Paper7.NativeDfsActive.History.next
