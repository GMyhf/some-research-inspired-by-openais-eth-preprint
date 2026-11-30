import Paper7.NativeDfsExtensionLocal
import Paper7.NativeDfsOriginMetadata
import Paper7.NativeDfsGeneratedLeaf

/-! The depth and vertex addresses used below are the actual geometric
descent history. Replacing its stored payloads by their values over the
selected order leaves every edge, port and origin reference intact. -/
noncomputable section
namespace Paper7.NativeDfsExtension
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.Archive NativeDfsActive
open NativeDfsLeaf NativeDfsLeaf.OwnerFile NativeDfsNetwork NativeDfsNetwork.Directory
open NativeDfsActive.History

structure Input (g : OriginalGraph) where
  profile : BinaryProfile
  entry : Fin (g.V+g.H)→List Bool→Fin profile.e→FinitePrecision.Word g.p
  capacity : 2≤g.s→PermissionModulusSchedule.degree g.s≤profile.e

def Input.ask (_h : Input g) (i : Fin (g.V+g.H)) (bs : Files.Word) :=
  Files.pair g.descriptor (Files.pair (CircuitEncoding.Code.field g.width i.val) bs)
def Input.native (h : Input g) (i : Fin (g.V+g.H)) (bs : Files.Word) :=
  packWord h.profile.toProfile g.p (h.entry i bs)
def Input.valid (h : Input g) (D : ReductionLanguages.Decider) (d : Fin D.k) (T W : ℕ) :=
  ∀(σ : Fin g.E→Bool) (i : Fin (g.V+g.H)),let bs:=(Query.mk g.start.geom σ i).ports
    ∃t≤T,FileCall.Returns D d (CircuitLanguages.Fields.word (h.ask i bs))
      (CircuitLanguages.Fields.word (data h.profile.toProfile (h.native i bs))) t W

theorem Input.room (h : Input g) (t : NativeDfsActive.Ticket) (scale : t.q.s.scale=g.s) :
    t.visit.ordinal<2^h.profile.e := by
  refine t.visit.arg.fits.trans_le (Nat.pow_le_pow_right (by decide) ?_)
  change PermissionModulusSchedule.degree t.q.s.scale≤h.profile.e
  rw [scale]
  have large := t.q.s.large
  have le := (Nat.log2_le_self _).trans (Nat.div_le_self t.q.s.scale t.q.s.delta)
  exact h.capacity (by omega)

def Input.record (h : Input g) : Site→Files.Word
  | .original=>g.head
  | .packet t=>if k:t.visit.ordinal<2^h.profile.e then
        (⟨h.profile,t,k⟩ : Ticket).record else []

def Input.localValue (h : Input g) : (s : Site)→(id : ℕ)→id<s.limit g→Files.Word→NativeOrder.Coeff h.profile.f 1
  | .original,id,fits,bs=>
    Placed.birthIntegral h.profile.f h.profile.monic h.profile.deg (h.native ⟨id,fits⟩ bs)
  | .packet t,id,fits,bs=>if k:t.visit.ordinal<2^h.profile.e then
    let x : Packet:=⟨⟨h.profile,t,k⟩,⟨id,fits⟩⟩
    Placed.birthIntegral h.profile.f h.profile.monic h.profile.deg (x.create bs).entry else 0

def Input.book (h : Input g) (n : Node) (hist : Trace g n) :=
  Archive.book (frames n.B (n.depth+1) (fun j=>h.record (hist.site j)))
def Input.value (h : Input g) (n : Node) (hist : Trace g n) (i : Fin (n.graph.V+n.graph.H)) :
    Files.Word→NativeOrder.Coeff h.profile.f 1 :=
  h.localValue (hist.site (n.origin i.val).1) (n.origin i.val).2 (hist.atVertex i).2.1

def rebookParent (p : NativeDfsActive.Parent) (bytes : Files.Word) : NativeDfsActive.Parent := {p with book:=bytes}
def rebookPoint (p : NodePoint) (bytes : Files.Word) : NodePoint := ⟨rebookParent p.parent bytes,p.point⟩
def rebookGroup (q : Group) (bytes : Files.Word) : Group := ⟨rebookPoint q.at_ bytes,q.g,q.size_,q.depth_⟩
def rebookVisit (v : Visit) (bytes : Files.Word) : Visit := ⟨rebookGroup v.group bytes,v.ordinal,v.within_,v.scaled⟩
def rebookTicket (t : NativeDfsActive.Ticket) (bytes : Files.Word) : NativeDfsActive.Ticket :=
  ⟨rebookVisit t.visit bytes,t.positive,t.pick⟩
def rebookRooted (r : Rooted) (bytes : Files.Word) : Rooted := ⟨{r.node with book:=bytes},r.rootV,r.rootE,r.width⟩

theorem record_rebook (p : BinaryProfile) (t : NativeDfsActive.Ticket) (fits : t.visit.ordinal<2^p.e)
    (bytes : Files.Word) : (⟨p,rebookTicket t bytes,fits⟩ : Ticket).record=(⟨p,t,fits⟩ : Ticket).record := rfl

theorem Input.appended (h : Input g) (t : NativeDfsActive.Ticket) (prev : Trace g t.q.z.node)
    (fit : t.visit.ordinal<2^h.profile.e) :
    h.book t.next (History.next g t prev)=h.book t.q.z.node prev++
      Archive.stamp t.key (⟨h.profile,t,fit⟩ : Ticket).record := by
  let z:=t.q.s.depth+1
  have copied : (List.range z).map (fun j=>(FiniteThreshold.digits t.q.z.B j,
      h.record (setAt prev.site z (.packet t) j)))=
      (List.range z).map (fun j=>(FiniteThreshold.digits t.q.z.B j,h.record (prev.site j))) := by
    apply List.map_congr_left
    intro j hj
    rw [setAt,if_neg (Nat.ne_of_lt (List.mem_range.mp hj))]
  change Archive.book (frames t.q.z.B (z+1) (fun j=>h.record (setAt prev.site z (.packet t) j)))=_
  rw [frames,List.range_succ,List.map_append,List.map_singleton,copied]
  simp only [Archive.book,List.flatMap_append,List.flatMap_singleton,setAt,if_true,Input.record,dif_pos fit]
  rfl

theorem Input.actual_child (h : Input g) (t : NativeDfsActive.Ticket) (prev : Trace g t.q.z.node)
    (fit : t.visit.ordinal<2^h.profile.e) :
    (⟨h.profile,rebookTicket t (h.book t.q.z.node prev),fit⟩ : Ticket).child=
      {t.next with book:=h.book t.next (History.next g t prev)} := by
  rw [h.appended t prev fit]
  rfl

theorem Input.initial_book (h : Input g) : h.book g.start.node (initial g)=g.archive := g.book.symm

end Paper7.NativeDfsExtension
