import Paper7.DenseMeshInputs

/-! Collect the heterogeneous per-node outputs in the actual printed
mesh order. The per-node interpolator and signed Hermite row writer consume
the very probes produced by the original-graph streaming machine. -/
noncomputable section
namespace Paper7.DenseCreation.Root
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NativeDfsLeaf.RingFiles NativeDfsActive
open NativeDfsLagrange.Original NativeDfsSchedule NativePackets NativeMesh MainUniform MainUniform.Numbers MainUniform.SumDispatch
open DensePacketRing NativeDfsOrigin.Table
attribute [local irreducible] Computes Prints
set_option maxHeartbeats 650000

def stream {α : Type} (f : (x : Root)→x.parent.points→List α) (x : Root) := x.parent.order.flatMap (f x)
private theorem numbered (z : Ix) (h : kept z=true) : Point.Menu.number (pick z)=z.2 := by
  apply Fin.ext
  change (pick z).val.val=z.2.val
  simp only [pick,dif_pos h];exact Point.Menu.val_slot _

theorem ordered (x : Root) : (List.finRange (menuSize x)).flatMap (fun i=>if kept ⟨x,i⟩ then [pick ⟨x,i⟩] else [])=x.parent.order := by
  let nums := Point.Menu.number (a:=x.base.site.a) (u:=x.parent.u)
  have inj : Function.Injective nums := by
    intro i j h;apply Subtype.ext
    exact (Point.Menu.number_slot i).symm.trans ((congrArg Point.Menu.slot h).trans (Point.Menu.number_slot j))
  apply List.map_injective_iff.mpr inj
  have filtered (l : List (Fin (menuSize x))) :
      (l.flatMap (fun i=>if kept ⟨x,i⟩ then [pick ⟨x,i⟩] else [])).map nums=l.filter (fun i=>kept ⟨x,i⟩) := by
    induction l with
    | nil=>rfl
    | cons i is ih=>by_cases h:kept ⟨x,i⟩=true <;> simp [h,ih,nums,numbered]
  rw [filtered]
  let all_:=Point.Menu.listed x.base.site.a x.parent.u
  have at_ (j : Fin all_.length) : nums (Point.Menu.order x.base.site.a x.parent.u j)=all_.get j := Fin.ext (Point.Menu.val_slot _)
  rw [Parent.order,List.map_ofFn];exact ((congrArg List.ofFn (funext at_)).trans (List.ofFn_get _)).symm

theorem batch (f : (x : Root)→x.parent.points→Files.Word) (items : Timed key_ (fun z=>f z.1 (pick z)) (gas ∘ Sigma.fst)) :
    Timed source (stream f) gas := by
  let chosen_ := fun (x : Root) (i : Fin (menuSize x))=>if kept ⟨x,i⟩ then f x (pick ⟨x,i⟩) else []
  let suffix := fun z : Ix=>pair (f z.1 (pick z)) (key_ z)
  have post : Computes suffix (fun z=>chosen_ z.1 z.2) :=
    Loops.choose ((copy suffix).computes.second.then_ flag) (copy suffix).computes.first (constant suffix []).computes
  have sub := items.after post (fun _=>Nat.zero_lt_succ _)
  have all_ := Timed.many menuSize chosen_ count_ (fun x=>Nat.two_pow_pos _) (fun _=>Nat.zero_lt_succ _) sub
  apply (Timed.pre (NativeValueOracle.Capped.totalize fresh) all_ (fun _=>Nat.zero_lt_succ _)).congr_
  intro x
  have get (i : Fin (menuSize x)) : chosen_ x i=(if kept ⟨x,i⟩ then [pick ⟨x,i⟩] else []).flatMap (f x) := by
    by_cases h:kept ⟨x,i⟩=true <;>simp [chosen_,h]
  rw [List.ofFn_eq_map,←List.flatMap_def,stream,←ordered]
  rw [List.flatMap_assoc]
  exact List.flatMap_congr (fun i _=>get i)

def probesAt (x : Root) (t : x.parent.points) := (x.point t).request.node.data
def jetsAt (x : Root) (t : x.parent.points) := (x.point t).request.node.jets

theorem all_probes : Timed source (stream probesAt) gas := batch probesAt sampled
theorem all_jets : Timed source (stream jetsAt) gas := batch jetsAt retained

def sample (x : Root) (t : x.parent.points) : Sampled :=
  ⟨(x.point t).q,x.positive,(by decide : 0<1),x.bound,(x.point t).request.node.at_⟩

theorem num_eq (x : Root) (t : x.parent.points) : (sample x t).N=(x.point t).request.node.last+1 := by
  have h := (x.point t).request.n_eq
  change 1+x.base.site.E*(2*2^x.base.site.a-1)=wires (x.point t).request.G*(2^(x.base.site.a+1)-1)+1
  rw [h,pow_succ,Nat.mul_comm (2^x.base.site.a) 2,Nat.add_comm 1];rfl

theorem data_eq (x : Root) (t : x.parent.points) : probesAt x t=(sample x t).data := by
  unfold probesAt Sampled.data
  rw [Node.data_eq,num_eq];rfl

def record (x : Root) (t : x.parent.points) := recordFile (List.ofFn (sample x t).entry)

theorem rows_ordinary : Timed key_ (fun z=>record z.1 (pick z)) (gas ∘ Sigma.fst) := by
  let suffix := fun z : Ix=>pair (data z) (key_ z)
  let v := fun z : Ix=>sample z.1 (pick z)
  have prep : Computes suffix (Sampled.file ∘ v) := by
    apply ((copy suffix).computes.second.then_ node_file).both
    exact (copy suffix).computes.first.congr (fun z=>data_eq z.1 (pick z))
  exact sampled.after (prep.then_ (Sampled.collected.computes.reindex v)) (fun _=>Nat.zero_lt_succ _)

theorem all_rows : Timed source (stream record) gas := batch record rows_ordinary

end Paper7.DenseCreation.Root
#print axioms Paper7.DenseCreation.Root.all_probes
#print axioms Paper7.DenseCreation.Root.all_jets
#print axioms Paper7.DenseCreation.Root.all_rows
